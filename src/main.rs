use halo2_proofs::{
    arithmetic::Field,
    circuit::{Layouter, SimpleFloorPlanner, Value},
    plonk::{Advice, Circuit, Column, ConstraintSystem, Error, Expression, Fixed, Instance},
    poly::Rotation,
};
use halo2_proofs::dev::MockProver;
use halo2_proofs::poly::commitment::Params;
use halo2_proofs::plonk::SingleVerifier;
use halo2_proofs::transcript::{Blake2bRead, Blake2bWrite, Challenge255};
use halo2curves::pasta::{Fp, EqAffine};

// Demo parameters
const RANGE_BITS: usize = 32; // balance range (0..2^32-1)
const TREE_DEPTH: usize = 2;  // 4 leaves (demo)

#[derive(Clone, Debug)]
struct BalanceProofConfig {
    // Witness columns
    balance: Column<Advice>,
    salt: Column<Advice>,
    left: Column<Advice>,
    right: Column<Advice>,
    hash: Column<Advice>,
    bits: Column<Advice>,
    diff: Column<Advice>,

    // Selectors
    q_hash: Column<Fixed>,
    q_range: Column<Fixed>,
    q_diff: Column<Fixed>,

    // Public inputs (instance column)
    instance: Column<Instance>,
}

#[derive(Default, Clone)]
struct BalanceProofCircuit {
    // private witnesses
    balance: u64,
    salt: u64,

    // merkle path
    path: [u64; TREE_DEPTH],
    index_bits: [u64; TREE_DEPTH], // 0 = left, 1 = right

    // public inputs
    min_balance: u64,
}

impl Circuit<Fp> for BalanceProofCircuit {
    type Config = BalanceProofConfig;
    type FloorPlanner = SimpleFloorPlanner;

    fn without_witnesses(&self) -> Self {
        Self::default()
    }

    fn configure(meta: &mut ConstraintSystem<Fp>) -> Self::Config {
        let balance = meta.advice_column();
        let salt = meta.advice_column();
        let left = meta.advice_column();
        let right = meta.advice_column();
        let hash = meta.advice_column();
        let bits = meta.advice_column();
        let diff = meta.advice_column();

        let q_hash = meta.fixed_column();
        let q_range = meta.fixed_column();
        let q_diff = meta.fixed_column();

        let instance = meta.instance_column();
        meta.enable_equality(instance);
        meta.enable_equality(hash);
        meta.enable_equality(balance);

        // Simple hash gadget: H(x,y) = x + y + 5 (toy, not secure)
        meta.create_gate("hash", |meta| {
            let q = meta.query_fixed(q_hash);
            let l = meta.query_advice(left, Rotation::cur());
            let r = meta.query_advice(right, Rotation::cur());
            let h = meta.query_advice(hash, Rotation::cur());
            let c = Expression::Constant(Fp::from(5u64));
            vec![q * (l + r + c - h)]
        });

        // Range check for balance and diff (bit decomposition)
        meta.create_gate("range", |meta| {
            let q = meta.query_fixed(q_range);
            let v = meta.query_advice(balance, Rotation::cur());
            let d = meta.query_advice(diff, Rotation::cur());

            let mut constraints = vec![];

            // balance bits in bits column rows 0..RANGE_BITS-1
            let mut acc_v = v.clone();
            for i in 0..RANGE_BITS {
                let bit = meta.query_advice(bits, Rotation(i as i32));
                constraints.push(q.clone() * bit.clone() * (bit.clone() - Expression::Constant(Fp::ONE)));
                let weight = Fp::from(1u64 << i);
                acc_v = acc_v - bit * weight;
            }
            constraints.push(q.clone() * acc_v);

            // diff bits in bits column rows RANGE_BITS..2*RANGE_BITS-1
            let mut acc_d = d.clone();
            for i in 0..RANGE_BITS {
                let bit = meta.query_advice(bits, Rotation((RANGE_BITS + i) as i32));
                constraints.push(q.clone() * bit.clone() * (bit.clone() - Expression::Constant(Fp::ONE)));
                let weight = Fp::from(1u64 << i);
                acc_d = acc_d - bit * weight;
            }
            constraints.push(q * acc_d);

            constraints
        });

        // Enforce balance = min_balance + diff
        meta.create_gate("diff", |meta| {
            let q = meta.query_fixed(q_diff);
            let v = meta.query_advice(balance, Rotation::cur());
            let d = meta.query_advice(diff, Rotation::cur());
            let min = meta.query_instance(instance, Rotation::next());
            vec![q * (v - d - min)]
        });

        BalanceProofConfig {
            balance,
            salt,
            left,
            right,
            hash,
            bits,
            diff,
            q_hash,
            q_range,
            q_diff,
            instance,
        }
    }

    fn synthesize(
        &self,
        config: Self::Config,
        mut layouter: impl Layouter<Fp>,
    ) -> Result<(), Error> {
        let root_cell = layouter.assign_region(
            || "balance-proof",
            |mut region| {
                let balance = self.balance;
                let salt = self.salt;
                let min = self.min_balance;

                let diff = balance.checked_sub(min).unwrap();

                // Assign witnesses
                region.assign_advice(|| "balance", config.balance, 0, || Value::known(Fp::from(balance)))?;
                region.assign_advice(|| "salt", config.salt, 0, || Value::known(Fp::from(salt)))?;
                region.assign_advice(|| "diff", config.diff, 0, || Value::known(Fp::from(diff)))?;

                // Range bits: balance then diff
                for i in 0..RANGE_BITS {
                    let bit = (balance >> i) & 1;
                    region.assign_advice(
                        || format!("balance bit {i}"),
                        config.bits,
                        i,
                        || Value::known(Fp::from(bit)),
                    )?;
                }
                for i in 0..RANGE_BITS {
                    let bit = (diff >> i) & 1;
                    region.assign_advice(
                        || format!("diff bit {i}"),
                        config.bits,
                        RANGE_BITS + i,
                        || Value::known(Fp::from(bit)),
                    )?;
                }

                // Enable range + diff gates at row 0
                region.assign_fixed(|| "q_range", config.q_range, 0, || Value::known(Fp::ONE))?;
                region.assign_fixed(|| "q_diff", config.q_diff, 0, || Value::known(Fp::ONE))?;
                for i in 1..(2 * RANGE_BITS) {
                    region.assign_fixed(|| format!("q_range {i}"), config.q_range, i, || Value::known(Fp::ZERO))?;
                    region.assign_fixed(|| format!("q_diff {i}"), config.q_diff, i, || Value::known(Fp::ZERO))?;
                }

                // Leaf = H(balance, salt)
                let leaf = balance + salt + 5;
                region.assign_advice(|| "left", config.left, 0, || Value::known(Fp::from(balance)))?;
                region.assign_advice(|| "right", config.right, 0, || Value::known(Fp::from(salt)))?;
                region.assign_advice(|| "leaf", config.hash, 0, || Value::known(Fp::from(leaf)))?;
                region.assign_fixed(|| "q_hash", config.q_hash, 0, || Value::known(Fp::ONE))?;

                // Merkle path
                let mut cur = leaf;
                let mut root_cell = None;
                for i in 0..TREE_DEPTH {
                    let sibling = self.path[i];
                    let is_right = self.index_bits[i];
                    let (l, r) = if is_right == 0 { (cur, sibling) } else { (sibling, cur) };
                    let parent = l + r + 5;

                    let row = i + 1;
                    region.assign_advice(|| format!("left {i}"), config.left, row, || Value::known(Fp::from(l)))?;
                    region.assign_advice(|| format!("right {i}"), config.right, row, || Value::known(Fp::from(r)))?;
                    let h = region.assign_advice(|| format!("hash {i}"), config.hash, row, || Value::known(Fp::from(parent)))?;
                    region.assign_fixed(|| format!("q_hash {i}"), config.q_hash, row, || Value::known(Fp::ONE))?;

                    cur = parent;
                    if i == TREE_DEPTH - 1 {
                        root_cell = Some(h);
                    }
                }

                // Disable hash gate on remaining rows
                for row in (TREE_DEPTH + 1)..(2 * RANGE_BITS) {
                    region.assign_fixed(|| format!("q_hash {row}"), config.q_hash, row, || Value::known(Fp::ZERO))?;
                }

                // Constrain root to public input[0]
                let root_cell = root_cell.expect("root cell");
                Ok(root_cell)
            },
        )?;

        layouter.constrain_instance(root_cell.cell(), config.instance, 0)?;

        Ok(())
    }
}

fn main() {
    // Example values
    let balance = 150u64;
    let salt = 42u64;
    let min_balance = 100u64;

    // Build a small merkle tree (toy hash) and path manually
    let leaf = balance + salt + 5;
    let s0 = 7u64;
    let s1 = 9u64;
    let s2 = 11u64;

    let p0 = leaf + s0 + 5;  // level 0
    let p1 = s1 + s2 + 5;    // level 0 (other branch)
    let root = p0 + p1 + 5;  // level 1 (root)

    let circuit = BalanceProofCircuit {
        balance,
        salt,
        path: [s0, p1],
        index_bits: [0, 0],
        min_balance,
    };

    let k = 8;
    let public_inputs = vec![Fp::from(root), Fp::from(min_balance)];

    // 1) MockProver (fast sanity check)
    let prover = MockProver::run(k, &circuit, vec![public_inputs.clone()]).expect("prover");
    assert_eq!(prover.verify(), Ok(()));

    // 2) Real proof generation + verification (KZG)
    let params: Params<EqAffine> = Params::new(k);
    let vk = halo2_proofs::plonk::keygen_vk(&params, &circuit).expect("vk");
    let pk = halo2_proofs::plonk::keygen_pk(&params, vk, &circuit).expect("pk");

    let mut transcript = Blake2bWrite::<Vec<u8>, EqAffine, Challenge255<EqAffine>>::init(vec![]);
    halo2_proofs::plonk::create_proof::<
        EqAffine,
        Challenge255<EqAffine>,
        _,
        Blake2bWrite<Vec<u8>, EqAffine, Challenge255<EqAffine>>,
        _
    >(
        &params,
        &pk,
        &[circuit.clone()],
        &[&[&public_inputs]],
        rand::rngs::OsRng,
        &mut transcript,
    )
    .expect("proof generation");
    let proof = transcript.finalize();

    let mut verifier_transcript = Blake2bRead::<_, EqAffine, Challenge255<EqAffine>>::init(&proof[..]);
    let strategy = SingleVerifier::new(&params);
    let ok = halo2_proofs::plonk::verify_proof::<
        EqAffine,
        Challenge255<EqAffine>,
        Blake2bRead<&[u8], EqAffine, Challenge255<EqAffine>>,
        _
    >(
        &params,
        pk.get_vk(),
        strategy,
        &[&[&public_inputs]],
        &mut verifier_transcript,
    )
    .is_ok();

    assert!(ok);

    println!("Proof verified (Real Proof). root={root} balance={balance} >= {min_balance}");
}
