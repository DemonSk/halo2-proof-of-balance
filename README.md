# Halo2 Mini Circuit — zk Proof of Balance (Merkle + Range)

## What it is
A minimal **Halo2** circuit that proves:
1) you know a balance committed into a Merkle tree, and
2) the balance is **at least** a public minimum.

This is a **learning circuit** (toy hash), but it mirrors real zk rollup patterns: Merkle membership + range checks + public inputs.

## Statement proved
- Public inputs: `root`, `min_balance`
- Private witness: `balance`, `salt`, Merkle path
- Constraints:
  - `leaf = H(balance, salt)`
  - `root = Merkle(leaf, path)`
  - `balance = min_balance + diff` with `diff` range‑checked
  - `balance` and `diff` are 32‑bit

**Note:** Hash is `H(x,y)=x+y+5` (toy, not secure) to keep the circuit small and readable.

## How to run
```bash
cargo run
```
Expected output:
```
Proof verified (MockProver). root=239 balance=150 >= 100
Proof verified (Real Proof). root=239 balance=150 >= 100
```

## How it maps to real protocols
- **Merkle membership** is exactly what private balance systems use (commitments tree)
- **Range checks** ensure non‑negative and bounded balances
- **Public root** lets verifiers validate membership without seeing the balance

To make it production‑grade, swap the toy hash for **Poseidon** or **Rescue** and increase depth.

## Next upgrades (if you want)
- Poseidon hash gadget
- Public `root` + `min_balance` as explicit instance cells
- Merkle depth 16/32
- Add nullifier or note commitment for zk transfer flows
