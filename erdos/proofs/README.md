# Proof attempts

One folder per target id: `erdos/proofs/{number}/`.

| folder | status | note |
| --- | --- | --- |
| `245/` | abandoned (superseded) | the "easy" 2-version was attempted; then `plby/lean-proofs` was found to contain a complete proof of the full `erdos_245` → moved to `external-lean-proof`, not a target |

## Conventions

- `Erdos{N}.lean` — scratch Lean file with the **exact FC statement**. At the
  moment these import `Mathlib` and were checked with this repo's toolchain
  (Lean 4.37.1, mathlib v4.37.1), *not* FC's Lean 4.36.0 tree.
- `NOTES.md` — what was tried, the lemmas needed, the blocker.
- Never commit a file that calls itself a proof unless `#print axioms` shows
  only `propext`, `Classical.choice`, `Quot.sound` and there is no `sorry`.

## 245 attempt (2026-12-24)

Target: `erdos_245.variants.two` (limsup ≥ 2 for A ⊆ ℕ density-zero) before the
main `erdos_245` (limsup ≥ 3).

Attempted sketch: suppose limsup < 2, so eventually
`|(A+A)∩[1,N]| ≤ c·|A∩[1,N]|` with c < 2. Let m = min A. The shift
`x ↦ x+m` injects `A∩[1,N]` into `(A+A)∩[1,N+m]`, so
`a(N) ≤ c·a(N+m)`, i.e. `a(N+m) ≥ a(N)/c`. Iterating gives
`a(N0+km) ≥ a(N0)/c^k → 0`.

**The sketch is not a proof**: the iteration gives a lower bound that decays
to 0, which is consistent with `a(N) = N^α` (density zero). It does not
contradict `a(N) → ∞`; I had the direction wrong. (Erdős's "easy to see"
must use a different argument — see Mann's theorem.)

The Lean statement file compiles (`lake env lean erdos/proofs/245/Erdos245.lean`:
one `sorry` warning, 35 s). No proof was completed.

Then: [plby/lean-proofs](https://github.com/plby/lean-proofs) was found to
contain `Erdos245.lean` with a complete `erdos_245` (Freiman's theorem) and
`erdos_245` also has an FC `formal_proof`-style report in a JSP award issue.
So the target is **not open for proving** — this attempt is kept only as a
record of the triage and its correction.
