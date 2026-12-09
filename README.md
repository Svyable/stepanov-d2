# Stepanov at d = 2, explicit constants

DZ-1 — the first of three Definition Zero follow-up attacks. Works out
Stepanov's auxiliary-polynomial argument at degree 2 with every constant
explicit, and decides whether the fit to the Definition Zero fingerprints is
real once numbers are attached.

**Verdict: fit REAL but WEAK.** The mechanism is real — the d = 2 argument
closes with a sharp constant — but it exposes the coefficient-1 gap as a
concrete obstruction, not a reachable refinement: the only lossy step is the
triangle inequality on the conjugate distance, and the term it loses
(`|a|·δ²`, the self-interaction) can only be removed by a derivation, which
ℤ does not have. Habiro-as-engine gets no signal at d = 2 (the denominator
bound is already exact; the zero estimate is trivial). The live next step for
Stepanov is DZ-2 (Baker), which is exactly where effectivity at `d ≥ 3` lives.

## Contents

- [`STEPANOV-D2.md`](STEPANOV-D2.md) — the full computation: the d = 2
  Stepanov argument, the constants table, the coefficient-1 analysis, the
  fit verdict, and the Lean certification record.
- [`StepanovD2.lean`](StepanovD2.lean) — the Lean-checked constant-bearing
  lemmas (toolchain `leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`).

## The numbers

For `f = aX² + bX + c` irreducible, `Δ = b² − 4ac > 0`,
`α = (−b + √Δ) / (2a)`, `H = |a| + |b| + |c|`:

- Sharp bound: `|α − x/y| ≥ 1 / (y² (|a| + √Δ))` — **Lean-proved**
  (`quad_roth_const`, axioms `propext`, `Classical.choice`, `Quot.sound` only).
- Crude form: `|α − x/y| ≥ 1 / (4Hy²)`.
- Optimal constant is `1/√Δ = 1/|f′(α)|`; loss factor `1 + |a|/√Δ`,
  unbounded over families (e.g. `f = aX² − 1`: `1 + √a/2`).
- The file's `EffectiveRoth` d = 2 case follows from the classical argument
  with a vastly better constant: classical threshold `log y > (n+1)·log(4H)`
  vs the file's `T(2,n)·(1 + log H)`, `T(2,0) = 2^(243·2^64) ≈ 10^(1.35×10²¹)`.

## Certification

All four lemmas in `StepanovD2.lean` are proved, exit 0, standard axioms
only, zero sorries (certified Dec 9, 2026; see `STEPANOV-D2.md` §6 for the
run record). The §2 assembly (file hypothesis ⟹ file conclusion at
`natDegree = 2`) is written-only by design and is not in the Lean file.

CI (`verify.yml`) rebuilds the file, audits the axioms for `sorryAx`, and
fails the build if any `sorry`/`admit` appears in the Lean sources.
