# DZ-1 — Stepanov at d = 2, explicit constants

**Attack:** DZ-1 (first of three parallel Definition Zero attacks, Sven approved
Dec 9, 2026). **Date:** Dec 9, 2026.
**Status of every claim below:** written-only unless marked LEAN-CHECKED.
**Sources:** `EffectiveRoth.lean` read firsthand
(`~/workspace/alpoge-statements/statements_only/EffectiveRoth.lean`);
T2 §4, T1 F8/W2.

## 0. The question

T2's single next step for Stepanov (the only candidate with a proved mechanism):
for fixed degree `d = 2`, write the Stepanov argument with fully explicit constants
and compare the resulting threshold shape against `rothExplicitThreshold` in
`EffectiveRoth.lean`. This decides whether Stepanov's fit to W2 is real or only
schematic — the cheapest real test of the only candidate with a proved mechanism.

**Verdict, up front: the fit is REAL but WEAK, and d = 2 exposes the coefficient-1
obstruction in concrete form rather than resolving it.** The d = 2 case of the
file's statement follows from the classical argument with a *vastly better*
constant than stated; the stated threshold is pure slack, not mechanism; and the
loss that blocks coefficient 1 is visible in the explicit constant as a
self-interaction term that only a derivation could remove — and ℤ has no derivation.

## 1. The exact target (copied verbatim from `EffectiveRoth.lean`)

```lean
def rothExplicitThreshold (e n : ℕ) : ℕ :=
  2 ^ (2 ^ 64 * (n + 1) ^ 6 * (Nat.log 2 (e * (n + 1)) + 2) ^ 5)

def rpow_lt_abs_sub_of_rothExplicitThreshold : Prop := ∀ (n : ℕ) (f : Polynomial ℤ) (hf : 2 ≤ f.natDegree)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) (α : ℝ) (hα : Polynomial.aeval α f = 0)
    (x y : ℤ) (hy : 0 < y)
    (hC : rothExplicitThreshold f.natDegree n * (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)) ≤
      Real.log y),
    (y : ℝ) ^ (-2 - 1 / ((n : ℝ) + 1)) < |α - x / y|
```

Notes on the exact form (these matter for the comparison):
- `e` is `f.natDegree`; `n` is the ε-index (exponent `2 + 1/(n+1)`).
- `x y : ℤ` with `0 < y` — **no coprimality hypothesis** on `x, y`.
- The coefficient sum is over `f.support` of `|coeff|` as reals.
- The conclusion is demanded only for `y` beyond the threshold — the hypothesis
  `log y ≥ T * (1 + log H)` forces `y` astronomically large, so small-`y` edge
  cases (e.g. `y = 1`) never arise.

## 2. The d = 2 Stepanov argument (minimal form)

At `d = 2` the Stepanov machinery collapses to its minimal form: the auxiliary
polynomial is the minimal polynomial itself (`P = f`, one variable, vanishing
order `T = 1` at `α`), and the "zero estimate" is trivial (`f (x/y) ≠ 0` for
rational `x/y`, since `f` is irreducible of degree 2). No Siegel's lemma, no
Roth's lemma / Dyson, no Baker. This is the conjugate argument — it *is* the
Stepanov method specialised to `d = 2`, not a different argument.

Setup: `f = aX² + bX + c`, `a, b, c ∈ ℤ`, `a ≠ 0`, `f` irreducible over ℚ.
`Δ = b² - 4ac`. A real root `α` exists ⟹ `Δ ≥ 0`; irreducibility ⟹ `Δ ≠ 0`;
so `Δ > 0`. Roots `α = (-b + √Δ) / (2a)`, `α' = (-b - √Δ) / (2a)`,
`|α - α'| = √Δ / |a|`. Let `H = |a| + |b| + |c|` — exactly the file's
`∑ i ∈ f.support, |coeff i|` (omitting zero coefficients does not change the sum),
and `H ≥ 1` since `a ≠ 0`. Let `r = x / y`, `δ = |r - α|`.

**S1 — Integrality (product-formula input).** `y² · f (r) = a x² + b x y + c y² ∈ ℤ`,
nonzero (no rational root), hence `|f (r)| ≥ 1 / y²`. **Sharp:** attained —
for `√2`, the Pell solutions `|p² - 2q²| = 1` give `|f (p/q)| = 1/q²` exactly.
[LEAN-CHECKED as L1: `denom_ge_one` — a nonzero integer has `|·| ≥ 1`.]

**S2 — Factorisation (exact).** `f (r) = a (r - α) (r - α')`, hence
`|f (r)| = |a| · δ · |r - α'|`.

**S3 — Conjugate gap (the only lossy step).** `|r - α'| ≤ δ + √Δ / |a|`
(triangle inequality via `α - α'`).

**S4 — The bound.** From S1–S3: `1 / y² ≤ δ · (|a| · δ + √Δ)`. If `δ ≥ 1` the
conclusion below holds trivially (since `1 / (y² (|a| + √Δ)) ≤ 1`); if
`δ < 1` then `|a| δ + √Δ ≤ |a| + √Δ`, so

> **(★) `|α - x/y| ≥ 1 / (y² (|a| + √Δ))`** — the sharp d = 2 Stepanov constant.
> [LEAN-CHECKED as L3: `quad_roth_const`.]

**S5 — Crude form.** `|a| ≤ H` and `Δ = b² - 4ac ≤ 5H²`, so `√Δ ≤ H√5` and
`|a| + √Δ ≤ (1 + √5) H < 4H`. Hence `|α - x/y| ≥ 1 / (4 H y²)`.

**S6 — Threshold comparison.** The file's conclusion,
`|α - x/y| > y^(-2 - 1/(n+1))`, follows from S5 as soon as
`1 / (4 H y²) > y^(-2 - 1/(n+1))`, i.e. `y^(1/(n+1)) > 4H`, i.e.
`y > (4H)^(n+1)`, i.e. `log y > (n+1) · log (4H)`. The file's hypothesis gives
`log y ≥ T(2,n) · (1 + log H)` where `T(2,n) = rothExplicitThreshold 2 n`, and

> `(n+1) · log (4H) ≤ 2(n+1) · (1 + log H) ≤ T(2,n) · (1 + log H) ≤ log y`,

the middle step using `T(2,n) ≥ 2(n+1)` [LEAN-CHECKED as L2:
`threshold_ge_two_mul`; the first step uses `log (4H) = log 4 + log H ≤ 2 + log H`
and `log H ≥ 0`, both packaged in L4: `threshold_implies_classical`].
The chain is in fact **strict**: `T(2,n) ≫ 2(n+1)` (see §3), so
`(n+1) log (4H) < log y`, and the final comparison is strict as the file demands.

**Assembly (written-only).** File hypothesis ⟹ (L4, strict) `log y > (n+1) log (4H)`
⟹ `y > (4H)^(n+1)` ⟹ (real-power manipulation) `1/(4Hy²) > y^(-2-1/(n+1))`
⟹ (S5) the file's conclusion, for `natDegree f = 2`. The assembly itself is not
formalised in Lean — L1–L4 are; the chaining (including the identification of
the file's coefficient sum with `H` and the `rpow` manipulation) is written-only.
The other root `α'` follows by the identical argument (the bound is symmetric in
the two roots: `|a| + √Δ` does not depend on which root is `α`).

## 3. Constants table — the numbers

| Quantity | Value / shape |
|---|---|
| Sharp Stepanov constant (★) | `δ ≥ 1 / (y² (|a| + √Δ))` |
| Crude constant | `δ ≥ 1 / (4 H y²)`, `H = |a| + |b| + |c|` |
| Asymptotically optimal constant | `1 / √Δ = 1 / \|f'(α)\|` (attained in the limit by Pell-type solutions) |
| Loss factor, sharp vs optimal | `(|a| + √Δ) / √Δ = 1 + |a| / √Δ` — data-dependent, **unbounded over families** (e.g. `f = aX² - 1`: ratio `1 + √a / 2 → ∞`) |
| Classical threshold (this argument) | `log y > (n+1) · log (4H)`, i.e. `y > (4H)^(n+1)` — linear in `log H` |
| File's threshold | `log y ≥ T(2,n) · (1 + log H)`, `T(2,n) = 2^(2^64·(n+1)^6·(Nat.log 2 (2(n+1))+2)^5)` |
| Slack factor | `T(2,n) / (n+1) ≥ 2^(2^64·243·(n+1)^6) / (n+1)`; at `n = 0`: `T(2,0) = 2^(243·2^64) ≈ 10^(1.35×10^21)`, while the classical threshold at `H = 3` is `log y > log 12 ≈ 2.48` |

**Worked example — `α = √2`** (`f = x² - 2`, `H = 3`, `Δ = 8`, `√Δ = 2√2 ≈ 2.828`):
sharp bound `δ ≥ 1 / (3.828 y²) ≈ 0.2612 / y²`; optimal `1 / (2√2) ≈ 0.3536 / y²`;
crude `1 / 12 ≈ 0.0833 / y²`. Loss factor sharp-vs-optimal `≈ 1.354`. Pell solutions
attain the integrality bound `|f(p/q)| = 1/q²` exactly and `|p/q - α'| → 2√2`, so
the optimal constant is genuinely attained in the limit — the Stepanov loss is
real, not an artefact of a sloppy estimate.

## 4. What the constants say about the coefficient-1 gap

**The d = 2 computation exposes a concrete obstruction. It does not suggest the
coefficient is reachable by Stepanov.**

Localise the loss. The argument has exactly one lossy step: **S3, the triangle
inequality on the conjugate distance.** S1 (integrality) is sharp (attained by
Pell solutions); S2 (factorisation) is exact; S5 (crude `4H`) is lossy but
inessential — the sharp form (★) keeps `|a| + √Δ`. The loss in S3 is the
**self-interaction term**: `|r - α'| = |α - α' ± δ|`, and the bound `δ + |α - α'|`
overestimates by `δ` (when `r` is on the far side of `α` from `α'`). Multiplied
by `|a|`, that overestimate is the `|a|·δ²` self-term in
`|f(r)| ≤ δ (|a| δ + √Δ)`. The optimal constant `1/|f'(α)| = 1/√Δ` is exactly what
you get if the self-term vanishes.

What removes the self-term over function fields is the **derivative**. In
Mason–Stothers, for coprime `a + b = c` in `𝔽_q[t]`, the Wronskian / derivative
lowers the degree by exactly 1 per distinct root of `abc` — the radical appears
with multiplicity exactly 1 *because differentiation kills repeated-root
multiplicity*. The derivative is an operator that sees each root separately and
subtracts the self-interaction. Over `ℤ` there is no derivation (the only
derivation on `ℤ` is 0). The "derivative" `f'(α) = a(α - α')` is a *number* of
size `√Δ`, not an operator: you can divide by it (that is what the optimal
constant does — it is a limit statement), but the Stepanov argument cannot use
it as an operator to remove the self-term, because the argument only knows `δ`
(the distance), not the *side* of `r - α` relative to `α - α'`. The data
(`δ` + integrality) cannot distinguish the two sides of `α`, and the worst side
costs the `|a|` term. At this level the obstruction is information-theoretic:
the Stepanov data does not contain the side information, and only a derivation
(or the limit) supplies it.

In abc language: Stepanov's natural output for the S-unit equation has the shape
`h ≤ C · rad + C'` with `C = 1 + |a|/√Δ`-type loss — a leading coefficient
exceeding 1 by a **data-dependent, unbounded** factor (the `f = aX² - 1` family
above). The coefficient-1 demand (`C = 1 + ε`, `ε → 0`, uniformly) is exactly the
demand that this loss vanish uniformly. At d = 2 the loss is visible, structural,
and unbounded over families — no rearrangement within the method removes it,
because the method's only lossy step is forced by the data it uses.

Two corollaries worth recording:
- The loss factor `1 + |a|/√Δ` is the d = 2 shadow of T2's failure-2 ("no
  derivation/Frobenius over ℤ to get coefficient 1, unlike Mason–Stothers").
  The d = 2 computation makes that abstract obstruction into an explicit number.
- The `|a|` in the denominator is also, up to the same triangle inequality, the
  reason the *crude* constant `1/(4H)` is what it is — but the crude `4H` is not
  the obstruction; the sharp `|a| + √Δ` already contains it. Do not confuse the
  two losses: `4H` is sloppiness, `|a|` is structure.

## 5. What the d = 2 test says about the fit (W2) and about Habiro

**Fit to W2: REAL but WEAK.**
- *Real:* the d = 2 case of the file's `EffectiveRoth` statement follows from the
  classical argument with a vastly better constant — the statement is true at
  d = 2 and the Stepanov mechanism produces it. The mechanism shape (product
  formula + integrality + Taylor) is confirmed, not merely schematic.
- *Weak, in three ways:* (i) the stated threshold is astronomically larger than
  necessary, so it does **not discriminate** Stepanov from any other general
  argument — any proof with tower slack satisfies it; the threshold's enormity
  is slack, not a fingerprint of the mechanism. (ii) The d = 2 case is
  **degenerate**: no Siegel's lemma, no Roth's lemma / Dyson, no Baker — so it
  says nothing about the machinery at `d ≥ 3`, which is where the file's
  content actually lives. (iii) The coefficient-1 gap (§4) is a genuine
  obstruction made concrete, not resolved.

**Why d = 2 is degenerate (and why d ≥ 3 is different).** With one conjugate,
the product `∏ |r - α_i|` has one factor besides `δ`, controlled by the triangle
inequality. At `d ≥ 3` there are `d - 1` conjugates and the product cannot be
controlled by `δ` alone — that is where the index / Roth's lemma / Dyson
machinery enters, and where effectivity needs Baker. The file's threshold shape
(double-exponential in the degree, polylog in `n`) is the shape of *that*
machinery, not of the d = 2 degenerate case. So the d = 2 test validates the
mechanism's shape but cannot validate the file's threshold as *attained* by
Stepanov at general `d` — that remains the Baker question (DZ-2's territory).

**Habiro-as-engine: no signal at d = 2.** The denominator bound is already exact
(`1/y²`, sharp, attained) — there is nothing for divided-jet denominators to
improve, and the zero estimate at d = 2 is trivial (`f(r) ≠ 0`). Habiro's engine
would enter at `d ≥ 3`, where the auxiliary polynomial's vanishing order and
denominator control are nontrivial. The d = 2 test neither confirms nor refutes
Habiro-as-engine; it says: do not spend the Habiro effort on d = 2, and the
archimedean-term problem (T2 §3 point 2 — Habiro has no archimedean leg) is
untouched by d = 2, since the d = 2 argument's archimedean leg is the Taylor
estimate, which Habiro does not supply.

## 6. Lean certification

File: `StepanovD2.lean` (this directory). One file, `import Mathlib`,
toolchain v4.35.0-rc2, `LEAN_PATH` from the triage's built Mathlib (T5 pattern),
single detached run.

**CERTIFIED Dec 9, 2026, ~15:08 CST** — final run (launched ~14:05 CST, after a
runtime restart killed the previous attempt mid-flight) finished clean: exit 0,
zero errors, zero warnings, zero sorries. All four `#print axioms` lines
standard axioms only:

- L1 `denom_ge_one` — **proved**, axioms `[propext]`
- L2 `threshold_ge_two_mul` — **proved**, axioms `[propext, Classical.choice, Quot.sound]`
- L3 `quad_roth_const` — **proved**, axioms `[propext, Classical.choice, Quot.sound]`
- L4 `threshold_implies_classical` — **proved**, axioms `[propext, Classical.choice, Quot.sound]`

Two earlier runs failed on fixable elaboration issues (recorded for the trace):
run 1 (launched ~12:18 CST, ~63 min wall, I/O-starved) — `(a : ℝ).abs` dot
notation (no `Real.abs`), `exact_mod_cast` through a `set` variable,
`linear_combination` failing because `ring` cannot cancel `a * a⁻¹` without the
nonzero hypothesis, `abs_add` unknown, `push_neg` deprecated, `simpa` not
normalising `1 + 1` to `2`, `Real.log_lt` unknown, `maxRecDepth` from tactic
blocks inside `apply` arguments. Run 2 (launched ~13:27 CST, ~21 min wall)
fixed all of those except `le_of_not_lt` (unknown — renamed `le_of_not_gt` in
this toolchain); L1, L2, L4 certified in run 2, L3 alone failed on that one
identifier. Run 3 fixed it and certified all four. The `hfactor` proof now goes
through explicit sum/product-of-roots lemmas (`hsum`, `hprod` via
`div_eq_div_iff` + `linear_combination (-a) * hs2'`) instead of the single
`linear_combination`; `htri` uses `abs_sub_le`; L4 hoists the nonnegativity
fact to a standalone `have`.

## 7. Next steps

1. **DZ-2 (Baker) is the live next step for Stepanov.** The d = 2 test shows the
   mechanism is real and the effectivity gap at `d ≥ 3` is exactly Baker. Nothing
   further at d = 2 changes that.
2. **Optional calibration, only if the programme wants it:** Dyson's lemma for
   `m = 2, d = 2` with explicit constants — does the general machinery reproduce
   the conjugate bound `1/(|a| + √Δ)`, or how much does Siegel's lemma lose?
   Expected: the machinery loses a large constant vs the minimal argument. This
   quantifies the Siegel loss; it does not test the coefficient-1 gap (which §4
   already localises).
3. **Habiro engine:** the denominator lemma (T2 §3 next step) remains the right
   next step for rank 2, with the clarification from §5 that it must be tested
   at `d ≥ 3` or on a concrete S-unit computation — d = 2 gives it no test bed.
4. **Do not** treat the d = 2 result as evidence about the file's threshold at
   general `d`, or about coefficient 1. Both questions are decided elsewhere
   (Baker for the first, the §4 obstruction for the second).
