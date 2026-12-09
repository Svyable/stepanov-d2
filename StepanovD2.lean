/-
# DZ-1 — Stepanov at d = 2, explicit constants

**Status:** proof file. Certification standard: exit 0, no sorries,
`#print axioms` ⊆ {propext, Classical.choice, Quot.sound}.
Anything not certified is labelled WRITTEN-ONLY in `STEPANOV-D2.md`.

**What this file is:** the elementary constant-bearing lemmas behind the
d = 2 Stepanov computation for `EffectiveRoth` (statement copied verbatim
from `~/workspace/alpoge-statements/statements_only/EffectiveRoth.lean`).

- L1 `denom_ge_one` — the integrality step: the numerator of `f (x / y)` is
  a nonzero integer, hence `|·| ≥ 1`. (Sharp: attained by Pell solutions.)
- L2 `threshold_ge_two_mul` — at degree 2 the file's threshold exceeds
  `2 * (n + 1)`, with enormous room. This is what makes the file's
  hypothesis imply the classical threshold `(n+1) * log (4H)`.
- L3 `quad_roth_const` — the d = 2 Stepanov constant, sharp form:
  `|α - x/y| ≥ 1 / (y² * (|a| + √Δ))` for `α = (-b + √Δ) / (2a)`.
  The optimal constant is `1 / √Δ = 1 / |f'(α)|`; the additive `|a|` in
  the denominator is the self-interaction term (see STEPANOV-D2.md §4).
- L4 `threshold_implies_classical` — the file's hypothesis implies the
  classical threshold: `(n+1) * log (4H) ≤ T * (1 + log H)`.

The full assembly (file hypothesis ⟹ file conclusion for `natDegree = 2`)
is written-only in STEPANOV-D2.md §3 — it chains L3 + L4 + a real-power
manipulation, and is not formalised here.
-/
import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace StepanovD2

/-- L1 — denominator / integrality step. -/
theorem denom_ge_one {a b c x y : ℤ}
    (hne : a * x ^ 2 + b * x * y + c * y ^ 2 ≠ 0) :
    (1 : ℤ) ≤ |a * x ^ 2 + b * x * y + c * y ^ 2| :=
  Int.one_le_abs hne

/-- The threshold from `EffectiveRoth.lean`, copied verbatim. -/
def rothExplicitThreshold (e n : ℕ) : ℕ :=
  2 ^ (2 ^ 64 * (n + 1) ^ 6 * (Nat.log 2 (e * (n + 1)) + 2) ^ 5)

/-- L2 — at degree 2 the file's threshold exceeds `2 * (n + 1)`. -/
theorem threshold_ge_two_mul (n : ℕ) :
    2 * (n + 1) ≤ rothExplicitThreshold 2 n := by
  have hlog : 1 ≤ Nat.log 2 (2 * (n + 1)) := by
    apply Nat.le_log_of_pow_le (by norm_num)
    rw [pow_one]
    calc (2 : ℕ) = 2 * 1 := (mul_one 2).symm
      _ ≤ 2 * (n + 1) := Nat.mul_le_mul_left 2 (Nat.le_add_left 1 n)
  have h6 : (n + 1) ≤ (n + 1) ^ 6 :=
    calc (n + 1) = (n + 1) ^ 1 := (pow_one _).symm
      _ ≤ (n + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hE : 2 ^ 64 * (n + 1)
      ≤ 2 ^ 64 * (n + 1) ^ 6 * (Nat.log 2 (2 * (n + 1)) + 2) ^ 5 := by
    have h1 : (1 : ℕ) ≤ (Nat.log 2 (2 * (n + 1)) + 2) ^ 5 :=
      Nat.one_le_pow 5 _ (by omega)
    calc 2 ^ 64 * (n + 1)
        = (2 ^ 64 * (n + 1)) * 1 := (mul_one _).symm
      _ ≤ (2 ^ 64 * (n + 1) ^ 6) * ((Nat.log 2 (2 * (n + 1)) + 2) ^ 5) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h1
      _ = 2 ^ 64 * (n + 1) ^ 6 * (Nat.log 2 (2 * (n + 1)) + 2) ^ 5 := by ring
  have h2k : 2 * (2 ^ 64 * (n + 1)) ≤ 2 ^ (2 ^ 64 * (n + 1)) := by
    obtain ⟨j, hj⟩ : ∃ j, 2 ^ 64 * (n + 1) = j + 1 :=
      Nat.exists_eq_succ_of_ne_zero (by positivity)
    rw [hj, pow_succ]
    have hj2 : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
    calc 2 * (j + 1) ≤ 2 * 2 ^ j := Nat.mul_le_mul_left 2 hj2
      _ = 2 ^ j * 2 := by ring
  unfold rothExplicitThreshold
  calc 2 * (n + 1) ≤ 2 * (2 ^ 64 * (n + 1)) :=
        Nat.mul_le_mul_left 2
          (by rw [mul_comm]; exact Nat.le_mul_of_pos_right _ (by positivity))
    _ ≤ 2 ^ (2 ^ 64 * (n + 1)) := h2k
    _ ≤ 2 ^ (2 ^ 64 * (n + 1) ^ 6 * (Nat.log 2 (2 * (n + 1)) + 2) ^ 5) :=
        Nat.pow_le_pow_right (by norm_num) hE

/-- L3 — the d = 2 Stepanov constant, sharp form. For `f = aX² + bX + c` with
discriminant `Δ = b² - 4ac > 0`, root `α = (-b + √Δ) / (2a)`, and any rational
`x / y` with `f (x / y) ≠ 0`, `|α - x/y| ≥ 1 / (y² * (|a| + √Δ))`. -/
theorem quad_roth_const (a b c : ℤ) (ha : a ≠ 0)
    (hΔ : 0 < (b ^ 2 - 4 * a * c : ℤ))
    (x y : ℤ) (hy : 0 < y)
    (hne : a * x ^ 2 + b * x * y + c * y ^ 2 ≠ 0) :
    (1 : ℝ) / ((y : ℝ) ^ 2 * (|(a : ℝ)| + Real.sqrt (((b ^ 2 - 4 * a * c : ℤ) : ℝ)))) ≤
      |(-(b : ℝ) + Real.sqrt (((b ^ 2 - 4 * a * c : ℤ) : ℝ))) / (2 * (a : ℝ)) - (x : ℝ) / (y : ℝ)| := by
  set Δ : ℝ := (((b ^ 2 - 4 * a * c : ℤ) : ℝ)) with hΔdef
  have hΔr : 0 < Δ := by rw [hΔdef]; exact_mod_cast hΔ
  have hΔcast : Δ = (b : ℝ) ^ 2 - 4 * (a : ℝ) * (c : ℝ) := by
    rw [hΔdef]; push_cast; ring
  set s : ℝ := Real.sqrt Δ with hsdef
  have hs2 : s ^ 2 = Δ := Real.sq_sqrt (le_of_lt hΔr)
  have hs2' : s ^ 2 = (b : ℝ) ^ 2 - 4 * (a : ℝ) * (c : ℝ) := by
    rw [← hΔcast]; exact hs2
  have hs0 : 0 ≤ s := Real.sqrt_nonneg Δ
  have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have haAbs : (1 : ℝ) ≤ |(a : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs ha
  have haAbsNe : |(a : ℝ)| ≠ 0 := ne_of_gt (by linarith [haAbs])
  have hyR : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have hyRne : (y : ℝ) ≠ 0 := ne_of_gt hyR
  set α : ℝ := (-(b : ℝ) + s) / (2 * (a : ℝ)) with hαdef
  set α' : ℝ := (-(b : ℝ) - s) / (2 * (a : ℝ)) with hα'def
  set r : ℝ := (x : ℝ) / (y : ℝ) with hrdef
  have h2a : (2 : ℝ) * (a : ℝ) ≠ 0 := mul_ne_zero (by norm_num) haR
  have h4a2 : (4 : ℝ) * (a : ℝ) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 haR)
  -- Factorisation: `a * t^2 + b * t + c = a * (t - α) * (t - α')`, via the
  -- sum and product of the roots. (A single `linear_combination` fails here:
  -- `ring` cannot cancel `a * a⁻¹` without the nonzero hypothesis, so the
  -- denominators are cleared explicitly instead.)
  have hsum : α + α' = -(b : ℝ) / (a : ℝ) := by
    rw [hαdef, hα'def]
    field_simp
    ring
  have hprod : α * α' = (c : ℝ) / (a : ℝ) := by
    have h1 : α * α' = ((b : ℝ) ^ 2 - s ^ 2) / (4 * (a : ℝ) ^ 2) := by
      rw [hαdef, hα'def]
      field_simp
      ring
    rw [h1, div_eq_div_iff h4a2 haR]
    linear_combination (-(a : ℝ)) * hs2'
  have hfactor : ∀ t : ℝ, (a : ℝ) * t ^ 2 + (b : ℝ) * t + (c : ℝ)
      = (a : ℝ) * (t - α) * (t - α') := by
    intro t
    calc (a : ℝ) * t ^ 2 + (b : ℝ) * t + (c : ℝ)
        = (a : ℝ) * (t ^ 2 - (α + α') * t + α * α') := by
          rw [hsum, hprod]
          field_simp
          ring
      _ = (a : ℝ) * (t - α) * (t - α') := by ring
  -- Conjugate gap: `|α - α'| = s / |a|`.
  have hgap : |α - α'| = s / |(a : ℝ)| := by
    rw [hαdef, hα'def]
    have h : (-(b : ℝ) + s) / (2 * (a : ℝ)) - (-(b : ℝ) - s) / (2 * (a : ℝ))
        = s / (a : ℝ) := by
      field_simp
      ring
    rw [h, abs_div, abs_of_nonneg hs0]
  have htri : |r - α'| ≤ |r - α| + s / |(a : ℝ)| := by
    calc |r - α'| ≤ |r - α| + |α - α'| := abs_sub_le _ _ _
      _ = |r - α| + s / |(a : ℝ)| := by rw [hgap]
  -- Integrality: `y^2 * f (r) = a * x^2 + b * x * y + c * y^2` as an integer.
  have hN : (y : ℝ) ^ 2 * ((a : ℝ) * r ^ 2 + (b : ℝ) * r + (c : ℝ))
      = ((a * x ^ 2 + b * x * y + c * y ^ 2 : ℤ) : ℝ) := by
    rw [hrdef]
    field_simp
    push_cast
    ring
  have hNge : (1 : ℝ) ≤ |((a * x ^ 2 + b * x * y + c * y ^ 2 : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hne
  -- Main chain: `1 ≤ y^2 * (|r - α| * (|a| + s))`.
  have hchain : (1 : ℝ) ≤ (y : ℝ) ^ 2 * (|r - α| * (|(a : ℝ)| + s)) := by
    have hNabs : |((a * x ^ 2 + b * x * y + c * y ^ 2 : ℤ) : ℝ)|
        = (y : ℝ) ^ 2 * |(a : ℝ) * r ^ 2 + (b : ℝ) * r + (c : ℝ)| := by
      rw [← hN, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (y : ℝ) ^ 2)]
    have h1 : (1 : ℝ) ≤ (y : ℝ) ^ 2 * |(a : ℝ) * r ^ 2 + (b : ℝ) * r + (c : ℝ)| := by
      rw [← hNabs]
      exact hNge
    have h2 : |(a : ℝ) * r ^ 2 + (b : ℝ) * r + (c : ℝ)|
        = |(a : ℝ)| * |r - α| * |r - α'| := by
      rw [hfactor r, abs_mul, abs_mul]
    rw [h2] at h1
    have h4 : |(a : ℝ)| * |r - α'| ≤ |(a : ℝ)| * |r - α| + s := by
      have hsdiv : |(a : ℝ)| * (s / |(a : ℝ)|) = s := by
        field_simp
      calc |(a : ℝ)| * |r - α'|
          ≤ |(a : ℝ)| * (|r - α| + s / |(a : ℝ)|) :=
            mul_le_mul_of_nonneg_left htri (abs_nonneg _)
        _ = |(a : ℝ)| * |r - α| + s := by rw [mul_add, hsdiv]
    have h5inner : |(a : ℝ)| * |r - α| * |r - α'|
        ≤ |r - α| * (|(a : ℝ)| * |r - α| + s) := by
      calc |(a : ℝ)| * |r - α| * |r - α'|
          = |r - α| * (|(a : ℝ)| * |r - α'|) := by ring
        _ ≤ |r - α| * (|(a : ℝ)| * |r - α| + s) :=
            mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
    have h5 : (y : ℝ) ^ 2 * (|(a : ℝ)| * |r - α| * |r - α'|)
        ≤ (y : ℝ) ^ 2 * (|r - α| * (|(a : ℝ)| * |r - α| + s)) :=
      mul_le_mul_of_nonneg_left h5inner (by positivity)
    have h15 : (1 : ℝ) ≤ (y : ℝ) ^ 2 * (|r - α| * (|(a : ℝ)| * |r - α| + s)) :=
      le_trans h1 h5
    by_cases hδ : |r - α| < 1
    · have h6 : |(a : ℝ)| * |r - α| + s ≤ |(a : ℝ)| + s := by
        have hmul : |(a : ℝ)| * |r - α| ≤ |(a : ℝ)| := by
          calc |(a : ℝ)| * |r - α| ≤ |(a : ℝ)| * 1 :=
                mul_le_mul_of_nonneg_left (le_of_lt hδ) (abs_nonneg _)
            _ = |(a : ℝ)| := mul_one _
        linarith [hmul]
      have h7 : (y : ℝ) ^ 2 * (|r - α| * (|(a : ℝ)| * |r - α| + s))
          ≤ (y : ℝ) ^ 2 * (|r - α| * (|(a : ℝ)| + s)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h6 (abs_nonneg _)) (by positivity)
      exact le_trans h15 h7
    · have hδ1 : (1 : ℝ) ≤ |r - α| := le_of_not_gt hδ
      have hy2ge : (1 : ℝ) ≤ (y : ℝ) ^ 2 := by
        have h1y : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
        nlinarith [sq_nonneg ((y : ℝ) - 1), h1y]
      have hage : (1 : ℝ) ≤ |(a : ℝ)| + s := by linarith [haAbs, hs0]
      have hinner : (1 : ℝ) ≤ |r - α| * (|(a : ℝ)| + s) := by
        have h1' := mul_le_mul hδ1 hage (show (0 : ℝ) ≤ (1 : ℝ) by norm_num)
          (show (0 : ℝ) ≤ |r - α| by positivity)
        simpa using h1'
      have h2' := mul_le_mul hy2ge hinner (show (0 : ℝ) ≤ (1 : ℝ) by norm_num)
        (show (0 : ℝ) ≤ (y : ℝ) ^ 2 by positivity)
      simpa using h2'
  -- Conclude by dividing.
  have hpos : (0 : ℝ) < (y : ℝ) ^ 2 * (|(a : ℝ)| + s) :=
    mul_pos (pow_pos hyR 2) (by linarith [haAbs, hs0])
  rw [abs_sub_comm α r, div_le_iff₀ hpos]
  linear_combination hchain

/-- L4 — the file's hypothesis implies the classical threshold. -/
theorem threshold_implies_classical (n : ℕ) (H : ℝ) (hH : 1 ≤ H) :
    ((n : ℝ) + 1) * Real.log (4 * H)
      ≤ (rothExplicitThreshold 2 n : ℝ) * (1 + Real.log H) := by
  have hT : (2 : ℝ) * ((n : ℝ) + 1) ≤ (rothExplicitThreshold 2 n : ℝ) := by
    exact_mod_cast threshold_ge_two_mul n
  have hlogH : (0 : ℝ) ≤ Real.log H := Real.log_nonneg hH
  have hlog4 : Real.log 4 ≤ 2 := by
    have hexp : (4 : ℝ) < Real.exp 2 := by
      have h1 : (2 : ℝ) < Real.exp 1 := by
        have h := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
        linarith [h]
      calc (4 : ℝ) = 2 * 2 := by norm_num
        _ < Real.exp 1 * Real.exp 1 :=
            mul_lt_mul h1 (le_of_lt h1) (by norm_num) (by positivity)
        _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
    have h2 : Real.log 4 < Real.log (Real.exp 2) :=
      (Real.log_lt_log_iff (by norm_num) (Real.exp_pos 2)).mpr hexp
    rw [Real.log_exp] at h2
    exact le_of_lt h2
  have hlog4H : Real.log (4 * H) = Real.log 4 + Real.log H :=
    Real.log_mul (by norm_num) (by linarith : (H : ℝ) ≠ 0)
  have hnn : (0 : ℝ) ≤ (n : ℝ) + 1 := by
    have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  calc ((n : ℝ) + 1) * Real.log (4 * H)
      = ((n : ℝ) + 1) * (Real.log 4 + Real.log H) := by rw [hlog4H]
    _ ≤ ((n : ℝ) + 1) * (2 + Real.log H) := by
        apply mul_le_mul_of_nonneg_left _ hnn
        linarith [hlog4]
    _ ≤ ((n : ℝ) + 1) * (2 * (1 + Real.log H)) := by
        apply mul_le_mul_of_nonneg_left _ hnn
        linarith [hlogH]
    _ = (2 * ((n : ℝ) + 1)) * (1 + Real.log H) := by ring
    _ ≤ (rothExplicitThreshold 2 n : ℝ) * (1 + Real.log H) :=
        mul_le_mul_of_nonneg_right hT (by linarith : (0 : ℝ) ≤ 1 + Real.log H)

#print axioms denom_ge_one
#print axioms threshold_ge_two_mul
#print axioms quad_roth_const
#print axioms threshold_implies_classical

end StepanovD2
