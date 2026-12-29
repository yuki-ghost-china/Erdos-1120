import Escape.Rate
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Relative quadrature estimates (Section 5)

We compare positive measures, so no separate relative error is asserted
for a signed Fourier coefficient. The hypotheses that the polynomial
rules are exact are made explicit.
-/
noncomputable section
open Polynomial.Chebyshev Real MeasureTheory Filter

namespace Escape

def cut (m : ℕ) (x y : ℝ) := 1 - (T ℝ m).eval y / (T ℝ m).eval x
def angular : ℝ := (5276 + 76) / (5276 - 76)
def transverse : ℝ := 1000 / 167
def errA : ℝ := 143 / 100000000000000000
def errU : ℝ := 1 / 1000000000000000000
def inflate (ε : ℝ) := (1+ε) / (1-ε)

theorem cheb_abs {y : ℝ} (hy : |y| ≤ 1) (m : ℕ) :
    |(T ℝ m).eval y| ≤ 1 := by
  have h := abs_le.mp hy
  rw [← Real.cos_arccos h.1 h.2, T_real_cos]
  exact abs_cos_le_one _

/-- A rational lower bound for the exterior value of T. -/
theorem cheb_large {x q : ℝ} (hq : 1 ≤ q)
    (hx : (q + q⁻¹) / 2 ≤ x) (m : ℕ) :
    q^m / 2 ≤ (T ℝ m).eval x := by
  have hp := zero_lt_one.trans_le hq
  have h₁ : cosh (log q) ≤ x := by
    rw [cosh_eq, exp_neg, exp_log hp]
    exact hx
  have h₂ := (one_le_cosh _).trans h₁
  have h₃ : log q ≤ arcosh x := by
    have h₄ := (arcosh_le_arcosh (cosh_pos _) (zero_lt_one.trans_le h₂)).mpr h₁
    rwa [arcosh_cosh (log_nonneg hq)] at h₄
  have hq' : q ≤ exp (arcosh x) := by
    simpa only [exp_log hp] using exp_le_exp.mpr h₃
  conv_rhs => rw [← cosh_arcosh h₂, T_real_cosh, cosh_eq]
  rw [Int.cast_natCast, exp_nat_mul]
  linarith [pow_le_pow_left₀ hp.le hq' m, exp_pos (-((m : ℝ) * arcosh x))]

theorem cut_bounds {m : ℕ} {x q ε y : ℝ}
    (hq : 1 ≤ q) (hx : (q + q⁻¹) / 2 ≤ x)
    (he : 0 ≤ ε) (ht : 1 ≤ ε * (q^m / 2)) (hy : |y| ≤ 1) :
    1 - ε ≤ cut m x y ∧ cut m x y ≤ 1 + ε := by
  have hlow := cheb_large hq hx m
  have hq' := zero_lt_one.trans_le hq
  have hp : 0 < (T ℝ m).eval x := lt_of_lt_of_le (by positivity) hlow
  have habs : |(T ℝ m).eval y / (T ℝ m).eval x| ≤ ε := by
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    exact (cheb_abs hy m).trans (ht.trans (mul_le_mul_of_nonneg_left hlow he))
  unfold cut
  constructor <;> linarith [(abs_le.mp habs).1, (abs_le.mp habs).2]

theorem cut_angle {y : ℝ} (hy : |y| ≤ 1) :
    1 - errA ≤ cut 145 angular y ∧ cut 145 angular y ≤ 1 + errA := by
  apply cut_bounds (q := 1272/1000) _ _ _ _ hy <;> norm_num [errA, angular]

theorem cut_radial {y : ℝ} (hy : |y| ≤ 1) :
    1 - errU ≤ cut 22 transverse y ∧ cut 22 transverse y ≤ 1 + errU := by
  apply cut_bounds (q := 8) _ _ _ _ hy <;> norm_num [errU, transverse]

lemma angular_domain {j : ℝ} (hl : 76/1000 ≤ j) (hh : j ≤ 5276/1000) :
    |(5276 + 76 - 2000*j) / (5276 - 76)| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith

lemma radial_domain {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : |b-a| / (a+b) ≤ 167/1000) (ht : |t| ≤ 1) :
    |((b-a)/(a+b) * t) * transverse| ≤ 1 := by
  rw [abs_mul, abs_mul, abs_div, abs_of_pos (add_pos ha hb),
    abs_of_pos (show 0 < transverse by norm_num [transverse])]
  calc
    _ ≤ (167/1000 * 1) * transverse := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hr ht (abs_nonneg _) (by norm_num)) (by norm_num [transverse])
    _ = 1 := by norm_num [transverse]

theorem multiplier : inflate errA * inflate errU < 1 + 3 / 10^15 := by
  norm_num [inflate, errA, errU]

theorem cleared_degrees : 24 * 145 + 20 < 4096 ∧ 2 + (22 - 1) ≤ 2 * 12 - 1 ∧
    24 * 32 < 4096 := by decide

variable {α : Type*} [MeasurableSpace α]

/-- Integrability and exactness for one rule, including the changed measure.
The two measures may both be discrete or continuous. -/
structure ExactRule (μ ν : Measure α) (p y : α → ℝ) (m : ℕ) (x : ℝ) : Prop where
  src : ∀ᵐ z ∂μ, 0 ≤ p z ∧ |y z| ≤ 1
  dst : ∀ᵐ z ∂ν, 0 ≤ p z ∧ |y z| ≤ 1
  plainSrc : Integrable p μ
  plainDst : Integrable p ν
  cutSrc : Integrable (fun z => cut m x (y z) * p z) μ
  cutDst : Integrable (fun z => cut m x (y z) * p z) ν
  exactness : ∫ z, cut m x (y z) * p z ∂μ = ∫ z, cut m x (y z) * p z ∂ν

theorem ExactRule.compare {μ ν : Measure α} {p y : α → ℝ} {m : ℕ} {x ε : ℝ}
    (rule : ExactRule μ ν p y m x) (he : ε < 1)
    (hc : ∀ {v}, |v| ≤ 1 → 1 - ε ≤ cut m x v ∧ cut m x v ≤ 1 + ε) :
    ∫ z, p z ∂μ ≤ inflate ε * ∫ z, p z ∂ν := by
  have h : (1-ε) * (∫ z, p z ∂μ) ≤ (1+ε) * ∫ z, p z ∂ν := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine le_trans ?_ (le_trans rule.exactness.le ?_)
    · apply integral_mono_ae (rule.plainSrc.const_mul _) rule.cutSrc
      filter_upwards [rule.src] with z hz
      exact mul_le_mul_of_nonneg_right (hc hz.2).1 hz.1
    · apply integral_mono_ae rule.cutDst (rule.plainDst.const_mul _)
      filter_upwards [rule.dst] with z hz
      exact mul_le_mul_of_nonneg_right (hc hz.2).2 hz.1
  rw [inflate, div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr he), mul_comm]
  exact h

/-- Rounded outwards, in units of 10⁻⁹, from the six separate Arb outputs.
These six inequalities are external inputs. -/
structure BandCaps (lo neg zero one two three : ℝ) : Prop where
  low : lo ≤ 92629 / 10^9
  minus : neg ≤ 338146881 / 10^9
  band0 : zero ≤ 3577858100 / 10^9
  band1 : one ≤ 1620053257 / 10^9
  band2 : two ≤ 186662754 / 10^9
  band3 : three ≤ 8445368 / 10^9

def gap : ℝ := 1 / 10^8

theorem gap_pos : 0 < gap := by norm_num [gap]

theorem BandCaps.energy_gap {lo neg zero one two three : ℝ}
    (h : BandCaps lo neg zero one two three) :
    inflate errA * inflate errU * (lo + neg + zero + one + two + three) ≤ energy - gap := by
  have hsum : lo + neg + zero + one + two + three ≤ 5731258989 / 10^9 := by
    linarith [h.low, h.minus, h.band0, h.band1, h.band2, h.band3]
  exact (mul_le_mul_of_nonneg_left hsum
    (by norm_num [inflate, errA, errU] : 0 ≤ inflate errA * inflate errU)).trans
    (by norm_num [inflate, errA, errU, energy, gap])

theorem energy_certificate {μ ν σ : Measure α} {p y v : α → ℝ}
    (a : ExactRule μ ν p y 145 angular) (u : ExactRule ν σ p v 22 transverse)
    {lo neg zero one two three : ℝ} (h : BandCaps lo neg zero one two three)
    (split : ∫ z, p z ∂σ = lo + neg + zero + one + two + three) :
    ∫ z, p z ∂μ ≤ energy - gap := by
  refine (a.compare (by norm_num [errA] : errA < 1) cut_angle).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left
    (u.compare (by norm_num [errU] : errU < 1) cut_radial)
    (by norm_num [inflate, errA])) ?_
  rw [← mul_assoc, split]
  exact h.energy_gap

end Escape

