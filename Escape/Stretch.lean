import Escape.Quadrature
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Mean logarithmic stretch

A slightly looser tail than in the paper suffices. In this file the
probability space models a uniform angle. The only quadrature input
needed in the last lemma is the mean of a finite trigonometric polynomial.
-/
noncomputable section
open Real MeasureTheory

namespace Escape

def logPoly (v : ℝ) : ℝ := (log 6 -
  ∑ i ∈ Finset.range 32, (1 - v/6)^(i+1) / ((i : ℝ)+1)) / 2

lemma log_error {v : ℝ} (h₁ : 4 ≤ v) (h₂ : v ≤ 8) :
    |log v / 2 - logPoly v| ≤ 1 / 10^15 := by
  let x := 1 - v / 6
  have hx : |x| ≤ 1/3 := by unfold x; rw [abs_le]; constructor <;> linarith
  have hlt : |x| < 1 := hx.trans_lt (by norm_num)
  have h := Real.abs_log_sub_add_sum_range_le hlt 32
  have htail : |x|^(32+1) / (1-|x|) ≤ (1/3 : ℝ)^(32+1) / (1-1/3) := by
    exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) hx _)
      (by norm_num) (sub_le_sub_left hx 1)
  have hl : log (1-x) = log v - log 6 := by
    rw [show 1-x = v/6 by unfold x; ring, log_div (by linarith) (by norm_num)]
  rw [hl, abs_le] at h
  unfold logPoly
  change |log v / 2 - (log 6 - ∑ i ∈ Finset.range 32, x^(i+1) / ((i : ℝ)+1)) / 2| ≤ _
  rw [abs_le]
  constructor <;> linarith [h.1,h.2]

/-- A uniform Bernstein sampling error relative to a norm bound. -/
lemma sample_extension {lo hi τ s u v : ℝ} (hτ : 0 ≤ τ) (hτ' : τ < 1)
    (hs : s ≤ hi + τ * s)
    (hu : lo ≤ u) (hv : v ≤ s) (he : |u - v| ≤ τ * s) :
    lo - τ * (hi / (1-τ)) ≤ v ∧ v ≤ hi / (1-τ) := by
  have hs' : s ≤ hi / (1-τ) := by
    rw [le_div_iff₀ (sub_pos.mpr hτ')]
    linarith
  exact ⟨by linarith [(abs_le.mp he).2, mul_le_mul_of_nonneg_left hs' hτ], hv.trans hs'⟩

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

theorem gain_certificate {v : α → ℝ}
    (hv : ∀ᵐ z ∂μ, 4 ≤ v z ∧ v z ≤ 8)
    (hl : Integrable (fun z => log (v z) / 2) μ)
    (hp : Integrable (fun z => logPoly (v z)) μ)
    (hfinite : 94063009 / 10^8 ≤ ∫ z, logPoly (v z) ∂μ) :
    gain + gap ≤ ∫ z, log (v z) / 2 ∂μ := by
  have h : (∫ z, logPoly (v z) ∂μ) - 1 / 10^15 ≤ ∫ z, log (v z) / 2 ∂μ := by
    have hi := integrable_const (μ := μ) (1 / 10^15 : ℝ)
    have hm : ∫ z, logPoly (v z) - 1/10^15 ∂μ ≤ ∫ z, log (v z) / 2 ∂μ := by
      apply integral_mono_ae (hp.sub hi) hl
      filter_upwards [hv] with z hz
      change logPoly (v z) - 1/10^15 ≤ log (v z) / 2
      linarith [(abs_le.mp (log_error hz.1 hz.2)).1]
    rw [integral_sub hp hi] at hm
    simpa using hm
  unfold gain gap
  linarith

end Escape

