import Escape.Transfer
import Escape.Stretch

/-!
# Conditional lower bound for Erdős 1120

The mathematical objects required from the analytic construction are
recorded in 'Tower'.  The finite integral checks are stated separately.
No inhabitant of these structures is postulated.
-/
noncomputable section

open Real Filter MeasureTheory
open scoped ENNReal Topology

namespace Escape

/-- External geometric data of the paper, in a form uniform in k.

* Row.finite, Row.diagonal, Row.remote encode the centered moment inputs.
* Shape requests weak quasisymmetry, local derivative and winding
  comparisons, and localization near the segment.
* Frame requests the analytic mesh, strip approximation and front
  connector. In particular it has no premise involving W, L or Wcircle.

A common infinite phase space may be used for all depths. -/
structure Tower {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (G E : ℝ) where
  V : ℝ
  D : ℝ
  B : ℝ
  K : ℝ
  C : ℝ
  L₀ : ℝ
  hv : 0 ≤ V
  hd : 0 ≤ D
  hb : 0 < B
  hk : 0 < K
  hc : 1 ≤ C
  hL : 0 ≤ L₀
  k₀ : ℕ
  rows : ∀ k, Fin (count k) → Trial μ (k+1) V
  shape : ∀ k ≥ k₀, ∀ w : Ω, Shape D K B G E (rows k) w
  frame : ∀ k, ∀ h : k ≥ k₀, ∀ w, Frame (shape k h w) C L₀

/-- The logarithmically corrected conclusion at all large integer degrees. -/
def RateClaim : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ENNReal.ofReal (c * rate n) ≤ Wcircle n ∧ Wcircle n ≤ W n

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G E : ℝ}

/-- The phase space, not the degree, is averaged here. -/
theorem Tower.rate (T : Tower μ G E) (hg : gain + gap ≤ G) (he : E ≤ energy - gap) :
    RateClaim := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (30 * T.V / gap^2)
  have ha : 0 < amplitude T.B / 8 := by
    unfold amplitude
    have := T.hb
    positivity
  obtain ⟨c,hc,hall⟩ := all_degrees (B := T.L₀/8)
    (enlarged_ge T.hc T.hd) ha (max T.k₀ J)
  refine ⟨c,hc,?_⟩
  filter_upwards [hall] with n hn
  obtain ⟨k,hk,hcost,hfit⟩ := hn
  have hk₀ := (le_max_left T.k₀ J).trans hk
  have hkJ : J ≤ k := (le_max_right T.k₀ J).trans hk
  have hj : (J : ℝ) ≤ ((k+1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ_of_le hkJ)
  have hbig := (div_lt_iff₀ (pow_pos gap_pos 2)).mp (hJ.trans_le hj)
  obtain ⟨w,A,hA,hgood⟩ := select_grid (T.rows k) (count_pos k) (Nat.succ_pos k)
    T.hv hg he hbig
  exact ⟨(ENNReal.ofReal_le_ofReal hfit).trans
    ((T.frame k hk₀ w).at_degree T.hc T.hd T.hk T.hb T.hL hA hgood hcost), circle_le n⟩

/-- A version with the quadrature and stretch hypotheses exposed, rather
than their final comparison with the selected rational thresholds. -/
theorem from_integrals {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {ρ : Measure Y} [IsProbabilityMeasure ρ] {v : Y → ℝ}
    (hv : ∀ᵐ z ∂ρ, 4 ≤ v z ∧ v z ≤ 8)
    (hl : Integrable (fun z => log (v z) / 2) ρ)
    (hp : Integrable (fun z => logPoly (v z)) ρ)
    (hfinite : 94063009 / 10^8 ≤ ∫ z, logPoly (v z) ∂ρ)
    {σ ν τ : Measure Z} {p a b : Z → ℝ}
    (angleRule : ExactRule σ ν p a 145 angular)
    (radialRule : ExactRule ν τ p b 22 transverse)
    {lo neg zero one two three : ℝ} (h : BandCaps lo neg zero one two three)
    (split : ∫ z, p z ∂τ = lo + neg + zero + one + two + three)
    (T : Tower μ (∫ z, log (v z) / 2 ∂ρ) (∫ z, p z ∂σ)) :
    RateClaim :=
  T.rate (gain_certificate hv hl hp hfinite) (energy_certificate angleRule radialRule h split)

theorem RateClaim.power (h : RateClaim) {a : ℝ} (ha : a < exponent) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal ((n : ℝ)^a) ≤ Wcircle n := by
  obtain ⟨c,hc,hh⟩ := h
  filter_upwards [hh, absorb_log ha hc] with n hn hr
  exact (ENNReal.ofReal_le_ofReal hr).trans hn.1

theorem RateClaim.decimal (h : RateClaim) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal ((n : ℝ)^((16412:ℝ)/100000)) ≤ W n := by
  filter_upwards [h.power decimal_bound] with n hn
  exact hn.trans (circle_le n)

theorem RateClaim.diverges (h : RateClaim) : Tendsto W atTop (𝓝 ⊤) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  exact tendsto_nhds_top_mono (ENNReal.tendsto_ofReal_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 16412/100000)).comp ht)) h.decimal

def slope (n : ℕ) := log (W n).toReal / log n

theorem RateClaim.eventual_slope (h : RateClaim)
    (hf : ∀ᶠ n : ℕ in atTop, W n ≠ ⊤) {a : ℝ} (ha : a < exponent) :
    ∀ᶠ n : ℕ in atTop, a ≤ slope n := by
  filter_upwards [h.power ha, hf, eventually_ge_atTop (2 : ℕ)] with n hn hfin hn₂
  have hn₁ : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n from hn₂)
  have hn₀ := zero_lt_one.trans hn₁
  have hreal := (ENNReal.ofReal_le_iff_le_toReal hfin).mp (hn.trans (circle_le n))
  have hlog := log_le_log (Real.rpow_pos_of_pos hn₀ _) hreal
  rw [Real.log_rpow hn₀] at hlog
  exact (le_div_iff₀ (log_pos hn₁)).mpr hlog

/-- For the real-valued liminf we specify finiteness and a frequently
valid upper slope bound. The eventual-power theorem does not need either. -/
theorem RateClaim.liminf (h : RateClaim)
    (hf : ∀ᶠ n : ℕ in atTop, W n ≠ ⊤) {A : ℝ}
    (hA : ∃ᶠ n : ℕ in atTop, slope n ≤ A) :
    exponent ≤ Filter.liminf slope atTop := by
  apply (le_liminf_iff' (IsCoboundedUnder.of_frequently_le hA)
    (isBoundedUnder_of_eventually_ge (h.eventual_slope hf exponent_pos))).mpr
  exact fun _ ha => h.eventual_slope hf ha

end Escape

