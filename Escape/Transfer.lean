import Escape.Crossings
import Escape.Barrier

/-!
# Quantitative input to the polynomial transfer

A Frame contains the analytic data just before exponentiating the
sampled logarithms. At a front point a short connector is represented by
a joining continuum in the unscaled domain. Its upper bound includes the
factor 8 used to undo the similarity.
-/
noncomputable section
open Real Set MeasureTheory
open scoped ENNReal

namespace Escape

def budget (C t : ℝ) := C * t⁻¹ * log t⁻¹
def enlarged (C D : ℝ) := C * exp (D + energy) * (D + energy)

theorem enlarged_ge {C D : ℝ} (hc : 1 ≤ C) (hd : 0 ≤ D) : 1 ≤ enlarged C D := by
  have h : 1 ≤ D + energy := by linarith [energy_ge]
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hc (one_le_exp_iff.mpr (by linarith))) h

theorem budget_le {C D : ℝ} (hc : 1 ≤ C) (hd : 0 ≤ D) (k : ℕ) :
    budget C (threshold D k) ≤ cost (enlarged C D) k := by
  have hc' := zero_lt_one.trans_le hc
  have hlin : depth D k ≤ (D + energy) * (k + 1 : ℝ) := by
    unfold depth
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hd]
  rw [budget, threshold, Real.exp_neg, inv_inv, Real.log_exp]
  calc
    _ ≤ C * exp (depth D k) * ((D + energy) * (k + 1 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlin (by positivity)
    _ = _ := by
      rw [show depth D k = D + energy + energy * k by unfold depth; ring, exp_add]
      unfold cost enlarged
      ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {k : ℕ}
  {V G E D K B C L₀ : ℝ}
  {rows : Fin (count k) → Trial μ (k+1) V} {w : Ω}

/-- Geometric connection to the front. This asks for a short way from the
start to the other tip *given the front height*, with no lower bound assumed. -/
def Joins (S : Shape D K B G E rows w) (v : ℝ) : Prop :=
  ∃ s : Set ℂ, IsPreconnected s ∧ IsClosed s ∧ S.F base ∈ s ∧ S.F tip ∈ s ∧
    s ⊆ S.domain ∧ length s ≤ ENNReal.ofReal v

/-- Unformalized input from the strip construction and analytic sampling
(Sections 7–10). No bound on an extremal escape length occurs in these fields. -/
structure Frame (S : Shape D K B G E rows w) (C L₀ : ℝ) where
  d : ℕ
  e : ℕ
  payment : ((d + e + 3 : ℕ) : ℝ) ≤ budget C (threshold D k)
  region : Set ℂ
  closed : IsClosed region
  origin : 0 ∈ region
  small : ∀ z ∈ region, ‖z‖ ≤ 1/4
  height : ℂ → ℝ
  start : height 0 = 0
  short : LocalShort height region
  nonneg : ∀ z ∈ region, 0 ≤ height z
  nodes : Fin d → ℂ
  inside : ∀ j, ‖nodes j‖ ≤ 1
  nonzero : ∀ j, nodes j ≠ 0
  product : ∏ j, (2 / ‖nodes j‖) ≤ (4 : ℝ)^e
  boundary : ∀ z ∈ frontier region, Joins S (8 * height z + L₀) ∨
    ∃ (u : Fin d → ℂ) (v : ℂ), (∀ j, Complex.exp (u j) = 1 - z / nodes j) ∧
      ‖(∑ j, u j) - v‖ ≤ 1/10 ∧ Side v

theorem Frame.at_degree {S : Shape D K B G E rows w} (f : Frame S C L₀)
    (hc : 1 ≤ C) (hd : 0 ≤ D) (hk : 0 < K) (hb : 0 < B) (hL : 0 ≤ L₀)
    {A : Finset (Fin (count k))} (hA : count k ≤ 2*A.card)
    (hgood : ∀ i ∈ A, (rows i).Good G E w)
    {n : ℕ} (hn : cost (enlarged C D) k ≤ n) :
    ENNReal.ofReal (amplitude B / 8 * exp (gain*k) - L₀ / 8) ≤ Wcircle n := by
  have hpay : f.d + f.e + 3 ≤ n := by
    exact_mod_cast f.payment.trans ((budget_le hc hd k).trans hn)
  let g : Gate f.d f.e (amplitude B / 8 * exp (gain*k) - L₀ / 8) :=
    { region := f.region
      closed := f.closed
      origin := f.origin
      small := f.small
      height := f.height
      start := f.start
      short := f.short
      nodes := f.nodes
      inside := f.inside
      nonzero := f.nonzero
      product := f.product
      boundary := by
        intro z hz
        rcases f.boundary z hz with hfront | hside
        · obtain ⟨s,hc',hs,ha,ht,hu,hl⟩ := hfront
          have hh := (S.obstruction hk hb hA hgood hc' hs ha ht hu).trans hl
          have hm : z ∈ f.region := f.closed.closure_eq ▸ frontier_subset_closure hz
          have h₀ : 0 ≤ 8 * f.height z + L₀ := by linarith [f.nonneg z hm]
          have hle := (ENNReal.ofReal_le_ofReal_iff h₀).mp hh
          left
          linarith
        · exact Or.inr hside }
  exact g.lower hpay

end Escape

