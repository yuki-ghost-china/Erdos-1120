import Escape.Paths
import Escape.Completion

/-!
# Disjoint balls and connected sets

The packing bound applies to Hausdorff length directly. In particular,
no parametrization or choice of first crossings is needed.
-/
noncomputable section
open Set Metric MeasureTheory Polynomial
open scoped ENNReal

namespace Escape

lemma radial_short (x : ℂ) : LipschitzWith 1 (fun z : ℂ => dist z x) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro z w
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using abs_dist_sub_le z w x

/-- A connected set joining x to a point outside a ball uses at least
the radius of Hausdorff length in that open ball. -/
lemma length_in_ball {s : Set ℂ} {x y : ℂ} {r : ℝ}
    (hc : IsPreconnected s) (hx : x ∈ s) (hy : y ∈ s) (hr : r ≤ dist x y) :
    ENNReal.ofReal r ≤ length (s ∩ ball x r) := by
  let f := fun z : ℂ => dist z x
  have hl : LipschitzWith 1 f := radial_short x
  have hi : Ico 0 r ⊆ f '' (s ∩ ball x r) := by
    intro t ht
    obtain ⟨z,hz,he⟩ := hc.intermediate_value hx hy hl.continuous.continuousOn
      (show t ∈ Icc (f x) (f y) from
        ⟨by simpa [f] using ht.1, by simpa [f, dist_comm] using ht.2.le.trans hr⟩)
    have hz' : dist z x < r := he.trans_lt ht.2
    exact ⟨z,⟨hz,hz'⟩,he⟩
  calc
    _ = μH[1] (Ico 0 r) := by rw [hausdorffMeasure_real, Real.volume_Ico, sub_zero]
    _ ≤ μH[1] (f '' (s ∩ ball x r)) := measure_mono hi
    _ ≤ _ := by
      simpa [length] using hl.hausdorffMeasure_image_le (d := 1) zero_le_one (s ∩ ball x r)

/-- The elementary unconditional lower bound, for every polynomial. -/
theorem one_le_L (f : ℂ[X]) : 1 ≤ L f := by
  refine le_iInf fun w => le_iInf fun hw => le_iInf fun γ => le_iInf fun _ => ?_
  have h := length_in_ball (r := 1) (isPreconnected_range γ.continuous)
    γ.source_mem_range γ.target_mem_range (by simp [hw])
  rw [ENNReal.ofReal_one] at h
  exact h.trans (by unfold length; exact measure_mono inter_subset_left)

theorem one_le_circle {n : ℕ} (hn : 0 < n) : 1 ≤ Wcircle n := by
  have hq : (1 : ℂ[X]).natDegree < n := by simpa using hn
  obtain ⟨hm,hd,_⟩ := complete_monic hq (by simp)
  exact (one_le_L _).trans (witness_le hm hd (complete_roots hq (by simp)))

/-- Packing with different radii, valid for any finite family of centers. -/
theorem pack {ι : Type*} {s : Set ℂ} (hc : IsPreconnected s) (hs : IsClosed s)
    (A : Finset ι) (x : ι → ℂ) (r : ι → ℝ)
    (hx : ∀ i ∈ A, x i ∈ s)
    (hout : ∀ i ∈ A, ∃ y ∈ s, r i ≤ dist (x i) y)
    (hsep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → r i + r j ≤ dist (x i) (x j)) :
    ∑ i ∈ A, ENNReal.ofReal (r i) ≤ length s := by
  let T := fun i => s ∩ ball (x i) (r i)
  have hd : (A : Set ι).PairwiseDisjoint T := by
    intro i hi j hj hij
    exact Disjoint.mono inter_subset_right inter_subset_right
      (ball_disjoint_ball (hsep i hi j hj hij))
  have hm : ∀ i ∈ A, MeasurableSet (T i) :=
    fun _ _ => hs.measurableSet.inter isOpen_ball.measurableSet
  calc
    _ ≤ ∑ i ∈ A, μH[1] (T i) := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨y,hy,hry⟩ := hout i hi
      exact length_in_ball hc (hx i hi) hy hry
    _ = μH[1] (⋃ i ∈ A, T i) := (measure_biUnion_finset hd hm).symm
    _ ≤ _ := by
      unfold length
      exact measure_mono (iUnion₂_subset fun _ _ => inter_subset_left)

theorem pack_uniform {ι : Type*} {s : Set ℂ} (hc : IsPreconnected s) (hs : IsClosed s)
    (A : Finset ι) (x : ι → ℂ) {r : ℝ} {b : ℂ} (hb : b ∈ s)
    (hx : ∀ i ∈ A, x i ∈ s)
    (hout : ∀ i ∈ A, r ≤ dist (x i) b)
    (hsep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → r + r ≤ dist (x i) (x j)) :
    ENNReal.ofReal (A.card * r) ≤ length s := by
  have h := pack hc hs A x (fun _ => r) hx (fun i hi => ⟨b,hb,hout i hi⟩) hsep
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  simpa [nsmul_eq_mul] using h

end Escape

