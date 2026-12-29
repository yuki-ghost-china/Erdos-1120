import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.Path
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# Escape length and closed barriers

We use precisely the Hausdorff-measure convention for the worst case in
the Formal Conjectures statement of Erdős 1120. We also define the
restricted supremum over polynomials whose roots lie on the unit circle.
-/
noncomputable section
open Set MeasureTheory Polynomial Metric
open scoped ENNReal

namespace Escape

def length (s : Set ℂ) : ℝ≥0∞ := μH[1] s

def L (f : ℂ[X]) : ℝ≥0∞ :=
  ⨅ (w : ℂ) (_ : ‖w‖ = 1) (γ : Path (0 : ℂ) w)
    (_ : range γ ⊆ {z | ‖f.eval z‖ ≤ 1}), length (range γ)

def W (n : ℕ) : ℝ≥0∞ :=
  ⨆ (f : ℂ[X]) (_ : f.Monic ∧ f.natDegree = n ∧ f.rootSet ℂ ⊆ closedBall 0 1), L f

def Wcircle (n : ℕ) : ℝ≥0∞ :=
  ⨆ (f : ℂ[X]) (_ : f.Monic ∧ f.natDegree = n ∧ f.rootSet ℂ ⊆ sphere 0 1), L f

theorem circle_le (n : ℕ) : Wcircle n ≤ W n := by
  refine iSup_le fun f => iSup_le fun h => le_iSup_of_le f (le_iSup_of_le ?_ le_rfl)
  exact ⟨h.1, h.2.1, h.2.2.trans sphere_subset_closedBall⟩

theorem witness_le {f : ℂ[X]} {n : ℕ} (hm : f.Monic) (hn : f.natDegree = n)
    (hr : f.rootSet ℂ ⊆ sphere 0 1) : L f ≤ Wcircle n :=
  le_iSup_of_le f (le_iSup_of_le ⟨hm, hn, hr⟩ le_rfl)

/-- A finite family of short maps, all restrictions of the same φ, can be
used on a union without paying multiplicity for overlaps. -/
lemma short_cover {ι : Type*} {φ : ℂ → ℝ} (U : ι → Set ℂ)
    (hu : ∀ i, MeasurableSet (U i)) (hl : ∀ i, LipschitzOnWith 1 φ (U i))
    (t : Finset ι) (s : Set ℂ) (h : s ⊆ ⋃ i ∈ t, U i) :
    μH[1] (φ '' s) ≤ length s := by
  classical
  induction t using Finset.induction_on generalizing s with
  | empty =>
    have : s = ∅ := by simpa using h
    simp [this, length]
  | @insert i t _ ih =>
    have hs : s \ U i ⊆ ⋃ j ∈ t, U j := by
      intro z hz
      obtain ⟨j,hj,hzj⟩ := mem_iUnion₂.mp (h hz.1)
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (hz.2 hzj).elim
      exact mem_iUnion₂.mpr ⟨j,hj,hzj⟩
    have hsmall : μH[1] (φ '' (s ∩ U i)) ≤ μH[1] (s ∩ U i) := by
      simpa using ((hl i).mono (inter_subset_right (s := s))).hausdorffMeasure_image_le
        (d := 1) zero_le_one
    have he : φ '' s = φ '' (s ∩ U i) ∪ φ '' (s \ U i) := by
      rw [← image_union, inter_union_sdiff]
    rw [he]
    exact (measure_union_le _ _).trans
      ((add_le_add hsmall (ih _ hs)).trans_eq (measure_inter_add_sdiff s (hu i)))

def LocalShort (φ : ℂ → ℝ) (R : Set ℂ) : Prop :=
  ∀ z ∈ R, ∃ U : Set ℂ, z ∈ U ∧ IsOpen U ∧ LipschitzOnWith 1 φ U

theorem LocalShort.continuous {φ : ℂ → ℝ} {R : Set ℂ} (h : LocalShort φ R) :
    ContinuousOn φ R := by
  intro z hz
  obtain ⟨U,hzU,ho,hl⟩ := h z hz
  exact ((hl.continuousOn z hzU).continuousAt (ho.mem_nhds hzU)).continuousWithinAt

theorem LocalShort.image_le {φ : ℂ → ℝ} {R s : Set ℂ} (h : LocalShort φ R)
    (hc : IsCompact s) (hs : s ⊆ R) : μH[1] (φ '' s) ≤ length s := by
  choose U hmem hop hl using fun z : s => h z (hs z.property)
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover U hop
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩, hmem ⟨z,hz⟩⟩)
  exact short_cover U (fun i => (hop i).measurableSet) hl t s ht

/-- A two-closed-sets argument replaces selection of a first exit time.
On the part of the boundary met by the continuum, φ is at least b. -/
theorem cross_levels {R s : Set ℂ} {φ : ℂ → ℝ} {b : ℝ} {x w : ℂ}
    (hR : IsClosed R) (hφ : ContinuousOn φ R) (h0 : x ∈ R) (hφ0 : φ x = 0)
    (hc : IsPreconnected s) (hs0 : x ∈ s) (hsw : w ∈ s) (hw : w ∉ R)
    (hfront : ∀ z ∈ s, z ∈ frontier R → b ≤ φ z) :
    Ico 0 b ⊆ φ '' (s ∩ R) := by
  intro a ha
  let A := {z | z ∈ R ∧ φ z ≤ a}
  let B := {z | z ∈ R ∧ a ≤ φ z} ∪ (interior R)ᶜ
  have hA : IsClosed A := hR.isClosed_le hφ continuousOn_const
  have hB : IsClosed B :=
    (hR.isClosed_le continuousOn_const hφ).union isOpen_interior.isClosed_compl
  have hcov : s ⊆ A ∪ B := by
    intro z _
    by_cases hz : z ∈ R
    · rcases le_total (φ z) a with h | h
      · exact Or.inl ⟨hz,h⟩
      exact Or.inr (Or.inl ⟨hz,h⟩)
    exact Or.inr (Or.inr fun h => hz (interior_subset h))
  obtain ⟨z,hzs,⟨hzR,hza⟩,hzB⟩ := isPreconnected_closed_iff.mp hc A B hA hB hcov
    ⟨x,hs0,h0,hφ0.trans_le ha.1⟩ ⟨w,hsw,Or.inr fun h => hw (interior_subset h)⟩
  refine ⟨z,⟨hzs,hzR⟩,le_antisymm hza ?_⟩
  rcases hzB with hz | hz
  · exact hz.2
  exact ha.2.le.trans (hfront z hzs ⟨subset_closure hzR, hz⟩)

/-- No injectivity, rectifiability or non-self-intersection of γ is needed. -/
theorem barrier_length {R : Set ℂ} {φ : ℂ → ℝ} {b : ℝ} {f : ℂ[X]}
    (hR : IsClosed R) (hφ : LocalShort φ R) (h0 : 0 ∈ R) (hφ0 : φ 0 = 0)
    (hsmall : ∀ z ∈ R, ‖z‖ < 1)
    (hfront : ∀ z ∈ frontier R, ‖f.eval z‖ ≤ 1 → b ≤ φ z) :
    ENNReal.ofReal b ≤ L f := by
  refine le_iInf fun w => le_iInf fun hw => le_iInf fun γ => le_iInf fun hγ => ?_
  have hc := isCompact_range γ.continuous
  have hw' : w ∉ R := fun h => (hsmall w h).ne hw
  have hi := cross_levels hR hφ.continuous h0 hφ0 (isPreconnected_range γ.continuous)
    γ.source_mem_range γ.target_mem_range hw' (b := b)
    (fun z hz hr => hfront z hr (hγ hz))
  calc
    ENNReal.ofReal b = μH[1] (Ico 0 b) := by rw [hausdorffMeasure_real, Real.volume_Ico, sub_zero]
    _ ≤ μH[1] (φ '' (range γ ∩ R)) := measure_mono hi
    _ ≤ length (range γ ∩ R) := hφ.image_le (hc.inter_right hR) inter_subset_right
    _ ≤ length (range γ) := by unfold length; exact measure_mono inter_subset_left

end Escape

