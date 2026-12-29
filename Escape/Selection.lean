import Escape.Moments

/-!
# A simultaneous choice on a deterministic height grid

Using the same finite grid for the moment argument and for crossings
eliminates an exchange of integrals and a packing lemma.
-/
noncomputable section
open Finset MeasureTheory

namespace Escape

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {N M : ℕ} {V G E : ℝ}

structure Trial (μ : Measure Ω) (N : ℕ) (V : ℝ) where
  stretch : Row μ N V
  plus : Row μ N V
  minus : Row μ N V

namespace Trial

def score (t : Trial μ N V) (w : Ω) :=
  (t.stretch.total w)^2 + (t.plus.total w)^2 + (t.minus.total w)^2

def Good (t : Trial μ N V) (G E : ℝ) (w : Ω) : Prop :=
  (N : ℝ) * gain ≤ t.stretch.raw G w ∧
  t.plus.raw E w ≤ (N : ℝ) * energy ∧ t.minus.raw E w ≤ (N : ℝ) * energy

theorem score_nonneg (t : Trial μ N V) (w : Ω) : 0 ≤ t.score w := by
  unfold score
  positivity

theorem integrable_score (t : Trial μ N V) : Integrable t.score μ :=
  (t.stretch.integrable_sq.add t.plus.integrable_sq).add t.minus.integrable_sq

theorem score_mean (t : Trial μ N V) (hv : 0 ≤ V) :
    (∫ w, t.score w ∂μ) ≤ 15 * V * N := by
  unfold score
  have hsp : Integrable (fun w => t.stretch.total w ^ 2 + t.plus.total w ^ 2) μ :=
    t.stretch.integrable_sq.add t.plus.integrable_sq
  rw [integral_add hsp t.minus.integrable_sq,
      integral_add t.stretch.integrable_sq t.plus.integrable_sq]
  linarith [t.stretch.moment hv, t.plus.moment hv, t.minus.moment hv]

theorem good_of_score (t : Trial μ N V) (w : Ω) (hg : gain + gap ≤ G)
    (he : E ≤ energy - gap) (hs : t.score w ≤ ((N : ℝ) * gap)^2) :
    t.Good G E w := by
  have hn : 0 ≤ (N : ℝ) := by positivity
  have hp := mul_nonneg hn gap_pos.le
  have hbound : ∀ x : ℝ, x^2 ≤ ((N : ℝ)*gap)^2 →
      -(N : ℝ) * gap ≤ x ∧ x ≤ (N : ℝ)*gap := by
    intro x hx
    rw [neg_mul]
    constructor <;> nlinarith
  unfold score at hs
  have h₁ := (hbound (t.stretch.total w) (by
    linarith [sq_nonneg (t.plus.total w), sq_nonneg (t.minus.total w)])).1
  have h₂ := (hbound (t.plus.total w) (by
    linarith [sq_nonneg (t.stretch.total w), sq_nonneg (t.minus.total w)])).2
  have h₃ := (hbound (t.minus.total w) (by
    linarith [sq_nonneg (t.stretch.total w), sq_nonneg (t.plus.total w)])).2
  simp only [Good, Row.raw_eq]
  refine ⟨?_,?_,?_⟩ <;> linarith [mul_le_mul_of_nonneg_left hg hn,
    mul_le_mul_of_nonneg_left he hn]

end Trial

/-- Counting form of Markov's inequality, including the endpoint case. -/
theorem half_small {D : ℝ} (hp : 0 < D) (s : Fin M → ℝ)
    (hs : ∀ i, 0 ≤ s i) (hmean : ∑ i, s i ≤ (M : ℝ) * D / 2) :
    ∃ A : Finset (Fin M), M ≤ 2 * A.card ∧ ∀ i ∈ A, s i ≤ D := by
  classical
  let A := univ.filter (fun i => s i ≤ D)
  let B := univ.filter (fun i => ¬ s i ≤ D)
  have hcard : A.card + B.card = M := by
    simpa only [card_univ, Fintype.card_fin] using
      (card_filter_add_card_filter_not (s := univ) (fun i => s i ≤ D))
  have h : (B.card : ℝ) * D ≤ (M : ℝ) * D / 2 := by
    calc
      _ = ∑ _ ∈ B, D := by simp
      _ ≤ ∑ i ∈ B, s i := sum_le_sum fun i hi =>
        (lt_of_not_ge (mem_filter.mp hi).2).le
      _ ≤ ∑ i, s i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hs i)
      _ ≤ _ := hmean
  have hb : 2 * B.card ≤ M := by
    have hr : (2 : ℝ) * B.card ≤ M := le_of_mul_le_mul_right (by linarith) hp
    exact_mod_cast hr
  exact ⟨A, by omega, fun _ hi => (mem_filter.mp hi).2⟩

variable [IsProbabilityMeasure μ]

/-- The variance bound furnishes one phase vector and a set of good
heights, simultaneously for the two energy tests and the derivative. -/
theorem select_grid (rows : Fin M → Trial μ N V)
    (hm : 0 < M) (hn : 0 < N) (hv : 0 ≤ V)
    (hg : gain + gap ≤ G) (he : E ≤ energy - gap)
    (hbig : 30 * V < (N : ℝ) * gap^2) :
    ∃ w : Ω, ∃ A : Finset (Fin M), M ≤ 2 * A.card ∧ ∀ i ∈ A, (rows i).Good G E w := by
  let D := ((N : ℝ) * gap)^2
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  have hm' : 0 < (M : ℝ) := by exact_mod_cast hm
  have hp : 0 < D := pow_pos (mul_pos hn' gap_pos) _
  have h₁ : 15 * V * N < D / 2 := by
    unfold D
    linarith [mul_lt_mul_of_pos_right hbig hn']
  let score := fun w => ∑ i, (rows i).score w
  have hint : Integrable score μ :=
    integrable_finsetSum _ fun i _ => (rows i).integrable_score
  have hmean : (∫ w, score w ∂μ) < (M : ℝ) * D / 2 := by
    unfold score
    rw [integral_finsetSum _ (fun i _ => (rows i).integrable_score)]
    calc
      _ ≤ ∑ _ : Fin M, 15 * V * N := sum_le_sum fun i _ => (rows i).score_mean hv
      _ = (M : ℝ) * (15 * V * N) := by simp
      _ < _ := by linarith [mul_lt_mul_of_pos_left h₁ hm']
  have hex : ∃ w, score w ≤ (M : ℝ) * D / 2 := by
    by_contra! h
    have hle := integral_mono (integrable_const ((M : ℝ) * D / 2)) hint
      (fun w => (h w).le)
    exact hmean.not_ge (by simpa using hle)
  obtain ⟨w,hw⟩ := hex
  obtain ⟨A,hA,hscore⟩ := half_small hp (fun i => (rows i).score w)
    (fun i => (rows i).score_nonneg w) hw
  exact ⟨w,A,hA,fun i hi => (rows i).good_of_score w hg he (hscore i hi)⟩

end Escape

