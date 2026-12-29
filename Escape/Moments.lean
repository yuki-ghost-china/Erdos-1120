import Escape.Quadrature

/-!
# The second moment of a sum with bandwidth two

The centered gain increments are orthogonal off the diagonal. The two
energy sequences are orthogonal at separation greater than two. The
following common estimate does not require mutual independence of the
three sequences, or any independence between different sample heights.
-/
noncomputable section
open Finset MeasureTheory

namespace Escape

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ} {V : ℝ}

def band (i : Fin N) : Finset (Fin N) :=
  univ.filter (fun j => i.val ≤ j.val + 2 ∧ j.val ≤ i.val + 2)

lemma card_band (i : Fin N) : (band i).card ≤ 5 := by
  have h : (band i).card ≤ (range 5).card := by
    apply card_le_card_of_injOn (fun j : Fin N => j.val + 2 - i.val)
    · intro j hj
      have h := (mem_filter.mp hj).2
      exact mem_range.mpr (show j.val + 2 - i.val < 5 by omega)
    · intro j hj k hk he
      have h₁ := (mem_filter.mp hj).2
      have h₂ := (mem_filter.mp hk).2
      apply Fin.ext
      dsimp at he
      omega
  simpa using h

/-- X records the deviations from the common mean in a single row. -/
structure Row (μ : Measure Ω) (N : ℕ) (V : ℝ) where
  X : Fin N → Ω → ℝ
  finite : ∀ i j, Integrable (fun w => X i w * X j w) μ
  diagonal : ∀ i, (∫ w, X i w * X i w ∂μ) ≤ V
  remote : ∀ i j, i.val + 2 < j.val ∨ j.val + 2 < i.val →
    (∫ w, X i w * X j w ∂μ) = 0

namespace Row

def total (r : Row μ N V) (w : Ω) := ∑ i, r.X i w

def raw (r : Row μ N V) (m : ℝ) (w : Ω) := ∑ i, (m + r.X i w)

lemma raw_eq (r : Row μ N V) (m : ℝ) (w : Ω) :
    r.raw m w = (N : ℝ) * m + r.total w := by
  simp [raw, total, sum_add_distrib]

def cov (r : Row μ N V) (i j : Fin N) : ℝ := ∫ w, r.X i w * r.X j w ∂μ

lemma cov_le (r : Row μ N V) (i j : Fin N) : r.cov i j ≤ V := by
  have h : (∫ w, 2 * (r.X i w * r.X j w) ∂μ) ≤
      ∫ w, (r.X i w * r.X i w) + (r.X j w * r.X j w) ∂μ := by
    refine integral_mono ((r.finite i j).const_mul 2) ((r.finite i i).add (r.finite j j)) ?_
    intro w
    change 2 * (r.X i w * r.X j w) ≤ r.X i w * r.X i w + r.X j w * r.X j w
    nlinarith [sq_nonneg (r.X i w - r.X j w)]
  rw [integral_const_mul, integral_add (r.finite i i) (r.finite j j)] at h
  unfold cov
  linarith [r.diagonal i, r.diagonal j]

lemma cov_row (r : Row μ N V) (hv : 0 ≤ V) (i : Fin N) :
    ∑ j, r.cov i j ≤ 5 * V := by
  have he : ∑ j ∈ band i, r.cov i j = ∑ j, r.cov i j := by
    apply sum_subset (subset_univ _)
    intro j _ hj
    apply r.remote
    simp only [band, mem_filter, mem_univ, true_and] at hj
    omega
  rw [← he]
  calc
    _ ≤ ∑ _ ∈ band i, V := sum_le_sum fun j _ => r.cov_le i j
    _ = ((band i).card : ℝ) * V := by simp
    _ ≤ 5 * V := mul_le_mul_of_nonneg_right (by exact_mod_cast card_band i) hv

lemma square_eq (r : Row μ N V) :
    (fun w => (r.total w)^2) = fun w => ∑ i, ∑ j, r.X i w * r.X j w := by
  funext w
  rw [total, sq, sum_mul_sum]

lemma integrable_sq (r : Row μ N V) : Integrable (fun w => (r.total w)^2) μ := by
  rw [r.square_eq]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => r.finite i j

theorem moment (r : Row μ N V) (hv : 0 ≤ V) :
    (∫ w, (r.total w)^2 ∂μ) ≤ 5 * V * N := by
  have he : ∫ w, (r.total w)^2 ∂μ = ∑ i, ∑ j, r.cov i j := by
    rw [r.square_eq, integral_finsetSum _
      (fun i _ => integrable_finsetSum _ fun j _ => r.finite i j)]
    apply sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => r.finite i j)]
    rfl
  rw [he]
  calc
    _ ≤ ∑ _ : Fin N, 5 * V := sum_le_sum fun i _ => r.cov_row hv i
    _ = _ := by simp [mul_comm]

end Row
end Escape

