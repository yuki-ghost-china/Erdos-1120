import Escape.Selection
import Escape.Packing

/-!
# Geometry of the deterministic grid

For depth k there are k+1 layers, but M = 30^k grid heights. All
normalizations in this file use this indexing convention.
-/
noncomputable section
open Real Set
open scoped ENNReal

namespace Escape

def count (k : ℕ) : ℕ := 30^k
def width (k : ℕ) : ℝ := (150777624 / 10^9) / count k
def level {k : ℕ} (i : Fin (count k)) : ℝ := -1/2 + ((i.val : ℝ) + 1/2) / count k
def center {k : ℕ} (i : Fin (count k)) : ℂ := ⟨0,level i⟩
def tip : ℂ := ⟨0,1⟩
def base : ℂ := ⟨0,-1⟩
def probe {k : ℕ} (i : Fin (count k)) : ℂ := center i + (width k / 2 : ℝ)

lemma count_pos (k : ℕ) : 0 < count k := by unfold count; positivity
lemma count_pos' (k : ℕ) : 0 < (count k : ℝ) := by exact_mod_cast count_pos k
lemma width_pos (k : ℕ) : 0 < width k := by
  unfold width
  have := count_pos' k
  positivity

variable {k : ℕ}

theorem level_bounds (i : Fin (count k)) : -(1/2) < level i ∧ level i < 1/2 := by
  have hi : (i.val : ℝ) + 1 ≤ count k := by exact_mod_cast i.isLt
  have hp := count_pos' k
  unfold level
  have hc : ((i.val : ℝ) + 1/2) / count k < 1 := by rw [div_lt_iff₀ hp]; linarith
  constructor
  · linarith [show 0 < ((i.val : ℝ) + 1/2) / count k by positivity]
  · linarith

theorem grid_step {i j : Fin (count k)} (h : i.val < j.val) :
    4 * width k ≤ level j - level i := by
  have hc : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
  have hp := count_pos' k
  unfold level width
  field_simp
  linarith

lemma im_dist (z w : ℂ) : z.im - w.im ≤ dist z w := by
  rw [Complex.dist_eq, ← Complex.sub_im]
  exact (le_abs_self _).trans (Complex.abs_im_le_norm _)

theorem grid_sep {i j : Fin (count k)} (h : i ≠ j)
    {z w : ℂ} (hz : z.im = level i) (hw : w.im = level j) :
    2 * width k ≤ dist z w := by
  have hp := width_pos k
  rcases lt_or_gt_of_ne h with hij | hij
  · have hx := im_dist w z
    rw [hz, hw, dist_comm] at hx
    linarith [grid_step (show i.val < j.val from hij)]
  · have hx := im_dist z w
    rw [hz, hw] at hx
    linarith [grid_step (show j.val < i.val from hij)]

theorem tip_sep {i : Fin (count k)} {z : ℂ} (hz : z.im = level i) :
    2 * width k ≤ dist z tip := by
  have hs : 2 * width k ≤ 1/2 := by
    have h : (1 : ℝ) ≤ count k := by exact_mod_cast count_pos k
    have hp := count_pos' k
    unfold width
    field_simp
    linarith
  have hi := im_dist tip z
  rw [hz, dist_comm] at hi
  change 1 - level i ≤ dist z tip at hi
  linarith [(level_bounds i).2]

theorem probe_dist (i : Fin (count k)) :
    dist (center i) (probe i) = width k / 2 := by
  have hw := width_pos k
  simp [probe, Complex.norm_real, hw.le]

/-- Only the equal-radius consequence of quasisymmetry is needed here. -/
def WeakQS (F : ℂ → ℂ) (K : ℝ) : Prop :=
  ∀ x y z, dist x y ≤ dist x z → dist (F x) (F y) ≤ K * dist (F x) (F z)

theorem compare_probe {K : ℝ} {F : ℂ → ℂ} (hq : WeakQS F K)
    {z w : ℂ} {i : Fin (count k)} (hc : dist z (center i) ≤ width k)
    (hsep : 2 * width k ≤ dist z w) :
    dist (F (center i)) (F (probe i)) ≤ 2 * K * dist (F z) (F w) := by
  have hp : dist z (probe i) ≤ dist z w := by
    have ht := dist_triangle z (center i) (probe i)
    rw [probe_dist] at ht
    linarith [width_pos k]
  have h₁ := hq z (center i) w (by linarith [width_pos k])
  have h₂ := hq z (probe i) w hp
  rw [dist_comm (F z) (F (center i))] at h₁
  linarith [dist_triangle (F (center i)) (F z) (F (probe i))]

/-- The good crossings are numerous enough to cancel the sampling width. -/
theorem grid_mass (A : Finset (Fin (count k))) (h : count k ≤ 2*A.card) :
    (150777624 / 10^9 : ℝ) / 2 ≤ A.card * width k := by
  have hc : (count k : ℝ) ≤ 2 * A.card := by exact_mod_cast h
  have hp := count_pos' k
  unfold width
  field_simp
  linarith

end Escape

