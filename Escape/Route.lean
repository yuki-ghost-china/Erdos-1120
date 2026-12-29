import Escape.Blocks
import Mathlib.Analysis.Convex.PathConnected

/-!
# One common, explicit legal path

This separately certifies that the lower bounds for the block witnesses
do not rely on an empty infimum. The upper bound is for those witnesses,
not for the supremum over all admissible polynomials.
-/
noncomputable section
open Polynomial Set MeasureTheory
open scoped ENNReal

namespace Escape.Detour

def joint : ℂ := ⟨0,1/75⟩
def outlet : ℂ := ⟨-168/457,425/457⟩
def route : Path (0 : ℂ) outlet :=
  (Path.segment 0 joint).trans (Path.segment joint outlet)

theorem outlet_norm : ‖outlet‖ = 1 := by
  have h : ‖outlet‖^2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [outlet]
  nlinarith [norm_nonneg outlet]

theorem short_route : length (range route) ≤ ENNReal.ofReal (1001 / 1000) := by
  have hl : dist (0 : ℂ) joint = 1/75 := by
    rw [dist_zero_left]
    have h : ‖joint‖^2 = (1/75 : ℝ)^2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      norm_num [joint]
    nlinarith [norm_nonneg joint]
  have hr : dist joint outlet ≤ 1001/1000 - 1/75 := by
    have h : dist joint outlet ^ 2 ≤ (1001/1000 - 1/75 : ℝ)^2 := by
      rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
      norm_num [Complex.sub_re, Complex.sub_im, joint, outlet]
    nlinarith
  rw [length, route, Path.trans_range, Path.range_segment, Path.range_segment]
  refine le_trans (measure_union_le _ _) ?_
  rw [hausdorffMeasure_segment, hausdorffMeasure_segment, edist_dist, edist_dist,
    ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
  exact ENNReal.ofReal_le_ofReal (by linarith)

def Passes (f : ℂ[X]) : Prop := range route ⊆ {z | ‖f.eval z‖ ≤ 1}

theorem Passes.bound {f : ℂ[X]} (h : Passes f) :
    L f ≤ ENNReal.ofReal (1001 / 1000) := by
  refine iInf_le_of_le outlet (iInf_le_of_le outlet_norm
    (iInf_le_of_le route (iInf_le_of_le h short_route)))

theorem Passes.mul {f g : ℂ[X]} (hf : Passes f) (hg : Passes g) : Passes (f*g) := by
  intro z hz
  change ‖(f*g).eval z‖ ≤ 1
  rw [eval_mul, norm_mul]
  exact (mul_le_mul (hf hz) (hg hz) (norm_nonneg _) zero_le_one).trans (by simp)

def pairXY (a x y : ℝ) : ℝ :=
  (x^2-y^2-2*a*x+1)^2 + (2*y*(x-a))^2

def Block.xy (q : Block) (x y : ℝ) : ℝ :=
  ((x-1)^2+y^2)^q.j * ((x+1)^2+y^2)^q.l *
    (pairXY q.a x y)^q.k * (pairXY (-q.b) x y)^q.m

lemma pair_xy (z : ℂ) (a : ℝ) : ‖(pair a).eval z‖^2 = pairXY a z.re z.im := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [pair, pairXY, sq, eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_one,
    Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.add_im,
    Complex.sub_im, Complex.mul_im, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma lin_xy (z : ℂ) (a : ℝ) : ‖(lin a).eval z‖^2 = (z.re-a)^2 + z.im^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [lin, sq]

theorem Block.xy_formula (q : Block) (z : ℂ) :
    ‖q.poly.eval z‖^2 = q.xy z.re z.im := by
  simp only [poly, eval_mul, eval_pow, norm_mul, mul_pow, powsq, lin_xy, pair_xy,
    sub_neg_eq_add, xy]

theorem Block.route_test (q : Block)
    (first : ∀ t ∈ Icc (0 : ℝ) 1, q.xy 0 (t/75) ≤ 1)
    (second : ∀ t ∈ Icc (0 : ℝ) 1,
      q.xy (-168/457*t) ((1-t)/75+425/457*t) ≤ 1) :
    Passes q.poly := by
  intro z hz
  have h : q.xy z.re z.im ≤ 1 := by
    rw [route, Path.trans_range] at hz
    rcases hz with ⟨t,rfl⟩ | ⟨t,rfl⟩
    · rw [Path.segment_apply, AffineMap.lineMap_apply_module]
      convert first t t.property using 2 <;>
        simp [joint, Complex.real_smul, Complex.mul_re, Complex.mul_im]
      all_goals ring
    · rw [Path.segment_apply, AffineMap.lineMap_apply_module]
      convert second t t.property using 2 <;>
        simp [joint, outlet, Complex.real_smul, Complex.mul_re, Complex.mul_im] <;> ring
  rw [← q.xy_formula] at h
  change ‖q.poly.eval z‖ ≤ 1
  nlinarith

end Escape.Detour

