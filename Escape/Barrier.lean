import Escape.Completion
import Escape.Paths
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# From finitely many logarithms to a degree-n obstruction

The input consists of sample points, an estimate on their product, and
the approximation on the three forbidden sides of a closed region.
No polynomial, path length or extremal inequality is assumed as input.
-/
noncomputable section
open Polynomial Set
open scoped ENNReal

namespace Escape

def Side (v : ℂ) : Prop := v.re = -1 ∨ v.im = Real.pi ∨ v.im = -Real.pi

lemma exp_back : Real.exp (-(9/10)) < 1/2 := by
  have h₀ := Real.add_one_le_exp (9/20)
  have h₁ : 2 < Real.exp (9/10) := by
    rw [show (9/10 : ℝ) = 9/20 + 9/20 by norm_num, Real.exp_add]
    nlinarith
  rw [Real.exp_neg, ← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) h₁

theorem side_margin {u v : ℂ} (h : ‖u - v‖ ≤ 1/10) (hv : Side v) :
    (Complex.exp u).re ≤ 1/2 := by
  have hr := (Complex.re_le_norm (u-v)).trans h
  rw [Complex.sub_re] at hr
  have hi := (Complex.abs_im_le_norm (u-v)).trans h
  rw [Complex.sub_im, abs_le] at hi
  have hcos : 0 ≤ Real.cos (u.im - v.im) := by
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le <;> linarith [Real.two_le_pi]
  rcases hv with hv | hv | hv
  · apply (Complex.re_le_norm _).trans
    rw [Complex.norm_exp]
    exact (Real.exp_le_exp.mpr (by linarith : u.re ≤ -(9/10))).trans exp_back.le
  · rw [hv, Real.cos_sub_pi] at hcos
    rw [Complex.exp_re]
    exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (neg_nonneg.mp hcos)).trans (by norm_num)
  · rw [hv, sub_neg_eq_add, Real.cos_add_pi] at hcos
    rw [Complex.exp_re]
    exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (neg_nonneg.mp hcos)).trans (by norm_num)

variable {d n e : ℕ}

/-- Discretized product from the contour construction. -/
def sampled (b : Fin d → ℂ) : ℂ[X] := ∏ j, (1 - C (b j)⁻¹ * X)

lemma sampled_degree (b : Fin d → ℂ) : (sampled b).natDegree ≤ d := by
  unfold sampled
  refine (natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin d, (1 : ℕ) := by
      refine Finset.sum_le_sum fun j _ => ?_
      exact (natDegree_sub_le _ _).trans (max_le (by simp)
        ((natDegree_C_mul_le _ X).trans (by simp)))
    _ = d := by simp

lemma sampled_eval (b : Fin d → ℂ) (z : ℂ) :
    (sampled b).eval z = ∏ j, (1 - z / b j) := by
  simp only [sampled, eval_prod, eval_sub, eval_one, eval_mul, eval_C, eval_X,
    div_eq_mul_inv, mul_comm]

lemma sampled_zero (b : Fin d → ℂ) : (sampled b).eval 0 = 1 := by
  simp [sampled_eval]

lemma sampled_bound {b : Fin d → ℂ} (hb : ∀ j, ‖b j‖ ≤ 1) (hb' : ∀ j, b j ≠ 0)
    (hprod : ∏ j, (2 / ‖b j‖) ≤ (4 : ℝ)^e)
    (w : ℂ) (hw : ‖w‖ ≤ 1) : ‖(sampled b).eval w‖ ≤ (4 : ℝ)^e := by
  rw [sampled_eval, norm_prod]
  refine le_trans (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) ?_) hprod
  intro j _
  refine (norm_sub_le _ _).trans ?_
  have hp := norm_pos_iff.mpr (hb' j)
  rw [norm_one, norm_div, le_div_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
  linarith [hb j]

lemma sampled_logs {b : Fin d → ℂ} {z : ℂ} {u : Fin d → ℂ} {v : ℂ}
    (hu : ∀ j, Complex.exp (u j) = 1 - z / b j)
    (happrox : ‖(∑ j, u j) - v‖ ≤ 1/10) (hv : Side v) :
    ((sampled b).eval z).re ≤ 1/2 := by
  have h := side_margin happrox hv
  rw [sampled_eval]
  simpa only [Complex.exp_sum, hu] using h

/-- A convenient explicit choice for the perturbation parameter. -/
def xi (e : ℕ) : ℝ := 1 / (8 * 4 ^ e)

lemma xi_pos (e : ℕ) : 0 < xi e := by unfold xi; positivity

lemma reflected_tail (hn : d + e + 3 ≤ n) :
    (1/4 : ℝ)^(n-d) * (3/2) < xi e / 2 := by
  have hpow : (4 : ℝ)^(e+3) ≤ 4^(n-d) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_add] at hpow
  rw [xi, div_pow, one_pow]
  have h4 : 0 < (4 : ℝ)^e := by positivity
  field_simp
  linarith

def perturb (P : ℂ[X]) (e : ℕ) := 1 + C (xi e : ℂ) * (1 - P)

theorem perturb_stable {P : ℂ[X]} (h : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖P.eval w‖ ≤ (4 : ℝ)^e) :
    stable (perturb P e) := by
  intro w hw
  have hp := xi_pos e
  simp only [perturb, eval_add, eval_one, eval_mul, eval_C, eval_sub,
    add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  have h₁ := norm_sub_le (1 : ℂ) (P.eval w)
  rw [norm_one] at h₁
  calc
    _ ≤ xi e * (1 + (4 : ℝ)^e) :=
      mul_le_mul_of_nonneg_left (h₁.trans (by linarith [h w hw])) hp.le
    _ < _ := by
      have h4 : 1 ≤ (4 : ℝ)^e := one_le_pow₀ (by norm_num)
      unfold xi
      field_simp
      linarith

lemma perturb_margin {P : ℂ[X]} {z : ℂ} (h : (P.eval z).re ≤ 1/2) :
    1 + xi e / 2 ≤ ((perturb P e).eval z).re := by
  simp only [perturb, eval_add, eval_one, eval_mul, eval_C, eval_sub, Complex.add_re,
    Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.sub_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  nlinarith [xi_pos e]

/-- Geometric and quadrature data for a single application of the barrier.
The coordinates v are the strip coordinates after multiplication by λ. -/
structure Gate (d e : ℕ) (radius : ℝ) where
  region : Set ℂ
  closed : IsClosed region
  origin : 0 ∈ region
  small : ∀ z ∈ region, ‖z‖ ≤ 1/4
  height : ℂ → ℝ
  start : height 0 = 0
  short : LocalShort height region
  nodes : Fin d → ℂ
  inside : ∀ j, ‖nodes j‖ ≤ 1
  nonzero : ∀ j, nodes j ≠ 0
  product : ∏ j, (2 / ‖nodes j‖) ≤ (4 : ℝ)^e
  boundary : ∀ z ∈ frontier region, radius ≤ height z ∨
    ∃ (u : Fin d → ℂ) (v : ℂ), (∀ j, Complex.exp (u j) = 1 - z / nodes j) ∧
      ‖(∑ j, u j) - v‖ ≤ 1/10 ∧ Side v

/-- Construct a polynomial at the requested degree and prove the universal
path obstruction for it. -/
theorem Gate.realize {radius : ℝ} (g : Gate d e radius) (hn : d + e + 3 ≤ n) :
    ∃ f : ℂ[X], f.Monic ∧ f.natDegree = n ∧ f.rootSet ℂ ⊆ Metric.sphere 0 1 ∧
      f.eval 0 = 1 ∧ ENNReal.ofReal radius ≤ L f := by
  let P := sampled g.nodes
  let Q := perturb P e
  have hq : Q.natDegree ≤ d := by
    unfold Q perturb
    rw [natDegree_one_add]
    exact (natDegree_C_mul_le _ _).trans
      ((natDegree_sub_le _ _).trans (max_le (by simp) (sampled_degree _)))
  have hqn : Q.natDegree < n := by omega
  have hq₀ : Q.eval 0 = 1 := by simp [Q, perturb, P, sampled_zero]
  have hs : stable Q :=
    perturb_stable (sampled_bound g.inside g.nonzero g.product)
  obtain ⟨hm,hdeg,hzero⟩ := complete_monic hqn hq₀
  refine ⟨complete n Q, hm, hdeg, complete_roots hqn hs.nonzero, hzero, ?_⟩
  refine barrier_length g.closed g.short g.origin g.start
    (fun z hz => (g.small z hz).trans_lt (by norm_num)) ?_
  intro z hz hz'
  rcases g.boundary z hz with h | ⟨u,v,hu,happrox,hv⟩
  · exact h
  have hmem : z ∈ g.region := g.closed.closure_eq ▸ frontier_subset_closure hz
  have hmarg := perturb_margin (e := e) (sampled_logs hu happrox hv)
  exact ((wall_exclusion (by omega) hq hs (g.small z hmem) hmarg (reflected_tail hn)).not_ge hz').elim

theorem Gate.lower {radius : ℝ} (g : Gate d e radius) (hn : d + e + 3 ≤ n) :
    ENNReal.ofReal radius ≤ Wcircle n := by
  obtain ⟨_,hm,hd,hr,_,hl⟩ := g.realize hn
  exact hl.trans (witness_le hm hd hr)

end Escape

