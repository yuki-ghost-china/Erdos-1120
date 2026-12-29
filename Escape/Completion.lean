import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Self-inversive completion (Sections 9–10)

All statements in this file are independent of the numerical certificate.
The unit-circle assertion uses Mathlib's complex maximum modulus principle.
-/
noncomputable section
open Polynomial Metric
open scoped ComplexConjugate

namespace Escape

/-- Conjugate reversal padded to degree n. -/
def flipAt (n : ℕ) (Q : ℂ[X]) : ℂ[X] :=
  (Q.reflect n).map (starRingEnd ℂ)

def complete (n : ℕ) (Q : ℂ[X]) : ℂ[X] := Q + flipAt n Q

variable {Q : ℂ[X]} {n d : ℕ} {z : ℂ}

theorem flip_eval (hq : Q.natDegree ≤ n) (hz : z ≠ 0) :
    (flipAt n Q).eval z = z ^ n * conj (Q.eval (conj z⁻¹)) := by
  let _ : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz)
  have h := eval₂_reflect_mul_pow (starRingEnd ℂ) z⁻¹ n Q hq
  rw [invOf_eq_inv, inv_inv, inv_pow, ← eval_map] at h
  have he : Q.eval₂ (starRingEnd ℂ) z⁻¹ = conj (Q.eval (conj z⁻¹)) := by
    simpa using (eval₂_at_apply (p := Q) (starRingEnd ℂ) (conj z⁻¹))
  rw [he] at h
  change (flipAt n Q).eval z * (z ^ n)⁻¹ = _ at h
  rw [← h, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ hz), mul_one]

theorem flip_complete (n : ℕ) (Q : ℂ[X]) :
    flipAt n (complete n Q) = complete n Q := by
  ext i
  simp [flipAt, complete, add_comm]

theorem complete_degree_le (hq : Q.natDegree ≤ n) :
    (complete n Q).natDegree ≤ n := by
  refine natDegree_add_le _ _ |>.trans (max_le hq ?_)
  exact natDegree_map_le.trans (natDegree_reflect_le.trans (max_le le_rfl hq))

theorem complete_monic (hq : Q.natDegree < n) (h0 : Q.eval 0 = 1) :
    (complete n Q).Monic ∧ (complete n Q).natDegree = n ∧ (complete n Q).eval 0 = 1 := by
  have hdeg := complete_degree_le hq.le
  have hc : (complete n Q).coeff n = 1 := by
    simp [complete, flipAt, coeff_eq_zero_of_natDegree_lt hq, coeff_zero_eq_eval_zero, h0]
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one n hdeg hc,
    natDegree_eq_of_le_of_coeff_ne_zero hdeg (hc ▸ one_ne_zero), ?_⟩
  rw [← coeff_zero_eq_eval_zero, complete, coeff_add, coeff_zero_eq_eval_zero, h0,
    flipAt, coeff_map, coeff_reflect, revAt_zero, coeff_eq_zero_of_natDegree_lt hq,
    map_zero, add_zero]

theorem flip_factor (hq : Q.natDegree ≤ d) (hd : d ≤ n) :
    flipAt n Q = X ^ (n-d) * flipAt d Q := by
  have h := reflect_mul (1 : ℂ[X]) Q (F := n-d) (by simp) hq
  rw [Nat.sub_add_cancel hd, one_mul, reflect_one] at h
  simp [flipAt, h]

/-- The quotient of the reversed polynomial by Q has modulus one at
the boundary and at most one throughout the closed unit disk. -/
theorem flip_norm_le (hq : Q.natDegree ≤ d)
    (hfree : ∀ w : ℂ, ‖w‖ ≤ 1 → Q.eval w ≠ 0) (hz : ‖z‖ ≤ 1) :
    ‖(flipAt d Q).eval z‖ ≤ ‖Q.eval z‖ := by
  let R := fun w => (flipAt d Q).eval w / Q.eval w
  have hd : DifferentiableOn ℂ R (closure (ball (0 : ℂ) 1)) := by
    refine (flipAt d Q).differentiable.differentiableOn.div Q.differentiable.differentiableOn ?_
    intro w hw
    exact hfree w (by simpa [closure_ball _ one_ne_zero] using hw)
  have hb : ∀ w ∈ frontier (ball (0 : ℂ) 1), ‖R w‖ ≤ 1 := by
    intro w hw
    have hu : ‖w‖ = 1 := by simpa [frontier_ball _ one_ne_zero] using hw
    have hn : w ≠ 0 := by intro h; simp [h] at hu
    unfold R
    rw [norm_div, flip_eval hq hn, Complex.inv_eq_conj hu, starRingEnd_self_apply,
      norm_mul, norm_pow, hu, one_pow, one_mul, Complex.norm_conj,
      div_self (norm_ne_zero_iff.mpr (hfree w hu.le))]
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    hd.diffContOnCl hb (z := z) (by simpa [closure_ball _ one_ne_zero] using hz)
  unfold R at h
  rwa [norm_div, div_le_iff₀ (norm_pos_iff.mpr (hfree z hz)), one_mul] at h

theorem complete_no_inner_zero (hq : Q.natDegree < n)
    (hfree : ∀ w : ℂ, ‖w‖ ≤ 1 → Q.eval w ≠ 0) (hz : ‖z‖ < 1) :
    (complete n Q).eval z ≠ 0 := by
  have hlt : ‖(flipAt n Q).eval z‖ < ‖Q.eval z‖ := by
    rw [flip_factor (le_refl Q.natDegree) hq.le, eval_mul, eval_pow, eval_X, norm_mul, norm_pow]
    calc
      _ ≤ ‖z‖ ^ (n - Q.natDegree) * ‖Q.eval z‖ := by
        exact mul_le_mul_of_nonneg_left (flip_norm_le le_rfl hfree hz.le) (by positivity)
      _ < _ := mul_lt_of_lt_one_left (norm_pos_iff.mpr (hfree z hz.le))
        (pow_lt_one₀ (norm_nonneg _) hz (Nat.sub_pos_of_lt hq).ne')
  rw [complete, eval_add]
  intro h
  rw [eq_neg_of_add_eq_zero_right h, norm_neg] at hlt
  exact (lt_irrefl _) hlt

theorem complete_roots (hq : Q.natDegree < n)
    (hfree : ∀ w : ℂ, ‖w‖ ≤ 1 → Q.eval w ≠ 0) :
    (complete n Q).rootSet ℂ ⊆ sphere 0 1 := by
  intro z hz
  have h : (complete n Q).eval z = 0 := by simpa using (mem_rootSet.mp hz).2
  rw [mem_sphere, dist_zero_right]
  apply le_antisymm
  · by_contra! hlarge
    have hn : z ≠ 0 := by intro h0; norm_num [h0] at hlarge
    have hf := flip_eval (complete_degree_le hq.le) hn
    rw [flip_complete, h, eq_comm, mul_eq_zero] at hf
    have hw : ‖conj z⁻¹‖ < 1 := by
      rw [Complex.norm_conj, norm_inv]
      exact inv_lt_one_of_one_lt₀ hlarge
    exact complete_no_inner_zero hq hfree hw
      (by simpa using hf.resolve_left (pow_ne_zero n hn))
  · exact le_of_not_gt fun hlt => complete_no_inner_zero hq hfree hlt h

/-- Stability assumptions for the small perturbation of the constant one. -/
def stable (Q : ℂ[X]) : Prop := ∀ w : ℂ, ‖w‖ ≤ 1 → ‖Q.eval w - 1‖ < 1 / 2

theorem stable.nonzero (h : stable Q) : ∀ w : ℂ, ‖w‖ ≤ 1 → Q.eval w ≠ 0 := by
  intro w hw he
  have hh := h w hw
  rw [he, zero_sub, norm_neg, norm_one] at hh
  norm_num at hh

theorem stable.bound (h : stable Q) (hz : ‖z‖ ≤ 1) : ‖Q.eval z‖ < 3/2 := by
  have hh := norm_sub_norm_le (Q.eval z) 1
  rw [norm_one] at hh
  linarith [h z hz]

/-- A wall where the unreflected part has a positive real margin is
excluded from the lemniscate whenever the reflected tail is small. -/
theorem wall_exclusion {ξ : ℝ} (hd : d ≤ n) (hq : Q.natDegree ≤ d) (hs : stable Q)
    (hz : ‖z‖ ≤ 1/4) (hr : 1 + ξ/2 ≤ (Q.eval z).re)
    (htail : (1/4 : ℝ)^(n-d) * (3/2) < ξ/2) :
    1 < ‖(complete n Q).eval z‖ := by
  have hz' : ‖z‖ ≤ 1 := by linarith
  have ht : ‖(flipAt n Q).eval z‖ < ξ/2 := by
    rw [flip_factor hq hd, eval_mul, eval_pow, eval_X, norm_mul, norm_pow]
    exact lt_of_le_of_lt (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz _)
      ((flip_norm_le hq hs.nonzero hz').trans (hs.bound hz').le)
      (norm_nonneg _) (by positivity)) htail
  have ha := Complex.abs_re_le_norm ((flipAt n Q).eval z)
  refine lt_of_lt_of_le ?_ (Complex.re_le_norm _)
  rw [complete, eval_add, Complex.add_re]
  linarith [neg_le_abs ((flipAt n Q).eval z).re]

end Escape

