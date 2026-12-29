import Escape.Detour

/-!
# Unit-circle building blocks for the uniform detour estimate

The class of products and the strategy of using common forbidden arcs
are adapted from J. Soriano with OpenAI Codex, Note III, Section 2.
The parameters, thresholds, degree progression and proofs here are separate.
-/
noncomputable section
open Polynomial Metric
open scoped ENNReal

namespace Escape.Detour

def Valid (n : ℕ) (f : ℂ[X]) : Prop :=
  f.Monic ∧ f.natDegree = n ∧ ∀ z : ℂ, f.eval z = 0 → ‖z‖ = 1

variable {n m : ℕ} {f g : ℂ[X]}

lemma Valid.mul (hf : Valid n f) (hg : Valid m g) : Valid (n+m) (f*g) := by
  refine ⟨hf.1.mul hg.1, ?_, ?_⟩
  · rw [natDegree_mul hf.1.ne_zero hg.1.ne_zero, hf.2.1, hg.2.1]
  intro z hz
  rw [eval_mul] at hz
  exact (mul_eq_zero.mp hz).elim (hf.2.2 z) (hg.2.2 z)

lemma Valid.pow (hf : Valid n f) (k : ℕ) : Valid (k*n) (f^k) := by
  refine ⟨hf.1.pow k, by rw [natDegree_pow,hf.2.1], ?_⟩
  intro z hz
  rw [eval_pow] at hz
  by_contra hn
  exact pow_ne_zero k (fun he => hn (hf.2.2 z he)) hz

lemma Valid.circle (hf : Valid n f) : f.rootSet ℂ ⊆ sphere 0 1 := by
  intro z hz
  rw [mem_sphere, dist_zero_right]
  exact hf.2.2 z (by simpa using (mem_rootSet.mp hz).2)

def lin (a : ℝ) : ℂ[X] := X - C (a : ℂ)

lemma valid_lin {a : ℝ} (ha : |a| = 1) : Valid 1 (lin a) := by
  refine ⟨monic_X_sub_C _, natDegree_X_sub_C _, ?_⟩
  intro z hz
  simp only [lin, eval_sub, eval_X, eval_C, sub_eq_zero] at hz
  rw [hz, Complex.norm_real, Real.norm_eq_abs, ha]

def pair (a : ℝ) : ℂ[X] := X^2 - C ((2*a : ℝ) : ℂ) * X + 1

lemma valid_pair {a : ℝ} (ha : a^2 < 1) : Valid 2 (pair a) := by
  have hd : (pair a).natDegree ≤ 2 := by
    unfold pair
    refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
    exact (natDegree_sub_le _ _).trans (max_le (by simp)
      ((natDegree_C_mul_le _ _).trans (by simp)))
  have hl : (pair a).coeff 2 = 1 := by
    simp [pair, coeff_X_pow, coeff_one]
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one _ hd hl,
    natDegree_eq_of_le_of_coeff_ne_zero hd (hl.symm ▸ one_ne_zero), ?_⟩
  intro z hz
  have hr := congrArg Complex.re hz
  have hi := congrArg Complex.im hz
  simp only [pair, eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_one,
    sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.zero_re, Complex.add_im, Complex.sub_im, Complex.mul_im,
    Complex.one_im, Complex.zero_im] at hr hi
  have hprod : z.im * (z.re-a) = 0 := by linarith
  rcases mul_eq_zero.mp hprod with hy | hx
  · exfalso
    rw [hy] at hr
    nlinarith [sq_nonneg (z.re-a)]
  · have h₁ := Complex.sq_norm_sub_sq_re z
    have he : ‖z‖^2 = 1 := by rw [sub_eq_zero.mp hx] at h₁ hr; linarith
    nlinarith [norm_nonneg z]

/-- Real polynomial for the squared norm of a conjugate pair. -/
def pairValue (a t x : ℝ) := (1-t^2)^2 + (2*a*t)^2 - 4*a*t*(1+t^2)*x + 4*t^2*x^2

theorem pair_formula {u : ℂ} (hu : ‖u‖ = 1) (a t : ℝ) :
    ‖(pair a).eval ((t:ℂ)*u)‖^2 = pairValue a t u.re := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [pair, eval_add, eval_sub, eval_X, eval_mul, eval_C, eval_one,
    sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.one_im]
  calc
    _ = pairValue a t u.re + (u.re^2+u.im^2-1) *
      (t^4 * (u.re^2+u.im^2+1) + 4*a^2*t^2 - 4*a*t^3*u.re - 2*t^2) := by
        unfold pairValue
        ring
    _ = _ := by rw [circle_eq hu]; ring

lemma lin_formula {u : ℂ} (hu : ‖u‖ = 1) (a t : ℝ) :
    ‖(lin a).eval ((t:ℂ)*u)‖^2 = a^2 + t^2 - 2*a*t*u.re := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [lin, eval_sub, eval_X, eval_C, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_im, Complex.mul_im]
  linarith [congrArg (fun r : ℝ => t^2 * r) (circle_eq hu)]

structure Block where
  j : ℕ
  l : ℕ
  k : ℕ
  m : ℕ
  a : ℝ
  b : ℝ

namespace Block

def poly (q : Block) : ℂ[X] :=
  (lin 1)^q.j * (lin (-1))^q.l * (pair q.a)^q.k * (pair (-q.b))^q.m

def value (q : Block) (t x : ℝ) : ℝ :=
  (1+t^2-2*t*x)^q.j * (1+t^2+2*t*x)^q.l *
    (pairValue q.a t x)^q.k * (pairValue (-q.b) t x)^q.m

theorem valid (q : Block) (ha : q.a^2 < 1) (hb : q.b^2 < 1) :
    Valid (q.j + q.l + 2*(q.k+q.m)) q.poly := by
  have hm := valid_pair (a := -q.b) (by simpa using hb)
  have hz := (((valid_lin (a := 1) (by norm_num)).pow q.j).mul
    ((valid_lin (a := -1) (by norm_num)).pow q.l)).mul ((valid_pair ha).pow q.k)
  rw [show q.j + q.l + 2*(q.k+q.m) = q.j*1+q.l*1+q.k*2+q.m*2 by omega]
  exact hz.mul (hm.pow q.m)

lemma powsq (z : ℂ) (k : ℕ) : ‖z^k‖^2 = (‖z‖^2)^k := by
  rw [norm_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]

theorem formula (q : Block) (t : ℝ) {u : ℂ} (hu : ‖u‖ = 1) :
    ‖q.poly.eval ((t:ℂ)*u)‖^2 = q.value t u.re := by
  unfold poly
  simp only [eval_mul, eval_pow, norm_mul, mul_pow, powsq,
    lin_formula hu, pair_formula hu, value]
  ring

theorem test (q : Block) {t L H : ℝ} (cert : ∀ x : ℝ, L ≤ x → x ≤ H → 1 < q.value t x) :
    Forbid q.poly t L H := by
  intro u hu hl hh
  rw [formula _ _ hu]
  exact cert u.re hl hh

end Block

def Built (p : Bars) (n : ℕ) := ∃ f : ℂ[X], Valid n f ∧ Blocks p f

lemma Built.mul {p : Bars} (h : Built p n) (h' : Built p m) : Built p (n+m) := by
  obtain ⟨f,hf,hb⟩ := h
  obtain ⟨g,hg,hb'⟩ := h'
  exact ⟨f*g, hf.mul hg, hb.mul hb'⟩

theorem Built.bound {p : Bars} {ε : ℝ} (h : Built p n) (hp : Pays p ε) :
    ENNReal.ofReal (1+ε) ≤ Wcircle n := by
  obtain ⟨f,hf,hh⟩ := h
  exact (lower hp hh).trans (witness_le hf.1 hf.2.1 hf.circle)

end Escape.Detour

