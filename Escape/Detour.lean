import Escape.Packing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A three-radius detour test for Hausdorff length

The argument on the exterior of a test circle works even for a
self-intersecting path which may leave the unit disk. No existence or
regularity of a length-minimizer is assumed.
-/
noncomputable section
open Set Metric MeasureTheory Polynomial
open scoped ENNReal ComplexConjugate

namespace Escape.Detour

theorem length_split {s : Set ℂ} {w : ℂ} {t D : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hD : 0 ≤ D) (hw : ‖w‖ = 1) (hc : IsPreconnected s) (h₀ : 0 ∈ s) (hw' : w ∈ s)
    (h : ∀ z ∈ s, ‖z‖ = t → D ≤ dist z w) :
    ENNReal.ofReal (t + D) ≤ length s := by
  have hinner := length_in_ball hc h₀ hw' (r := t) (by simpa [hw] using ht')
  let R := (ball (0 : ℂ) t)ᶜ
  have hR : IsClosed R := isOpen_ball.isClosed_compl
  have hmem : w ∈ R := by simpa [R, hw] using ht'
  have hnot : (0 : ℂ) ∉ R := by simp [R,ht]
  have hf : ∀ z ∈ s, z ∈ frontier R → D ≤ dist z w := by
    intro z hz hfront
    apply h z hz
    simpa [R, frontier_compl, frontier_ball _ ht.ne'] using hfront
  have hl := radial_short w
  have hi := cross_levels hR hl.continuous.continuousOn hmem (dist_self w)
    hc hw' h₀ hnot hf
  have houter : ENNReal.ofReal D ≤ length (s \ ball 0 t) := by
    calc
      _ = μH[1] (Ico 0 D) := by rw [hausdorffMeasure_real, Real.volume_Ico, sub_zero]
      _ ≤ μH[1] ((fun z => dist z w) '' (s ∩ R)) := measure_mono hi
      _ ≤ μH[1] (s ∩ R) := by
        simpa using hl.hausdorffMeasure_image_le (d := 1) zero_le_one (s ∩ R)
      _ = _ := rfl
  rw [ENNReal.ofReal_add ht.le hD]
  unfold length at *
  exact (add_le_add hinner houter).trans_eq (measure_inter_add_sdiff _ isOpen_ball.measurableSet)

lemma circle_eq {u : ℂ} (hu : ‖u‖ = 1) : u.re^2 + u.im^2 = 1 := by
  have h := Complex.sq_norm_sub_sq_re u
  rw [hu] at h
  linarith

/-- Orthogonal projection onto the direction of the terminal point. -/
lemma chord {u w : ℂ} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    1 - t + t/2 * (u.re - w.re)^2 ≤ dist ((t:ℂ)*u) w := by
  have h := Complex.re_le_norm ((w - (t:ℂ)*u) * conj w)
  rw [norm_mul, Complex.norm_conj, hw, mul_one] at h
  simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im] at h
  rw [dist_comm, Complex.dist_eq]
  linarith [circle_eq hw, congrArg (fun a : ℝ => t*a) (circle_eq hw),
    congrArg (fun a : ℝ => t*a) (circle_eq hu),
    mul_nonneg ht (sq_nonneg (u.im - w.im))]

/-- Coordinates for the tests. The exit interval is [a,b]. The small
circle excludes [-1,c]. The other interior circle excludes [d,1]. -/
structure Bars where
  r : ℝ
  s : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def Pays (p : Bars) (ε : ℝ) : Prop :=
  0 < p.r ∧ p.r ≤ 1 ∧ 0 < p.s ∧ p.s ≤ 1 ∧ p.a ≤ p.c ∧ p.d ≤ p.b ∧
  ε ≤ p.r / 2 * (p.c-p.a)^2 ∧ ε ≤ p.s / 2 * (p.b-p.d)^2

def Forbid (f : ℂ[X]) (t l h : ℝ) : Prop :=
  ∀ u : ℂ, ‖u‖ = 1 → l ≤ u.re → u.re ≤ h → 1 < ‖f.eval ((t:ℂ)*u)‖^2

def Blocks (p : Bars) (f : ℂ[X]) : Prop :=
  Forbid f p.r (-1) p.c ∧ Forbid f 1 p.a p.b ∧ Forbid f p.s p.d 1

theorem Forbid.mul {f g : ℂ[X]} {t l h : ℝ} (hf : Forbid f t l h)
    (hg : Forbid g t l h) : Forbid (f*g) t l h := by
  intro u hu hl hh
  rw [eval_mul, norm_mul, mul_pow]
  exact (hf _ hu hl hh).trans_le
    (le_mul_of_one_le_right (sq_nonneg _) (hg _ hu hl hh).le)

theorem Blocks.mul {f g : ℂ[X]} {p : Bars} (hf : Blocks p f) (hg : Blocks p g) :
    Blocks p (f*g) :=
  ⟨hf.1.mul hg.1, hf.2.1.mul hg.2.1, hf.2.2.mul hg.2.2⟩

lemma allowed_sq {z : ℂ} (h : ‖z‖ ≤ 1) : ‖z‖^2 ≤ 1 := by
  nlinarith [norm_nonneg z]

lemma direction {z : ℂ} {t : ℝ} (ht : 0 < t) (hz : ‖z‖ = t) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ (t:ℂ)*u = z := by
  refine ⟨z / (t:ℂ),?_,?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, hz, div_self ht.ne']
  · exact mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr ht.ne')

theorem lower {f : ℂ[X]} {p : Bars} {ε : ℝ} (hp : Pays p ε)
    (hf : Blocks p f) : ENNReal.ofReal (1+ε) ≤ L f := by
  obtain ⟨hr,hr',hs,hs',hac,hdb,hl,hu⟩ := hp
  refine le_iInf fun w => le_iInf fun hw => le_iInf fun γ => le_iInf fun hγ => ?_
  have hw' := allowed_sq (show ‖f.eval w‖ ≤ 1 from hγ γ.target_mem_range)
  have hc := isPreconnected_range γ.continuous
  by_cases h : w.re < p.a
  · let D := 1 - p.r + p.r / 2 * (p.c-p.a)^2
    have hd : 0 ≤ D := add_nonneg (sub_nonneg.mpr hr') (by positivity)
    have hwit : 1+ε ≤ p.r+D := by unfold D; linarith
    refine (ENNReal.ofReal_le_ofReal hwit).trans
      (length_split hr hr' hd hw hc γ.source_mem_range γ.target_mem_range ?_)
    intro z hz he
    obtain ⟨u,hun,rfl⟩ := direction hr he
    have hu' : p.c < u.re := by
      by_contra! hle
      have hmin := (abs_le.mp ((Complex.abs_re_le_norm u).trans_eq hun)).1
      exact (hf.1 u hun hmin hle).not_ge (allowed_sq (hγ hz))
    have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hac)
      (by linarith : p.c-p.a ≤ u.re-w.re) 2
    exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq (by positivity)))
      (chord hun hw hr.le)
  · have hw₁ : p.b < w.re := by
      by_contra! hle
      have bad := hf.2.1 w hw (le_of_not_gt h) hle
      simp only [Complex.ofReal_one, one_mul] at bad
      exact bad.not_ge hw'
    let D := 1 - p.s + p.s / 2 * (p.b-p.d)^2
    have hd : 0 ≤ D := add_nonneg (sub_nonneg.mpr hs') (by positivity)
    have hwit : 1+ε ≤ p.s+D := by unfold D; linarith
    refine (ENNReal.ofReal_le_ofReal hwit).trans
      (length_split hs hs' hd hw hc γ.source_mem_range γ.target_mem_range ?_)
    intro z hz he
    obtain ⟨u,hun,rfl⟩ := direction hs he
    have hu' : u.re < p.d := by
      by_contra! hle
      have hmax := (abs_le.mp ((Complex.abs_re_le_norm u).trans_eq hun)).2
      exact (hf.2.2 u hun hle hmax).not_ge (allowed_sq (hγ hz))
    have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hdb)
      (by linarith : p.b-p.d ≤ w.re-u.re) 2
    rw [sub_sq_comm w.re u.re] at hsq
    have hsq' : (p.b-p.d)^2 ≤ (u.re-w.re)^2 := by linarith
    exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq' (by positivity)))
      (chord hun hw hs.le)

end Escape.Detour

