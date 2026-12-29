import Escape.Grid

/-!
# From two winding estimates to a lower bound for every continuum

The conformal and quasiconformal inputs are explicit fields of Shape.
The Green level, simultaneous height constraints, packing, and conversion
of the number of crossings to length are proved below.
-/
noncomputable section
open Real Set MeasureTheory
open scoped ENNReal

namespace Escape

def depth (D : ℝ) (k : ℕ) : ℝ := D + ((k : ℝ) + 1) * energy
def threshold (D : ℝ) (k : ℕ) : ℝ := exp (-(depth D k))
def amplitude (B : ℝ) : ℝ := (150777624 / 10^9) / 2 * B

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {k : ℕ} {V G E D K B : ℝ}
  {rows : Fin (count k) → Trial μ (k+1) V} {w : Ω}

/-- F may include a final similarity. The lower comparison in 'winding'
uses d after the fixed multiplicative constants have been absorbed into D. -/
structure Shape (D K B G E : ℝ) (rows : Fin (count k) → Trial μ (k+1) V) (w : Ω) where
  F : ℂ ≃ₜ ℂ
  green : ℂ → ℝ
  qs : WeakQS F K
  outer : ℝ
  near : ∀ i : Fin (count k), ∀ z : ℂ, z.im = level i →
    green (F z) < threshold D k → dist z (center i) ≤ outer
  koebe : ∀ i, 4 * K * B * width k * exp ((rows i).stretch.raw G w) ≤
    dist (F (center i)) (F (probe i))
  winding : ∀ i, ∀ z : ℂ, z.im = level i → width k ≤ dist z (center i) →
    dist z (center i) ≤ outer → ∃ d : ℝ, 0 < d ∧ d ≤ green (F z) ∧
      -log d ≤ D + max ((rows i).plus.raw E w) ((rows i).minus.raw E w)

namespace Shape

variable (S : Shape D K B G E rows w)

def domain := {z : ℂ | S.green z < threshold D k}

/-- Any crossing at a simultaneous good height lies in the central strip. -/
theorem narrow {i : Fin (count k)} (hg : (rows i).Good G E w)
    {z : ℂ} (hz : S.F z ∈ S.domain) (hi : z.im = level i) :
    dist z (center i) < width k := by
  by_contra! hc
  obtain ⟨d,hd,hg',hlog⟩ := S.winding i z hi hc (S.near i z hi hz)
  have hsum := max_le hg.2.1 hg.2.2
  have h : -(depth D k) ≤ log d := by
    unfold depth
    rw [Nat.cast_add, Nat.cast_one] at hsum
    linarith
  exact (not_le_of_gt (show S.green (S.F z) < threshold D k from hz))
    (((le_log_iff_exp_le hd).mp h).trans hg')

theorem separated (hk : 0 < K) (hb : 0 < B) {i : Fin (count k)}
    (hg : (rows i).Good G E w) {z v : ℂ}
    (hz : S.F z ∈ S.domain) (hi : z.im = level i) (hv : 2 * width k ≤ dist z v) :
    let r := B * width k * exp (gain * k)
    r + r ≤ dist (S.F z) (S.F v) := by
  have hg' := hg.1
  rw [Nat.cast_add, Nat.cast_one] at hg'
  have he : exp (gain*k) ≤ exp ((rows i).stretch.raw G w) :=
    exp_le_exp.mpr (by linarith [gain_pos])
  have h := compare_probe S.qs (S.narrow hg hz hi).le hv
  have hp := width_pos k
  have hl := mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ 4 * K * B * width k)
  dsimp
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*K)
  linarith [S.koebe i]

theorem cross {s : Set ℂ} (hc : IsPreconnected s) (ha : S.F base ∈ s)
    (hb : S.F tip ∈ s) (i : Fin (count k)) :
    ∃ z : ℂ, S.F z ∈ s ∧ z.im = level i := by
  let f : ℂ → ℝ := fun p => (S.F.symm p).im
  have hf : Continuous f := Complex.continuous_im.comp S.F.symm.continuous
  have hi : level i ∈ Icc (f (S.F base)) (f (S.F tip)) := by
    simp only [f, Homeomorph.symm_apply_apply, base, tip, mem_Icc]
    constructor <;> linarith [(level_bounds i).1,(level_bounds i).2]
  obtain ⟨p,hp,he⟩ := hc.intermediate_value ha hb hf.continuousOn hi
  exact ⟨S.F.symm p, by simpa using hp, he⟩

/-- Direct Hausdorff lower bound. Sorting first crossings and an appeal
to rectifiability of a minimizing path are both unnecessary. -/
theorem obstruction (hk : 0 < K) (hb : 0 < B)
    {A : Finset (Fin (count k))} (hA : count k ≤ 2*A.card)
    (hgood : ∀ i ∈ A, (rows i).Good G E w)
    {s : Set ℂ} (hc : IsPreconnected s) (hs : IsClosed s)
    (ha : S.F base ∈ s) (ht : S.F tip ∈ s) (hu : s ⊆ S.domain) :
    ENNReal.ofReal (amplitude B * exp (gain * k)) ≤ length s := by
  choose z hz hi using S.cross hc ha ht
  let r := B * width k * exp (gain * k)
  have hr : 0 < r := by unfold r; exact mul_pos (mul_pos hb (width_pos k)) (exp_pos _)
  have ht' : ∀ i ∈ A, r ≤ dist (S.F (z i)) (S.F tip) := by
    intro i h
    have h₁ := S.separated hk hb (hgood i h) (hu (hz i)) (hi i) (tip_sep (hi i))
    exact (le_add_of_nonneg_right hr.le).trans h₁
  have hsep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → r + r ≤ dist (S.F (z i)) (S.F (z j)) := by
    intro i h j _ hij
    exact S.separated hk hb (hgood i h) (hu (hz i)) (hi i) (grid_sep hij (hi i) (hi j))
  refine le_trans ?_ (pack_uniform hc hs A (fun i => S.F (z i)) ht (fun i _ => hz i) ht' hsep)
  apply ENNReal.ofReal_le_ofReal
  unfold amplitude r
  calc
    _ ≤ (A.card * width k) * B * exp (gain * k) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (grid_mass A hA) hb.le) (exp_pos _).le
    _ = _ := by ring

end Shape
end Escape

