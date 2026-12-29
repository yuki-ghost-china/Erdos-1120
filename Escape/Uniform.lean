import Escape.Check6
import Escape.Check7
import Escape.Check8
import Escape.Check9
import Escape.Check10
import Escape.Check11
import Escape.Check12
import Escape.Check13
import Escape.Check15
import Escape.Check16

/-!
# Unconditional uniform bounds

These theorems do not import the asymptotic reduction or its numerical
hypotheses. The polynomial witnesses, arc certificates, covering of all
degrees, and Hausdorff lower bounds are proved here and in the imports.
-/
noncomputable section
open scoped ENNReal
namespace Escape.Detour

lemma pay6 : Pays bars6 (11 / 1562500) := by norm_num [Pays,bars6]
lemma pay8 : Pays bars8 (9 / 1280000) := by norm_num [Pays,bars8]
lemma pay9 : Pays bars9 (111 / 5000000) := by norm_num [Pays,bars9]
lemma pay_common : Pays common (81 / 4000000) := by norm_num [Pays,common]

/-- Multiplication by the degree-seven block preserves the three tests.
For n=14 use two copies of that block. -/
theorem common_built (n : ℕ) (h : 10 ≤ n) : Built common n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 17 ≤ n
    · have prev := ih (n-7) (by omega) (by omega)
      have prod := prev.mul ready7
      rwa [Nat.sub_add_cancel (by omega : 7 ≤ n)] at prod
    have cases : n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ready10
    · exact ready11
    · exact ready12
    · exact ready13
    · exact ready7.mul ready7
    · exact ready15
    · exact ready16

theorem strong_gap (n : ℕ) (hn : n = 7 ∨ 9 ≤ n) :
    ENNReal.ofReal (1 + 81 / 4000000) ≤ Wcircle n := by
  rcases hn with rfl | hn
  · exact ready7.bound pay_common
  by_cases h : n = 9
  · subst n
    exact le_trans (ENNReal.ofReal_le_ofReal (by norm_num : (1 : ℝ) + 81 / 4000000 ≤
      1 + 111 / 5000000)) (ready9.bound pay9)
  exact (common_built n (by omega)).bound pay_common

/-- A uniform additive detour of at least 0.00000703125. -/
theorem uniform_gap (n : ℕ) (hn : 6 ≤ n) :
    ENNReal.ofReal (1 + 9 / 1280000) ≤ Wcircle n := by
  by_cases h₆ : n = 6
  · subst n
    exact le_trans (ENNReal.ofReal_le_ofReal (by norm_num : (1 : ℝ) + 9 / 1280000 ≤
      1 + 11 / 1562500)) (ready6.bound pay6)
  by_cases h₈ : n = 8
  · subst n
    exact ready8.bound pay8
  exact le_trans (ENNReal.ofReal_le_ofReal (by norm_num : (1 : ℝ) + 9 / 1280000 ≤
    1 + 81 / 4000000)) (strong_gap n (by omega))

theorem erdos1120_detour (n : ℕ) (hn : 6 ≤ n) :
    ENNReal.ofReal (1 + 9 / 1280000) ≤ W n :=
  (uniform_gap n hn).trans (circle_le n)

theorem erdos1120_strong (n : ℕ) (hn : n = 7 ∨ 9 ≤ n) :
    ENNReal.ofReal (1 + 81 / 4000000) ≤ W n :=
  (strong_gap n hn).trans (circle_le n)

end Escape.Detour

