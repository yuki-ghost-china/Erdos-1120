import Escape.Uniform
import Escape.Path6
import Escape.Path7
import Escape.Path8
import Escape.Path9
import Escape.Path10
import Escape.Path11
import Escape.Path12
import Escape.Path13
import Escape.Path15
import Escape.Path16

/-!
# A nonempty, explicitly bounded witness in every degree from six on
-/
noncomputable section
open Polynomial Set
open scoped ENNReal
namespace Escape.Detour

def Routed (p : Bars) (n : ℕ) := ∃ f : ℂ[X], Valid n f ∧ Blocks p f ∧ Passes f

theorem Routed.mul {p : Bars} {n m : ℕ} (hn : Routed p n) (hm : Routed p m) :
    Routed p (n+m) := by
  obtain ⟨f,hf,hb,hr⟩ := hn
  obtain ⟨g,hg,hb',hr'⟩ := hm
  exact ⟨f*g,hf.mul hg,hb.mul hb',hr.mul hr'⟩

lemma route6 : Routed bars6 6 :=
  ⟨q6.poly, q6.valid (by norm_num [q6]) (by norm_num [q6]),
   ⟨cert6a,cert6b,cert6c⟩,path6⟩

lemma route7 : Routed common 7 :=
  ⟨q7.poly, q7.valid (by norm_num [q7]) (by norm_num [q7]),
   ⟨cert7a,cert7b,cert7c⟩,path7⟩

lemma route8 : Routed bars8 8 :=
  ⟨q8.poly, q8.valid (by norm_num [q8]) (by norm_num [q8]),
   ⟨cert8a,cert8b,cert8c⟩,path8⟩

lemma route9 : Routed bars9 9 :=
  ⟨q9.poly, q9.valid (by norm_num [q9]) (by norm_num [q9]),
   ⟨cert9a,cert9b,cert9c⟩,path9⟩

lemma route10 : Routed common 10 :=
  ⟨q10.poly, q10.valid (by norm_num [q10]) (by norm_num [q10]),
   ⟨cert10a,cert10b,cert10c⟩,path10⟩

lemma route11 : Routed common 11 :=
  ⟨q11.poly, q11.valid (by norm_num [q11]) (by norm_num [q11]),
   ⟨cert11a,cert11b,cert11c⟩,path11⟩

lemma route12 : Routed common 12 :=
  ⟨q12.poly, q12.valid (by norm_num [q12]) (by norm_num [q12]),
   ⟨cert12a,cert12b,cert12c⟩,path12⟩

lemma route13 : Routed common 13 :=
  ⟨q13.poly, q13.valid (by norm_num [q13]) (by norm_num [q13]),
   ⟨cert13a,cert13b,cert13c⟩,path13⟩

lemma route15 : Routed common 15 :=
  ⟨q15.poly, q15.valid (by norm_num [q15]) (by norm_num [q15]),
   ⟨cert15a,cert15b,cert15c⟩,path15⟩

lemma route16 : Routed common 16 :=
  ⟨q16.poly, q16.valid (by norm_num [q16]) (by norm_num [q16]),
   ⟨cert16a,cert16b,cert16c⟩,path16⟩

theorem routed_common (n : ℕ) (h : 10 ≤ n) : Routed common n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 17 ≤ n
    · have p := (ih (n-7) (by omega) (by omega)).mul route7
      rwa [Nat.sub_add_cancel (by omega : 7 ≤ n)] at p
    have hc : n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact route10
    · exact route11
    · exact route12
    · exact route13
    · exact route7.mul route7
    · exact route15
    · exact route16

def excess (n : ℕ) : ℝ :=
  if n = 6 then 11/1562500 else if n = 8 then 9/1280000
    else if n = 9 then 111/5000000 else 81/4000000

lemma routed_pay (n : ℕ) (h : 6 ≤ n) : ∃ p, Routed p n ∧ Pays p (excess n) := by
  by_cases h₆ : n = 6
  · subst n
    exact ⟨bars6,route6,by simpa [excess] using pay6⟩
  by_cases h₈ : n = 8
  · subst n
    exact ⟨bars8,route8,by simpa [excess] using pay8⟩
  by_cases h₉ : n = 9
  · subst n
    exact ⟨bars9,route9,by simpa [excess] using pay9⟩
  refine ⟨common,?_,by simpa [excess,h₆,h₈,h₉] using pay_common⟩
  by_cases h₇ : n = 7
  · subst n
    exact route7
  exact routed_common n (by omega)

/-- The quantifier is existential in f. The upper estimate applies to f
only. The unit endpoint and the entire legal path are supplied explicitly. -/
theorem explicit_witness (n : ℕ) (h : 6 ≤ n) :
    ∃ f : ℂ[X], f.Monic ∧ f.natDegree = n ∧ f.rootSet ℂ ⊆ Metric.sphere 0 1 ∧
      ‖outlet‖ = 1 ∧ range route ⊆ {z | ‖f.eval z‖ ≤ 1} ∧
      ENNReal.ofReal (1 + excess n) ≤ L f ∧ L f ≤ ENNReal.ofReal (1001/1000) := by
  obtain ⟨p,⟨f,hf,hblock,hpass⟩,hpay⟩ := routed_pay n h
  exact ⟨f,hf.1,hf.2.1,hf.circle,outlet_norm,hpass,lower hpay hblock,hpass.bound⟩

end Escape.Detour

