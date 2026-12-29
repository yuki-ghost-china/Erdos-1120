import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Discrete degree selection and the logarithmic loss

A construction at level k may be used at **every** degree above a cost.
There is no monotonicity assumption on the function of the degree.
-/

noncomputable section

open Real Filter

namespace Escape

def gain : ℝ := 94063 / 100000
def energy : ℝ := 573126 / 100000
def exponent : ℝ := 94063 / 573126
def rate (n : ℕ) : ℝ := ((n : ℝ) / log n) ^ exponent
def cost (C : ℝ) (k : ℕ) : ℝ := C * ((k : ℝ) + 1) * exp (energy * k)

theorem gain_pos : 0 < gain := by norm_num [gain]
theorem energy_ge : 1 ≤ energy := by norm_num [energy]
theorem exponent_pos : 0 < exponent := by norm_num [exponent]
theorem ratio : energy * exponent = gain := by norm_num [energy, exponent, gain]
theorem decimal_bound : (16412 : ℝ) / 100000 < exponent := by norm_num [exponent]

lemma cost_ge_succ {C : ℝ} (hC : 1 ≤ C) (k : ℕ) :
    (k : ℝ) + 1 ≤ cost C k := by
  have he : 0 ≤ energy := le_trans zero_le_one energy_ge
  have hexp : 1 ≤ exp (energy * k) := one_le_exp_iff.mpr (by positivity)
  unfold cost
  calc
    _ = 1 * ((k : ℝ) + 1) * 1 := by ring
    _ ≤ _ := by gcongr

/-- Pick the last level whose cost fits in the prescribed degree. -/
theorem last_level {C : ℝ} (hC : 1 ≤ C) {k₀ n : ℕ}
    (h : cost C k₀ ≤ n) :
    ∃ k ≥ k₀, cost C k ≤ n ∧ (n : ℝ) < cost C (k+1) := by
  classical
  let P : ℕ → Prop := fun k => cost C k ≤ n
  have small : ∀ k, P k → k < n := by
    intro k hk
    have h' : (k : ℝ) + 1 ≤ n := (cost_ge_succ hC k).trans hk
    exact_mod_cast (show (k : ℝ) < n by linarith)
  have hm := (small k₀ h).le
  let k := Nat.findGreatest P n
  have hk : P k := Nat.findGreatest_spec hm (show P k₀ from h)
  refine ⟨k, Nat.le_findGreatest hm (show P k₀ from h), hk, ?_⟩
  exact lt_of_not_ge (Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self k)
    (small k hk))

/-- An explicit constant in the conversion of a layer to a degree. -/
def loss (C : ℝ) : ℝ := (3 * C * exp energy) ^ exponent

theorem loss_pos {C : ℝ} (hC : 1 ≤ C) : 0 < loss C := by
  have h : 0 < C := lt_of_lt_of_le zero_lt_one hC
  unfold loss
  positivity

theorem level_to_rate {C : ℝ} (hC : 1 ≤ C) {k n : ℕ}
    (hn : exp 1 ≤ (n : ℝ)) (h₁ : cost C k ≤ n) (h₂ : (n : ℝ) < cost C (k + 1)) :
    rate n ≤ loss C * exp (gain * k) := by
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hn' : 0 < (n : ℝ) := (exp_pos 1).trans_le hn
  have hl : 1 ≤ log n := (le_log_iff_exp_le hn').mpr hn
  have hl' : 0 < log n := zero_lt_one.trans_le hl
  have hke : exp (energy * k) ≤ (n : ℝ) := by
    refine le_trans ?_ h₁
    exact le_mul_of_one_le_left (exp_pos _).le
      (one_le_mul_of_one_le_of_one_le hC (by simp))
  have hk : (k : ℝ) ≤ log n := by
    refine le_trans ?_ ((le_log_iff_exp_le hn').mpr hke)
    exact le_mul_of_one_le_left (by positivity) energy_ge
  have hkn : ((k : ℝ) + 1 + 1) ≤ 3 * log n := by linarith
  have hdiv : (n : ℝ) / log n ≤ 3 * C * exp energy * exp (energy * k) := by
    rw [div_le_iff₀ hl']
    calc
      (n : ℝ) ≤ cost C (k+1) := h₂.le
      _ = C * ((k : ℝ) + 1 + 1) * (exp (energy * k) * exp energy) := by
        simp only [cost, Nat.cast_add, Nat.cast_one, mul_add, mul_one, exp_add]
      _ ≤ C * (3 * log n) * (exp (energy * k) * exp energy) := by gcongr
      _ = _ := by ring
  unfold rate loss
  refine (Real.rpow_le_rpow (by positivity) hdiv exponent_pos.le).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (exp_pos _).le, ← Real.exp_mul,
    mul_right_comm energy (k : ℝ) exponent, ratio]

/-- Every strictly smaller power is eventually bounded by any fixed positive
multiple of the logarithmically corrected rate. -/
theorem absorb_log {a c : ℝ} (ha : a < exponent) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ a ≤ c * rate n := by
  have h := (isLittleO_log_rpow_rpow_atTop exponent (sub_pos.mpr ha)).bound hc
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
    eventually_ge_atTop (2 : ℕ)] with n hn htwo
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n from htwo)
  have hn₀ := zero_lt_one.trans hn₁
  have hlog := log_pos hn₁
  have h1 : log (n : ℝ) ^ exponent ≤ c * (n : ℝ) ^ (exponent - a) := by
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hlog exponent),
      abs_of_pos (Real.rpow_pos_of_pos hn₀ (exponent - a))] using hn
  rw [Real.rpow_sub hn₀, ← mul_div_assoc, le_div_iff₀ (Real.rpow_pos_of_pos hn₀ _)] at h1
  rw [rate, Real.div_rpow hn₀.le hlog.le, ← mul_div_assoc,
    le_div_iff₀ (Real.rpow_pos_of_pos hlog _), mul_comm]
  exact h1

/-- Eliminate an additive loss and invert the cost, uniformly in the degree. -/
theorem all_degrees {C A B : ℝ} (hC : 1 ≤ C) (hA : 0 < A) (k₀ : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ k ≥ k₀,
      cost C k ≤ n ∧ c * rate n ≤ A * exp (gain * k) - B := by
  obtain ⟨K,hK⟩ := exists_nat_gt (2 * B / A / gain)
  let k₁ := max K k₀
  refine ⟨A / 2 / loss C, div_pos (by positivity) (loss_pos hC), ?_⟩
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (exp 1)),
    ht.eventually (eventually_ge_atTop (cost C k₁))] with n hn hh
  obtain ⟨k,hk,hk₁,hk₂⟩ := last_level hC hh
  have hkK : (K : ℝ) ≤ k := by exact_mod_cast (le_max_left K k₀).trans hk
  have hb : 2 * B ≤ exp (gain * k) * A := by
    have hlin := (div_lt_iff₀ gain_pos).mp (hK.trans_le hkK)
    have hle : 2 * B / A ≤ exp (gain * k) := by
      linarith [Real.add_one_le_exp (gain * k)]
    exact (div_le_iff₀ hA).mp hle
  refine ⟨k, (le_max_right K k₀).trans hk, hk₁, ?_⟩
  calc
    _ ≤ A / 2 / loss C * (loss C * exp (gain * k)) := by
      exact mul_le_mul_of_nonneg_left (level_to_rate hC hn hk₁ hk₂)
        (div_nonneg (by positivity) (loss_pos hC).le)
    _ = A / 2 * exp (gain * k) := by
      rw [← mul_assoc, div_mul_cancel₀ _ (loss_pos hC).ne']
    _ ≤ _ := by linarith

end Escape

