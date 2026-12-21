/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Mechanism.BilateralTrade.Frontier
public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Public randomization in bilateral trade

A public seed independent of the values selects a deterministic mechanism and
strategies. Each realization must satisfy dominant strategies, ex-post participation
and the chosen budget condition. Values are fixed before the draw. We measure the
largest expected shortfall from efficient trade over all value pairs.

On k + 2 consecutive ticks, uniform prices on the k interior ticks are minimax.
The lower bound uses two disjoint trade intervals. It holds for arbitrary finite
mixtures of admissible mechanisms, even when the designer may retain a surplus.
If values can instead respond to the draw, `adaptive_lower` recovers the deterministic
lower bound. The results do not cover mechanisms truthful only in expectation.
-/

@[expose] public noncomputable section

open MathEconLib.Probability

namespace MathEconLib.Mechanism.BilateralTrade

variable {n k m : ℕ}

/-- Foregone gains relative to the efficient allocation, including losses from
trading when the cost exceeds the buyer's value. -/
def regret (θ : Profile (Grid n)) (o : Bool) : ℝ :=
  max ((env n).totalValue θ true) ((env n).totalValue θ false) - (env n).totalValue θ o

/-- A type-independent finite lottery with dominant intended play in every draw.
The loss cap applies separately at each profile, after averaging over the public seed. -/
def LotteryFeasible (n m : ℕ) (budget : MathEconLib.Mechanism Bool (Grid m) Bool → Prop)
    (r : ℝ) : Prop :=
  ∃ (l : ℕ) (μ : FinDist (Fin l))
    (M : Fin l → MathEconLib.Mechanism Bool (Grid m) Bool)
    (σ : Fin l → ∀ i, Grid n i → Grid m i),
    (∀ j, (M j).IsDSICWith (pref n) (σ j) ∧
      DirectMechanism.IsExPostIR (env n) ((M j).comap (σ j)) ∧ budget (M j)) ∧
    ∀ θ, μ.expect (fun j ↦ regret θ (((M j).comap (σ j)).outcome θ)) ≤ r

/-- The two test profiles have surplus a and b on disjoint intervals.
Any deterministic component must miss one, regardless of its message space. -/
private theorem two_profiles (a b : ℕ) (h : a + b = k)
    (D : DirectMechanism Bool (Grid (k + 2)) Bool)
    (ic : DirectMechanism.IsDSIC (env (k + 2)) D)
    (ir : DirectMechanism.IsExPostIR (env (k + 2)) D) (nd : D.IsNoDeficit) :
    let x : Profile (Grid (k + 2)) := pair ⟨a, by omega⟩ ⟨0, by omega⟩
    let y : Profile (Grid (k + 2)) := pair ⟨k + 1, by omega⟩ ⟨a + 1, by omega⟩
    (a : ℝ) * b ≤ b * regret x (D.outcome x) + a * regret y (D.outcome y) := by
  intro x y
  have e : (k : ℝ) = a + (b : ℝ) := by rw [← h, Nat.cast_add]
  have gx : (env (k + 2)).totalValue x true = (a : ℝ) := by
    rw [totalValue_eq]
    change (a : ℝ) - ((0 : ℕ) : ℝ) = a
    simp
  have gy : (env (k + 2)).totalValue y true = (b : ℝ) := by
    simp only [totalValue_eq, y, pair, Bool.false_eq_true, ↓reduceIte, Nat.cast_add]
    linarith
  have miss : ¬(D.outcome x = true ∧ D.outcome y = true) := by
    rintro ⟨u, v⟩
    have bad : a + 1 ≤ a := cross D ic ir nd u v
    omega
  unfold regret
  cases hx : D.outcome x <;> cases hy : D.outcome y
  all_goals
    first
    | exact (miss ⟨hx, hy⟩).elim
    | simp only [gx, gy, show (env (k + 2)).totalValue x false = 0 by
          simp only [totalValue_eq, Bool.false_eq_true, ↓reduceIte],
        show (env (k + 2)).totalValue y false = 0 by
          simp only [totalValue_eq, Bool.false_eq_true, ↓reduceIte],
        max_eq_left (Nat.cast_nonneg _)]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (Nat.cast_nonneg (α := ℝ) b)]

/-- A two-profile lower bound for every split of the interior ticks.
It is linear in the seed probabilities and survives arbitrary finite mixing. -/
theorem LotteryFeasible.split_bound {r : ℝ}
    (h : LotteryFeasible (k + 2) m (·.IsNoDeficit) r) (a b : ℕ) (hab : a + b = k) :
    (a : ℝ) * b ≤ k * r := by
  obtain ⟨l, μ, M, σ, valid, bound⟩ := h
  let x : Profile (Grid (k + 2)) := pair ⟨a, by omega⟩ ⟨0, by omega⟩
  let y : Profile (Grid (k + 2)) := pair ⟨k + 1, by omega⟩ ⟨a + 1, by omega⟩
  let loss := fun θ j ↦ regret θ (((M j).comap (σ j)).outcome θ)
  have avg := μ.expect_mono (fun _ ↦ (a : ℝ) * b)
    ((b : ℝ) • loss x + (a : ℝ) • loss y) (by
      intro j
      obtain ⟨ic, ir, nd⟩ := valid j
      exact two_profiles a b hab _ (dsic_comap _ _ ic) ir (fun t ↦ nd (fun i ↦ σ j i (t i))))
  rw [FinDist.expect_const, FinDist.expect_add, FinDist.expect_smul,
    FinDist.expect_smul, smul_eq_mul, smul_eq_mul] at avg
  apply avg.trans
  have he : (k : ℝ) = b + (a : ℝ) := by rw [← hab, Nat.cast_add, add_comm]
  rw [he, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (bound x) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left (bound y) (Nat.cast_nonneg _))

/-- Missed interior prices fit into k minus the positive surplus slots.
The injection removes the interval in which both parties would accept. -/
private theorem missed_card (b s : Fin (k + 2)) (hs : s.val ≤ b.val) :
    (Finset.univ.filter (fun j : Fin k ↦ ¬ (s.val ≤ j.val + 1 ∧ j.val + 1 ≤ b.val))).card ≤
      k - (b.val - s.val) := by
  let f := fun j : Fin k ↦ if j.val + 1 < s.val then j.val else j.val - (b.val - s.val)
  rw [← Finset.card_range (k - (b.val - s.val))]
  apply Finset.card_le_card_of_injOn f
  · intro i hi
    have miss := (Finset.mem_filter.mp hi).2
    apply Finset.mem_range.mpr
    unfold f
    split <;> omega
  · intro i hi j hj eq
    have mi := (Finset.mem_filter.mp hi).2
    have mj := (Finset.mem_filter.mp hj).2
    apply Fin.ext
    unfold f at eq
    split_ifs at eq <;> omega

/-- Adjacent integers straddling the midpoint maximize the product. -/
private theorem product_bound (d : ℕ) :
    ((k - d : ℕ) : ℝ) * d ≤ ((k / 2 : ℕ) : ℝ) * (↑(k - k / 2 : ℕ) : ℝ) := by
  by_cases hd : k < d
  · rw [Nat.sub_eq_zero_of_le hd.le, Nat.cast_zero, zero_mul]
    positivity
  have ha : k / 2 ≤ k := by omega
  have he : ((k / 2 : ℕ) : ℝ) + (↑(k - k / 2 : ℕ) : ℝ) = k := by
    rw [Nat.cast_sub ha]
    ring
  rw [Nat.cast_sub (by omega : d ≤ k), ← he]
  rcases (show d ≤ k / 2 ∨ k - k / 2 ≤ d by omega) with h | h
  · have h₁ := Nat.cast_le (α := ℝ) |>.mpr h
    have h₂ := Nat.cast_le (α := ℝ) |>.mpr (show d ≤ k - k / 2 by omega)
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  · have h₁ := Nat.cast_le (α := ℝ) |>.mpr h
    have h₂ := Nat.cast_le (α := ℝ) |>.mpr (show k / 2 ≤ d by omega)
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

/-- Minimax expected loss on a grid with k interior ticks. -/
def lotteryValue (k : ℕ) : ℝ :=
  ((k / 2 : ℕ) : ℝ) * (↑(k - k / 2 : ℕ) : ℝ) / k

/-- Uniform pricing on the interior ticks achieves the sharp guarantee at every profile. -/
theorem uniform_bound [NeZero k] (hm : 2 ≤ m) (θ : Profile (Grid (k + 2))) :
    (FinDist.uniform (α := Fin k)).expect (fun j ↦
      regret θ (((posted m (j.val + 1)).comap
        (accept (k + 2) (by omega) (j.val + 1))).outcome θ)) ≤ lotteryValue k := by
  let b := θ true
  let s := θ false
  let d := b.val - s.val
  have eq : ∀ j : Fin k,
      regret θ (((posted m (j.val + 1)).comap
        (accept (k + 2) (by omega) (j.val + 1))).outcome θ) =
      if ¬ (s.val ≤ j.val + 1 ∧ j.val + 1 ≤ b.val) then (d : ℝ) else 0 := by
    intro j
    simp only [regret, totalValue_eq, Bool.false_eq_true, ↓reduceIte, posted_trade,
      show 1 < m by omega, true_and]
    change max ((b.val : ℝ) - s.val) 0 -
      (if s.val ≤ j.val + 1 ∧ j.val + 1 ≤ b.val then (b.val : ℝ) - s.val else 0) = _
    by_cases h : s.val ≤ b.val
    · rw [max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h))]
      unfold d
      rw [Nat.cast_sub h]
      by_cases c : s.val ≤ j.val + 1 ∧ j.val + 1 ≤ b.val
      · rw [ite_eq_left c, ite_eq_right (not_not.mpr c), sub_self]
      · rw [ite_eq_right c, ite_eq_left c, sub_zero]
    · have miss : ¬ (s.val ≤ j.val + 1 ∧ j.val + 1 ≤ b.val) := by omega
      rw [max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr (by omega))), ite_eq_right miss,
        ite_eq_left miss, show d = 0 by unfold d; omega, Nat.cast_zero, sub_zero]
  rw [FinDist.expect_uniform, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  simp_rw [eq]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  unfold lotteryValue
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg k)
  by_cases h : s.val ≤ b.val
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (missed_card b s h))
      (Nat.cast_nonneg d)).trans (product_bound d)
  · rw [show d = 0 by unfold d; omega, Nat.cast_zero, mul_zero]
    positivity

/-- The same binary trading rule works for every seed and uses no outside funds. -/
theorem lottery_attain (hk : 0 < k) (hm : 2 ≤ m) :
    LotteryFeasible (k + 2) m (·.IsBudgetBalanced) (lotteryValue k) := by
  let _ : NeZero k := ⟨hk.ne'⟩
  exact ⟨k, FinDist.uniform, fun j ↦ posted m (j.val + 1),
    fun j ↦ accept _ (by omega) (j.val + 1),
    fun _ ↦ ⟨posted_dsic _ _ _, posted_ir _ _ _, posted_balanced _ _⟩,
    uniform_bound hm⟩

/-- The exact minimax guarantee is attained under either budget requirement. -/
theorem lottery_frontier (hk : 0 < k) (hm : 2 ≤ m) :
    IsLeast {r | LotteryFeasible (k + 2) m (·.IsNoDeficit) r} (lotteryValue k) ∧
    IsLeast {r | LotteryFeasible (k + 2) m (·.IsBudgetBalanced) r} (lotteryValue k) := by
  have weaken : ∀ {r}, LotteryFeasible (k + 2) m (·.IsBudgetBalanced) r →
      LotteryFeasible (k + 2) m (·.IsNoDeficit) r := by
    rintro r ⟨l, μ, M, σ, h, loss⟩
    exact ⟨l, μ, M, σ, fun j ↦ ⟨(h j).1, (h j).2.1, (h j).2.2.isNoDeficit⟩, loss⟩
  have lower : ∀ {r}, LotteryFeasible (k + 2) m (·.IsNoDeficit) r → lotteryValue k ≤ r := by
    intro r h
    apply (div_le_iff₀ (Nat.cast_pos.mpr hk : (0 : ℝ) < k)).mpr
    rw [mul_comm r]
    exact h.split_bound _ _ (by omega)
  have u := lottery_attain hk hm
  exact ⟨⟨weaken u, fun _ h ↦ lower h⟩, ⟨u, fun _ h ↦ lower (weaken h)⟩⟩

/-- When a value pair can be chosen after the public draw, one selector can
force at least the deterministic minimax loss on every branch simultaneously. -/
theorem adaptive_witness {l : ℕ} (hn : 0 < n) (hm : 0 < m)
    (M : Fin l → MathEconLib.Mechanism Bool (Grid m) Bool)
    (σ : Fin l → ∀ i, Grid n i → Grid m i)
    (valid : ∀ j, (M j).IsDSICWith (pref n) (σ j) ∧
      DirectMechanism.IsExPostIR (env n) ((M j).comap (σ j)) ∧ (M j).IsNoDeficit) :
    ∃ θ : Fin l → Profile (Grid n), ∀ j,
      (optimum n m : ℝ) ≤ regret (θ j) (((M j).comap (σ j)).outcome (θ j)) := by
  classical
  suffices ∀ j, ∃ t : Profile (Grid n),
      (optimum n m : ℝ) ≤ regret t (((M j).comap (σ j)).outcome t) by
    exact Classical.axiomOfChoice this
  intro j
  let D := (M j).comap (σ j)
  by_cases z : optimum n m = 0
  · let t : Profile (Grid n) := fun _ ↦ ⟨0, hn⟩
    refine ⟨t, ?_⟩
    rw [z, Nat.cast_zero, regret]
    apply sub_nonneg.mpr
    cases ((M j).comap (σ j)).outcome t
    · exact le_max_right _ _
    · exact le_max_left _ _
  have bad : ¬ LossLE D (optimum n m - 1) := by
    intro h
    obtain ⟨ic, ir, nd⟩ := valid j
    have lower := (frontier n m (optimum n m - 1) hm).1.mp ⟨M j, σ j, ic, ir, nd, h⟩
    omega
  rw [loss_iff] at bad
  obtain ⟨t, ht⟩ := not_forall.mp bad
  refine ⟨t, ?_⟩
  change (optimum n m : ℝ) ≤ regret t (D.outcome t)
  unfold regret
  apply le_sub_iff_add_le.mpr
  cases e : D.outcome t
  · apply le_max_of_le_left
    simp only [e, Bool.false_eq_true, ↓reduceIte] at ht
    simp only [totalValue_eq, Bool.false_eq_true, ↓reduceIte, add_zero]
    apply le_sub_iff_add_le.mpr
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr (by omega)
  · apply le_max_of_le_right
    simp only [e, ↓reduceIte] at ht
    simp only [totalValue_eq, Bool.false_eq_true, ↓reduceIte, ← add_sub_assoc, sub_nonpos]
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr (by omega)

/-- If values may respond to the seed, the adversary forces at least the
deterministic optimum in expectation under every distribution on seeds. -/
theorem adaptive_lower {l : ℕ} (hn : 0 < n) (hm : 0 < m)
    (M : Fin l → MathEconLib.Mechanism Bool (Grid m) Bool)
    (σ : Fin l → ∀ i, Grid n i → Grid m i)
    (valid : ∀ j, (M j).IsDSICWith (pref n) (σ j) ∧
      DirectMechanism.IsExPostIR (env n) ((M j).comap (σ j)) ∧ (M j).IsNoDeficit) :
    ∃ θ : Fin l → Profile (Grid n), ∀ μ : FinDist (Fin l),
      (optimum n m : ℝ) ≤ μ.expect (fun j ↦
        regret (θ j) (((M j).comap (σ j)).outcome (θ j))) := by
  obtain ⟨θ, h⟩ := adaptive_witness hn hm M σ valid
  refine ⟨θ, fun μ ↦ ?_⟩
  exact (μ.expect_const (optimum n m : ℝ)).symm.le.trans
    (μ.expect_mono _ _ h)

end MathEconLib.Mechanism.BilateralTrade

end
