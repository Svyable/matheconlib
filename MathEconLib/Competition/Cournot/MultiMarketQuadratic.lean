/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Competition.Cournot.MultiMarket
import Mathlib.Tactic

/-!
# Quadratic costs and strictly downward affine demand

A follow-up to Bo Cowgill's multi-market exact potential (#386).
For nonnegative quadratic costs and nonnegative demand slopes,
coordinatewise feasible Nash best responses characterize the global potential
maximum. Strictly positive demand slopes make it unique if it exists.
No new action or game carrier and no existence or equilibrium-price claim.
The cost depends on total firm output,
so the proof retains cross-market interactions.

See Bimpikis, Ehsani and İlkılıç (2019), *Cournot Competition in Networked
Markets*, DOI 10.1287/mnsc.2018.3061. This is a finite quadratic specialization.
-/

@[expose] public noncomputable section

namespace MathEconLib.Competition.Cournot.MultiMarket.Quadratic

open Finset MathEconLib.GameTheory

variable {I M : Type*} [Fintype I] [Fintype M]

/-- The cost of total production, not the sum of costs of individual markets. -/
def cost (c d : I → ℝ) (i : I) (s : ℝ) : ℝ := c i * s + d i * s ^ 2

/-- Marginal private profit, including market impact and aggregate marginal cost. -/
def marginal (a b : M → ℝ) (c d : I → ℝ) (q : I → M → ℝ) (i : I) (m : M) : ℝ :=
  a m - b m * (marketTotal q m + q i m) - c i - 2 * d i * firmTotal q i

/-- The strictly positive market part of the quadratic remainder. -/
def marketPenalty (b : M → ℝ) (v : I → M → ℝ) : ℝ :=
  ∑ m, b m / 2 * ((marketTotal v m) ^ 2 + ∑ i, (v i m) ^ 2)

/-- The within-firm cost part of the quadratic remainder. -/
def costPenalty (d : I → ℝ) (v : I → M → ℝ) : ℝ :=
  ∑ i, d i * (firmTotal v i) ^ 2

omit [Fintype M] in
private theorem market_add (a b : M → ℝ) (q v : I → M → ℝ) (m : M) :
    a m * marketTotal (fun i n ↦ q i n + v i n) m -
        b m / 2 * (marketTotal (fun i n ↦ q i n + v i n) m) ^ 2 -
        b m / 2 * (∑ i, (q i m + v i m) ^ 2) -
      (a m * marketTotal q m - b m / 2 * (marketTotal q m) ^ 2 -
        b m / 2 * ∑ i, (q i m) ^ 2) =
      (∑ i, (a m - b m * (marketTotal q m + q i m)) * v i m) -
        b m / 2 * ((marketTotal v m) ^ 2 + ∑ i, (v i m) ^ 2) := by
  have htot : marketTotal (fun i n ↦ q i n + v i n) m =
      marketTotal q m + marketTotal v m := by
    simp only [marketTotal, sum_add_distrib]
  have hs : (∑ i, (q i m + v i m) ^ 2) =
      (∑ i, (q i m) ^ 2) + 2 * (∑ i, q i m * v i m) + ∑ i, (v i m) ^ 2 := by
    calc
      _ = ∑ i, ((q i m) ^ 2 + 2 * (q i m * v i m) + (v i m) ^ 2) :=
        sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
  have hg : (∑ i, (a m - b m * (marketTotal q m + q i m)) * v i m) =
      (a m - b m * marketTotal q m) * marketTotal v m -
        b m * (∑ i, q i m * v i m) := by
    calc
      _ = ∑ i, ((a m - b m * marketTotal q m) * v i m -
        b m * (q i m * v i m)) := sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by
        rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
        simp only [marketTotal]
  rw [htot, hs, hg]
  ring

omit [Fintype I] in
private theorem firm_add (c d : I → ℝ) (q v : I → M → ℝ) (i : I) :
    cost c d i (firmTotal (fun j m ↦ q j m + v j m) i) -
      cost c d i (firmTotal q i) =
      (c i + 2 * d i * firmTotal q i) * firmTotal v i + d i * (firmTotal v i) ^ 2 := by
  have h : firmTotal (fun j m ↦ q j m + v j m) i = firmTotal q i + firmTotal v i := by
    simp only [firmTotal, sum_add_distrib]
  rw [h]
  unfold cost
  ring

/-- Exact global potential change, including all cross-market cost terms. -/
theorem potential_add_sub (a b : M → ℝ) (c d : I → ℝ) (q v : I → M → ℝ) :
    potential a b (cost c d) (fun i m ↦ q i m + v i m) -
      potential a b (cost c d) q =
      (∑ m, ∑ i, marginal a b c d q i m * v i m) -
        marketPenalty b v - costPenalty d v := by
  have hm := congrArg (fun f : M → ℝ ↦ ∑ m, f m) (funext (market_add a b q v))
  have hf := congrArg (fun f : I → ℝ ↦ ∑ i, f i) (funext (firm_add c d q v))
  simp only [sum_sub_distrib, sum_add_distrib] at hm hf
  have hl : (∑ m, ∑ i, marginal a b c d q i m * v i m) =
      (∑ m, ∑ i, (a m - b m * (marketTotal q m + q i m)) * v i m) -
        ∑ i, (c i + 2 * d i * firmTotal q i) * firmTotal v i := by
    calc
      _ = ∑ m, ∑ i, ((a m - b m * (marketTotal q m + q i m)) * v i m -
          (c i + 2 * d i * firmTotal q i) * v i m) := by
        apply sum_congr rfl
        intro m _
        apply sum_congr rfl
        intro i _
        unfold marginal
        ring
      _ = _ := by
        have hsum : (∑ m, ∑ i, (c i + 2 * d i * firmTotal q i) * v i m) =
            ∑ i, (c i + 2 * d i * firmTotal q i) * firmTotal v i := by
          rw [sum_comm]
          apply sum_congr rfl
          intro i _
          change (∑ m, (c i + 2 * d i * firmTotal q i) * v i m) =
            (c i + 2 * d i * firmTotal q i) * (∑ m, v i m)
          rw [mul_sum]
        simp only [sum_sub_distrib, hsum]
  unfold potential marketPenalty costPenalty
  rw [hl]
  simp only [sum_sub_distrib]
  linear_combination hm - hf

/-- The exact global gap from any candidate to any competing profile. -/
theorem potential_gap (a b : M → ℝ) (c d : I → ℝ) (q r : I → M → ℝ) :
    potential a b (cost c d) q - potential a b (cost c d) r =
      -(∑ m, ∑ i, marginal a b c d q i m * (r i m - q i m)) +
        marketPenalty b (fun i m ↦ r i m - q i m) +
        costPenalty d (fun i m ↦ r i m - q i m) := by
  have h := potential_add_sub a b c d q (fun i m ↦ r i m - q i m)
  have he : (fun i m ↦ q i m + (r i m - q i m)) = r := by
    funext i m
    ring
  rw [he] at h
  linarith only [h]

private theorem linear_nonpos_of_small (g k u : ℝ) (hu : 0 < u)
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ u → g * ε - k * ε ^ 2 ≤ 0) : g ≤ 0 := by
  by_contra! hg
  let ε := min u (g / (2 * (|k| + 1)))
  have hden : 0 < 2 * (|k| + 1) := by positivity
  have he : 0 < ε := lt_min hu (div_pos hg hden)
  have heu : ε ≤ u := min_le_left _ _
  have heq : ε ≤ g / (2 * (|k| + 1)) := min_le_right _ _
  have hmul : k * ε ≤ g / 2 := by
    have h₁ : k ≤ |k| + 1 := by linarith [le_abs_self k]
    have h₂ := (le_div_iff₀ hden).mp heq
    calc
      k * ε ≤ (|k| + 1) * ε := mul_le_mul_of_nonneg_right h₁ he.le
      _ ≤ g / 2 := by linarith only [h₂]
  have hpos : 0 < ε * (g - k * ε) := mul_pos he (by linarith only [hg, hmul])
  nlinarith only [h ε he heu, hpos]

variable [DecidableEq I] [DecidableEq M]

private theorem profit_shift (a b : M → ℝ) (c d : I → ℝ)
    (q : I → M → ℝ) (i : I) (m : M) (z : ℝ) :
    profit a b (cost c d) i
        (Function.update q i (Function.update (q i) m (q i m + z))) -
      profit a b (cost c d) i q =
      marginal a b c d q i m * z - (b m + d i) * z ^ 2 := by
  let x := Function.update (q i) m (q i m + z)
  have htotal : firmTotal (Function.update q i x) i = firmTotal q i + z := by
    simp only [firmTotal, Function.update_self, x, sum_update_univ]
    linear_combination Finset.add_sum_erase univ (q i) (mem_univ m)
  have hmarket : (∑ n, (Function.update q i x) i n *
      (a n - b n * marketTotal (Function.update q i x) n)) -
      (∑ n, q i n * (a n - b n * marketTotal q n)) =
      (a m - b m * (marketTotal q m + q i m)) * z - b m * z ^ 2 := by
    rw [← sum_sub_distrib, sum_eq_single m]
    · rw [marketTotal_update, Function.update_self]
      simp only [x, Function.update_self]
      ring
    · intro n _ hn
      rw [marketTotal_update, Function.update_self]
      simp only [x, Function.update_of_ne hn]
      ring
    · simp
  unfold profit
  rw [htotal]
  unfold cost marginal
  linear_combination hmarket

/-- Feasible adjustment of one accessible coordinate. -/
def shiftAction {access : I → M → Prop} {i : I} (x : Action access i) (m : M)
    (hm : access i m) (z : ℝ) (hz : 0 ≤ x.val m + z) : Action access i :=
  ⟨Function.update x.val m (x.val m + z), by
    constructor
    · intro n
      by_cases hn : n = m
      · subst n
        simpa only [Function.update_self] using hz
      · simpa only [Function.update_of_ne hn] using x.property.1 n
    · intro n hn
      have hne : n ≠ m := fun h ↦ hn (h.symm ▸ hm)
      simpa only [Function.update_of_ne hne] using x.property.2 n hn⟩

omit [DecidableEq M] in
private theorem nash_shift_nonpos {access : I → M → Prop}
    {a b : M → ℝ} {c d : I → ℝ} {q : ∀ i, Action access i}
    (hn : (game access a b (cost c d)).IsNash q) (i : I) (m : M)
    (hm : access i m) (z : ℝ) (hz : 0 ≤ (q i).val m + z) :
    marginal a b c d (fun j ↦ (q j).val) i m * z - (b m + d i) * z ^ 2 ≤ 0 := by
  let _ : DecidableEq M := Classical.decEq M
  let x := shiftAction (q i) m hm z hz
  rw [StrategicGame.isNash_iff] at hn
  have h := hn i x
  have hu := funext (Function.apply_update (fun j (y : Action access j) ↦ y.val) q i x)
  simp only [game, hu] at h
  have hg := profit_shift a b c d (fun j ↦ (q j).val) i m z
  change profit a b (cost c d) i
      (Function.update (fun j ↦ (q j).val) i
        (Function.update (q i).val m ((q i).val m + z))) ≤
    profit a b (cost c d) i (fun j ↦ (q j).val) at h
  linarith only [h, hg]

omit [DecidableEq M] in
/-- A Nash coordinate has nonpositive marginal profit on every accessible market. -/
theorem marginal_nonpos_of_nash {access : I → M → Prop}
    {a b : M → ℝ} {c d : I → ℝ} {q : ∀ i, Action access i}
    (hn : (game access a b (cost c d)).IsNash q) (i : I) (m : M) (hm : access i m) :
    marginal a b c d (fun j ↦ (q j).val) i m ≤ 0 := by
  apply linear_nonpos_of_small _ (b m + d i) 1 zero_lt_one
  intro ε he _
  exact nash_shift_nonpos hn i m hm ε (add_nonneg ((q i).property.1 m) he.le)

omit [DecidableEq M] in
/-- On a positive accessible coordinate a Nash firm's marginal profit vanishes. -/
theorem marginal_eq_zero_of_nash {access : I → M → Prop}
    {a b : M → ℝ} {c d : I → ℝ} {q : ∀ i, Action access i}
    (hn : (game access a b (cost c d)).IsNash q) (i : I) (m : M)
    (hm : access i m) (hq : 0 < (q i).val m) :
    marginal a b c d (fun j ↦ (q j).val) i m = 0 := by
  apply le_antisymm (marginal_nonpos_of_nash hn i m hm)
  apply neg_nonpos.mp
  apply linear_nonpos_of_small _ (b m + d i) ((q i).val m) hq
  intro ε _ he
  have hg := nash_shift_nonpos hn i m hm (-ε) (by linarith only [he])
  simpa only [mul_neg, neg_sq, neg_mul] using hg

omit [DecidableEq I] [DecidableEq M] in
private theorem marketPenalty_nonneg (b : M → ℝ) (hb : ∀ m, 0 ≤ b m)
    (v : I → M → ℝ) : 0 ≤ marketPenalty b v :=
  sum_nonneg fun m _ ↦ mul_nonneg (div_nonneg (hb m) (by norm_num))
    (add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _))

omit [DecidableEq I] [DecidableEq M] in
private theorem costPenalty_nonneg (d : I → ℝ) (hd : ∀ i, 0 ≤ d i)
    (v : I → M → ℝ) : 0 ≤ costPenalty d v :=
  sum_nonneg fun i _ ↦ mul_nonneg (hd i) (sq_nonneg _)

omit [DecidableEq M] in
private theorem marginal_product_nonpos {access : I → M → Prop}
    {a b : M → ℝ} {c d : I → ℝ} {q : ∀ i, Action access i}
    (hn : (game access a b (cost c d)).IsNash q) (r : ∀ i, Action access i)
    (i : I) (m : M) :
    marginal a b c d (fun j ↦ (q j).val) i m * ((r i).val m - (q i).val m) ≤ 0 := by
  by_cases hm : access i m
  · rcases ((q i).property.1 m).eq_or_lt with hz | hz
    · rw [← hz, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (marginal_nonpos_of_nash hn i m hm)
        ((r i).property.1 m)
    · rw [marginal_eq_zero_of_nash hn i m hm hz, zero_mul]
  · rw [(q i).property.2 m hm, (r i).property.2 m hm, sub_self, mul_zero]

omit [DecidableEq M] in
/-- Under the economic slope and curvature signs, Nash is equivalent to global maximality. -/
theorem isNash_iff_maximizes_potential (access : I → M → Prop)
    (a b : M → ℝ) (c d : I → ℝ) (hb : ∀ m, 0 ≤ b m) (hd : ∀ i, 0 ≤ d i)
    (q : ∀ i, Action access i) :
    (game access a b (cost c d)).IsNash q ↔
      ∀ r : ∀ i, Action access i,
        potential a b (cost c d) (fun i ↦ (r i).val) ≤
          potential a b (cost c d) (fun i ↦ (q i).val) := by
  constructor
  · intro hn r
    apply sub_nonneg.mp
    rw [potential_gap]
    exact add_nonneg (add_nonneg
      (neg_nonneg.mpr (sum_nonpos fun m _ ↦ sum_nonpos fun i _ ↦
        marginal_product_nonpos hn r i m))
      (marketPenalty_nonneg b hb _)) (costPenalty_nonneg d hd _)
  · exact isNash_of_maximizes_potential access a b (cost c d) q

omit [DecidableEq M] in
/-- At a strictly positive demand slope, any distinct feasible profile loses potential. -/
theorem potential_lt_of_nash_ne {access : I → M → Prop}
    {a b : M → ℝ} {c d : I → ℝ} (hb : ∀ m, 0 < b m) (hd : ∀ i, 0 ≤ d i)
    {q : ∀ i, Action access i} (hn : (game access a b (cost c d)).IsNash q)
    (r : ∀ i, Action access i) (hne : r ≠ q) :
    potential a b (cost c d) (fun i ↦ (r i).val) <
      potential a b (cost c d) (fun i ↦ (q i).val) := by
  let v : I → M → ℝ := fun i m ↦ (r i).val m - (q i).val m
  have hex : ∃ i m, v i m ≠ 0 := by
    by_contra! h
    apply hne
    funext i
    apply Subtype.ext
    funext m
    exact sub_eq_zero.mp (h i m)
  obtain ⟨i, m, hnz⟩ := hex
  have hs : 0 < ∑ j, (v j m) ^ 2 :=
    (sq_pos_of_ne_zero hnz).trans_le
      (single_le_sum (fun j _ ↦ sq_nonneg (v j m)) (mem_univ i))
  have hm : 0 < marketPenalty b v := by
    have hterm : 0 < b m / 2 * ((marketTotal v m) ^ 2 + ∑ j, (v j m) ^ 2) :=
      mul_pos (div_pos (hb m) (by norm_num)) (add_pos_of_nonneg_of_pos (sq_nonneg _) hs)
    exact hterm.trans_le (single_le_sum (fun n _ ↦
      mul_nonneg (div_nonneg (hb n).le (by norm_num))
        (add_nonneg (sq_nonneg _) (sum_nonneg fun j _ ↦ sq_nonneg (v j n))))
      (mem_univ m))
  have hc := costPenalty_nonneg d hd v
  have hg : (∑ n, ∑ j, marginal a b c d (fun k ↦ (q k).val) j n * v j n) ≤ 0 :=
    sum_nonpos fun n _ ↦ sum_nonpos fun j _ ↦ marginal_product_nonpos hn r j n
  apply sub_pos.mp
  rw [potential_gap]
  change 0 < -(∑ n, ∑ j, marginal a b c d (fun k ↦ (q k).val) j n * v j n) +
    marketPenalty b v + costPenalty d v
  linarith only [hm, hc, hg]

omit [DecidableEq M] in
/-- There cannot be two distinct Nash equilibria; no existence is asserted. -/
theorem nash_unique {access : I → M → Prop}
    {a b : M → ℝ} {c d : I → ℝ} (hb : ∀ m, 0 < b m) (hd : ∀ i, 0 ≤ d i)
    {q r : ∀ i, Action access i}
    (hq : (game access a b (cost c d)).IsNash q)
    (hr : (game access a b (cost c d)).IsNash r) : q = r := by
  by_contra! hne
  have hm := (isNash_iff_maximizes_potential access a b c d
    (fun m ↦ (hb m).le) hd r).mp hr q
  exact (not_lt_of_ge hm) (potential_lt_of_nash_ne hb hd hq r hne.symm)

end MathEconLib.Competition.Cournot.MultiMarket.Quadratic
