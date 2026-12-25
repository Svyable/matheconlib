/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.ControlBudget

/-!
# Adaptive vote buying: dictate one outcome or tilt to the other, at an `ℓ²` price

Voters cast public ballots one after another. Each ballot is drawn from an honest law that may
depend on every earlier ballot, and the final ballot profile decides a binary outcome (`true` for
heads). A buyer watches the ballots as they are cast. Before each turn it may buy that voter with
some probability, paying the voter's `price`, and then the bought voter casts whatever ballot the
buyer names. Each voter casts one ballot, so a voter who has not voted yet carries no information
that the buyer could exploit by choosing whom to buy.

A `VoteTree` records the honest laws, the prices and the outcome. A `Purchase` at a turn is a
pair: the honest share `s` (the voter stays honest with probability `s`) and the ballot law of a
bought voter. The ballot law at the turn is then the mixture `s · honest + (1 - s) · bought`,
which is exactly the reachable set described in `ControlBudget` (`exists_mixture_eq_iff`).
`attackExpect T β F` is the expectation of `F outcome totalPricePaid` under a buying plan `β`
(a function of the ballot history).

**Main result** (`adaptive_buying_dichotomy`, `forcing_at_l2_price`). Let `W` be the largest sum
of squared prices along a ballot path (`sqPriceDepth`; with unit prices and `n` voters, `W = n`).
For every `ε ∈ (0, 1)` put `K = √(2 · ln(1/ε) · W)`. Then one of the following holds:

* a **dictating buyer** obtains tails, and spends less than `K`, except with probability `ε`;
* a **tilting buyer** obtains heads except with probability `ε`, and spends at most `K` in
  expectation.

The dictating buyer is genuinely adaptive: it decides whom to buy from the ballots so far, and
buys with probability one. The tilting buyer buys voter `i` with the fixed probability
`1 - exp (-rate · priceᵢ)` and uses the history only to choose the bought ballot.

The proof follows the pessimistic-value argument of Anthropic's crypto-notes, note 000200
(adaptive coin flipping, `tex/idea.tex` Section 2 and `lean/AdaptiveCoinFlipping/Value.lean`,
`Tails.lean`, `Tilt.lean`; dual MIT/CC0, https://github.com/anthropics/crypto-notes, commit
`a9d52cd52f439085d5bcb306a8c318cd258878e9`), which in turn builds on the value recursion of
Kalai, Komargodski and Raz and answers the question of Ben-Or and Linial. Here the penalty for
dictating a ballot is the price-dependent factor `exp (rate · price)` rather than a constant, and
the tilt keeps a fraction `exp (-rate · price)` of each honest probability. That gives the
price-weighted (`ℓ²`) budget; the note's unit-price theorem is the case of equal prices. The
note also handles players who speak many times and a hard (rather than expected) budget for the
tilting side; neither is covered here. No code is copied.

* `pessimistValue rate L T` is the least expected loss of an imaginary buyer that plays for tails
  with no limit on dictated ballots: loss `1` for heads and `L` for tails, multiplied by
  `exp (rate · price)` for every ballot it dictates.
* `dictation_loss_eq`: copying that buyer attains this loss exactly.
* `tilt_tails_le`: steering each ballot by the ratio of pessimistic values (a one-sided tilt)
  makes tails no likelier than `L / pessimistValue`.
* `tilt_cost_le`: that tilt costs at most `rate · W` in expectation, since
  `1 - exp (-x) ≤ x`.

## Tags

vote buying, bribery, adaptive adversary, coin flipping, collective choice, manipulation
-/

@[expose] public noncomputable section

namespace MathEconLib.Probability

universe u

/-- A sequential public vote. At a `turn`, the voter's ballot is drawn from `honest` if the voter
is not bought, buying the voter costs `price`, and the vote continues with `next ballot`. -/
inductive VoteTree (α : Type u) [Fintype α] : Type u
  /-- The vote is over; the outcome is heads when `heads = true`. -/
  | decided (heads : Bool) : VoteTree α
  /-- One voter casts a ballot. -/
  | turn (price : ℝ) (honest : FinDist α) (next : α → VoteTree α) : VoteTree α

/-- What the buyer does at one turn: the voter stays honest with probability `honestShare`, and
otherwise is bought and casts a ballot drawn from `ballot`. -/
structure VoteTree.Purchase (α : Type u) [Fintype α] : Type u where
  /-- The probability that the voter is left honest. -/
  honestShare : unitInterval
  /-- The ballot law of a bought voter. -/
  ballot : FinDist α

namespace VoteTree

variable {α : Type u} [Fintype α]

/-- Every price in the vote is nonnegative. -/
def PricesNonneg : VoteTree α → Prop
  | decided _ => True
  | turn price _ next => 0 ≤ price ∧ ∀ a, PricesNonneg (next a)

/-- The expectation of `F outcome totalPricePaid` when the buyer follows the plan `β`, a purchase
for every ballot history (listed from the first ballot). A bought voter's price is added to the
total. -/
def attackExpect : VoteTree α → (List α → Purchase α) → (Bool → ℝ → ℝ) → ℝ
  | decided b, _, F => F b 0
  | turn price p next, β, F =>
      ((β []).honestShare : ℝ) * ∑ a, p.pmf a * attackExpect (next a) (fun h => β (a :: h)) F +
        (1 - ((β []).honestShare : ℝ)) * ∑ a, (β []).ballot.pmf a *
          attackExpect (next a) (fun h => β (a :: h)) (fun b c => F b (price + c))

/-! ### `attackExpect` is an expectation -/

theorem attackExpect_nonneg : ∀ (T : VoteTree α) (β : List α → Purchase α) (F : Bool → ℝ → ℝ),
    (∀ b c, 0 ≤ F b c) → 0 ≤ attackExpect T β F
  | .decided b, _, F, hF => by simpa only [attackExpect] using hF b 0
  | .turn price p next, β, F, hF => by
      simp only [attackExpect]
      have hs0 : (0 : ℝ) ≤ (β []).honestShare := (β []).honestShare.2.1
      have hs1 : ((β []).honestShare : ℝ) ≤ 1 := (β []).honestShare.2.2
      have h1 : 0 ≤ ∑ a, p.pmf a * attackExpect (next a) (fun h => β (a :: h)) F :=
        Finset.sum_nonneg fun a _ =>
          mul_nonneg (p.nonneg a) (attackExpect_nonneg (next a) (fun h => β (a :: h)) F hF)
      have h2 : 0 ≤ ∑ a, (β []).ballot.pmf a *
          attackExpect (next a) (fun h => β (a :: h)) (fun b c => F b (price + c)) :=
        Finset.sum_nonneg fun a _ => mul_nonneg ((β []).ballot.nonneg a)
          (attackExpect_nonneg (next a) (fun h => β (a :: h)) (fun b c => F b (price + c))
            fun b c => hF b _)
      exact add_nonneg (mul_nonneg hs0 h1) (mul_nonneg (by linarith) h2)

theorem attackExpect_mono : ∀ (T : VoteTree α), T.PricesNonneg →
    ∀ (β : List α → Purchase α) (F G : Bool → ℝ → ℝ),
    (∀ b c, 0 ≤ c → F b c ≤ G b c) → attackExpect T β F ≤ attackExpect T β G
  | .decided b, _, _, F, G, hFG => by simpa only [attackExpect] using hFG b 0 le_rfl
  | .turn price p next, hT, β, F, G, hFG => by
      have ⟨hpr, hnext⟩ : 0 ≤ price ∧ ∀ a, (next a).PricesNonneg := hT
      simp only [attackExpect]
      have hs0 : (0 : ℝ) ≤ (β []).honestShare := (β []).honestShare.2.1
      have hs1 : ((β []).honestShare : ℝ) ≤ 1 := (β []).honestShare.2.2
      have hp : ∑ a, p.pmf a * attackExpect (next a) (fun h => β (a :: h)) F ≤
          ∑ a, p.pmf a * attackExpect (next a) (fun h => β (a :: h)) G :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
          (attackExpect_mono (next a) (hnext a) (fun h => β (a :: h)) F G hFG) (p.nonneg a)
      have hr : ∑ a, (β []).ballot.pmf a *
            attackExpect (next a) (fun h => β (a :: h)) (fun b c => F b (price + c)) ≤
          ∑ a, (β []).ballot.pmf a *
            attackExpect (next a) (fun h => β (a :: h)) (fun b c => G b (price + c)) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
          (attackExpect_mono (next a) (hnext a) (fun h => β (a :: h))
            (fun b c => F b (price + c)) (fun b c => G b (price + c))
            fun b c hc => hFG b _ (add_nonneg hpr hc)) ((β []).ballot.nonneg a)
      exact add_le_add (mul_le_mul_of_nonneg_left hp hs0)
        (mul_le_mul_of_nonneg_left hr (by linarith))

theorem attackExpect_mul : ∀ (T : VoteTree α) (β : List α → Purchase α) (k : ℝ)
    (F : Bool → ℝ → ℝ), attackExpect T β (fun b c => k * F b c) = k * attackExpect T β F
  | .decided b, _, _, _ => by simp only [attackExpect]
  | .turn price p next, β, k, F => by
      have e1 : ∀ a, attackExpect (next a) (fun h => β (a :: h)) (fun b c => k * F b c) =
          k * attackExpect (next a) (fun h => β (a :: h)) F :=
        fun a => attackExpect_mul (next a) (fun h => β (a :: h)) k F
      have e2 : ∀ a, attackExpect (next a) (fun h => β (a :: h)) (fun b c => k * F b (price + c)) =
          k * attackExpect (next a) (fun h => β (a :: h)) (fun b c => F b (price + c)) :=
        fun a => attackExpect_mul (next a) (fun h => β (a :: h)) k (fun b c => F b (price + c))
      have hpull : ∀ (w g : α → ℝ), ∑ a, w a * (k * g a) = k * ∑ a, w a * g a := fun w g => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
      simp only [attackExpect, e1, e2, hpull]
      ring

theorem attackExpect_const_add : ∀ (T : VoteTree α) (β : List α → Purchase α) (k : ℝ)
    (F : Bool → ℝ → ℝ), attackExpect T β (fun b c => k + F b c) = k + attackExpect T β F
  | .decided b, _, _, _ => by simp only [attackExpect]
  | .turn price p next, β, k, F => by
      have e1 : ∀ a, attackExpect (next a) (fun h => β (a :: h)) (fun b c => k + F b c) =
          k + attackExpect (next a) (fun h => β (a :: h)) F :=
        fun a => attackExpect_const_add (next a) (fun h => β (a :: h)) k F
      have e2 : ∀ a, attackExpect (next a) (fun h => β (a :: h)) (fun b c => k + F b (price + c)) =
          k + attackExpect (next a) (fun h => β (a :: h)) (fun b c => F b (price + c)) :=
        fun a => attackExpect_const_add (next a) (fun h => β (a :: h)) k
          (fun b c => F b (price + c))
      have hsplit : ∀ (q : FinDist α) (g : α → ℝ),
          ∑ a, q.pmf a * (k + g a) = k + ∑ a, q.pmf a * g a := fun q g => by
        have h1 : ∑ a, q.pmf a * (k + g a) = (∑ a, q.pmf a) * k + ∑ a, q.pmf a * g a := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ => by ring
        rw [h1, q.sum_one, one_mul]
      simp only [attackExpect, e1, e2, hsplit]
      ring

/-! ### Choosing a ballot to dictate -/

/-- The smallest value of `v`. -/
def worstNext [Nonempty α] (v : α → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty v

/-- A ballot attaining `worstNext v`. -/
def worstVote [Nonempty α] (v : α → ℝ) : α :=
  Classical.choose (Finset.exists_mem_eq_inf' Finset.univ_nonempty v)

theorem worstNext_eq [Nonempty α] (v : α → ℝ) : worstNext v = v (worstVote v) :=
  (Classical.choose_spec (Finset.exists_mem_eq_inf' Finset.univ_nonempty v)).2

theorem worstNext_le [Nonempty α] (v : α → ℝ) (a : α) : worstNext v ≤ v a :=
  Finset.inf'_le _ (Finset.mem_univ a)

theorem worstNext_le_expect [Nonempty α] (p : FinDist α) (v : α → ℝ) :
    worstNext v ≤ ∑ a, p.pmf a * v a := by
  calc worstNext v = ∑ a, p.pmf a * worstNext v := by rw [← Finset.sum_mul, p.sum_one, one_mul]
    _ ≤ ∑ a, p.pmf a * v a :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (worstNext_le v a) (p.nonneg a)

/-! ### The pessimistic value -/

/-- The least expected loss of a buyer playing for tails with no limit on dictated ballots: the
loss is `1` for heads and `L` for tails, multiplied by `exp (rate · price)` for every dictated
ballot. At a turn it either leaves the voter honest or dictates the best ballot. -/
def pessimistValue [Nonempty α] (rate L : ℝ) : VoteTree α → ℝ
  | decided b => if b then 1 else L
  | turn price p next =>
      min (∑ a, p.pmf a * pessimistValue rate L (next a))
        (Real.exp (rate * price) * worstNext fun a => pessimistValue rate L (next a))

theorem pessimistValue_pos [Nonempty α] {rate L : ℝ} (hL : 0 < L) :
    ∀ T : VoteTree α, 0 < pessimistValue rate L T
  | .decided b => by cases b <;> simp [pessimistValue, hL]
  | .turn price p next => by
      have hm : 0 < worstNext fun a => pessimistValue rate L (next a) := by
        rw [worstNext_eq]
        exact pessimistValue_pos hL _
      have hE := worstNext_le_expect p fun a => pessimistValue rate L (next a)
      simp only [pessimistValue]
      exact lt_min (hm.trans_le hE) (mul_pos (Real.exp_pos _) hm)

/-- The two facts about the pessimistic value that the tilt uses: it is at most the honest
average of the next values, and no ballot lowers it by more than the factor `exp (-rate · price)`.
-/
theorem pessimistValue_turn_le [Nonempty α] (rate L price : ℝ) (p : FinDist α)
    (next : α → VoteTree α) :
    pessimistValue rate L (turn price p next) ≤ ∑ a, p.pmf a * pessimistValue rate L (next a) ∧
      ∀ a, Real.exp (-(rate * price)) * pessimistValue rate L (turn price p next) ≤
        pessimistValue rate L (next a) := by
  have h1 : pessimistValue rate L (turn price p next) ≤
      Real.exp (rate * price) * worstNext fun a => pessimistValue rate L (next a) := by
    simp only [pessimistValue]
    exact min_le_right _ _
  refine ⟨by simp only [pessimistValue]; exact min_le_left _ _, fun a => ?_⟩
  calc Real.exp (-(rate * price)) * pessimistValue rate L (turn price p next)
      ≤ Real.exp (-(rate * price)) *
          (Real.exp (rate * price) * worstNext fun a => pessimistValue rate L (next a)) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = worstNext fun a => pessimistValue rate L (next a) := by
        rw [← mul_assoc, ← Real.exp_add]
        simp
    _ ≤ pessimistValue rate L (next a) := worstNext_le _ a

/-! ### The dictating buyer -/

section Dictation

variable [Nonempty α] [DecidableEq α]

/-- Copy the pessimistic buyer: at each turn, dictate the worst ballot when that is cheaper than
letting the voter vote honestly, and otherwise leave the voter alone. -/
def dictationPlan (rate L : ℝ) : VoteTree α → List α → Purchase α
  | decided _, _ => ⟨1, FinDist.uniform⟩
  | turn price p next, [] =>
      if Real.exp (rate * price) * worstNext (fun a => pessimistValue rate L (next a)) <
          ∑ a, p.pmf a * pessimistValue rate L (next a) then
        ⟨0, FinDist.pure (worstVote fun a => pessimistValue rate L (next a))⟩
      else ⟨1, p⟩
  | turn _ _ next, a :: h => dictationPlan rate L (next a) h

theorem dictationPlan_shift (rate L price : ℝ) (p : FinDist α) (next : α → VoteTree α) (a : α) :
    (fun h => dictationPlan rate L (turn price p next) (a :: h)) =
      dictationPlan rate L (next a) := by
  funext h
  simp only [dictationPlan]

theorem sum_pure_mul (w : α) (f : α → ℝ) : ∑ a, (FinDist.pure w).pmf a * f a = f w := by
  rw [Finset.sum_eq_single w
      (fun b _ hb => by rw [FinDist.pure_pmf_of_ne (Ne.symm hb), zero_mul])
      (fun h => absurd (Finset.mem_univ w) h),
    FinDist.pure_pmf_self, one_mul]

/-- **The dictating buyer attains the pessimistic value.** Its expected loss, `1` for heads and
`L` for tails, times `exp (rate · total price paid)`, equals `pessimistValue rate L T`. -/
theorem dictation_loss_eq (rate L : ℝ) : ∀ T : VoteTree α,
    attackExpect T (dictationPlan rate L T)
        (fun b c => (if b then 1 else L) * Real.exp (rate * c)) = pessimistValue rate L T
  | .decided b => by simp [attackExpect, pessimistValue]
  | .turn price p next => by
      have key : ∀ a, attackExpect (next a)
          (fun h => dictationPlan rate L (turn price p next) (a :: h))
          (fun b c => (if b then 1 else L) * Real.exp (rate * c)) =
            pessimistValue rate L (next a) := fun a => by
        rw [dictationPlan_shift]
        exact dictation_loss_eq rate L (next a)
      have key' : ∀ a, attackExpect (next a)
          (fun h => dictationPlan rate L (turn price p next) (a :: h))
          (fun b c => (if b then 1 else L) * Real.exp (rate * (price + c))) =
            Real.exp (rate * price) * pessimistValue rate L (next a) := fun a => by
        have hf : (fun (b : Bool) (c : ℝ) => (if b then 1 else L) * Real.exp (rate * (price + c))) =
            fun b c => Real.exp (rate * price) * ((if b then 1 else L) * Real.exp (rate * c)) := by
          funext b c
          rw [mul_add, Real.exp_add]
          ring
        rw [hf, attackExpect_mul (next a) _ (Real.exp (rate * price))
          (fun b c => (if b then 1 else L) * Real.exp (rate * c)), key a]
      simp only [attackExpect, key, key']
      simp only [pessimistValue, dictationPlan]
      split_ifs with hc
      · rw [min_eq_right hc.le]
        simp [sum_pure_mul, worstNext_eq]
      · rw [min_eq_left (not_lt.1 hc)]
        simp

/-- **Tails at a bounded price.** If `L · exp (rate · K) ≥ 1`, the dictating buyer gets heads, or
pays at least `K`, with probability at most `pessimistValue rate L T`. -/
theorem dictation_forces_tails {rate L K : ℝ} (hrate : 0 ≤ rate) (hL : 0 ≤ L)
    (hK : 1 ≤ L * Real.exp (rate * K)) (T : VoteTree α) (hT : T.PricesNonneg) :
    attackExpect T (dictationPlan rate L T) (fun b c => if b = true ∨ K ≤ c then 1 else 0) ≤
      pessimistValue rate L T := by
  rw [← dictation_loss_eq rate L T]
  refine attackExpect_mono T hT _ _ _ fun b c hc => ?_
  have he : 1 ≤ Real.exp (rate * c) := Real.one_le_exp (mul_nonneg hrate hc)
  rcases b with _ | _
  · by_cases hKc : K ≤ c
    · rw [if_pos (Or.inr hKc), if_neg Bool.false_ne_true]
      calc (1 : ℝ) ≤ L * Real.exp (rate * K) := hK
        _ ≤ L * Real.exp (rate * c) := mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hKc hrate)) hL
    · rw [if_neg (by simp [hKc]), if_neg Bool.false_ne_true]
      exact mul_nonneg hL (Real.exp_pos _).le
  · rw [if_pos (Or.inl rfl), if_pos rfl, one_mul]
    exact he

end Dictation

/-! ### The tilting buyer -/

section Tilt

variable [Nonempty α]

/-- A number in `[0, 1]`, clamped. -/
def shareOf (x : ℝ) : unitInterval := Set.projIcc 0 1 zero_le_one x

theorem coe_shareOf {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : (shareOf x : ℝ) = x := by
  unfold shareOf
  rw [Set.projIcc_of_mem (zero_le_one : (0 : ℝ) ≤ 1) (show x ∈ Set.Icc (0 : ℝ) 1 from ⟨h0, h1⟩)]

/-- The distribution with weights `w` if they are a distribution, and `d` otherwise. -/
def ofWeightsOr (w : α → ℝ) (d : FinDist α) : FinDist α :=
  if h : (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1 then ⟨w, h⟩ else d

theorem ofWeightsOr_pmf {w : α → ℝ} {d : FinDist α} (h0 : ∀ a, 0 ≤ w a) (h1 : ∑ a, w a = 1)
    (a : α) : (ofWeightsOr w d).pmf a = w a := by
  unfold ofWeightsOr
  rw [dif_pos (show (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1 from ⟨h0, h1⟩)]

/-- The ballot law of a bought voter in the tilt: it moves the shaved-off share `1 - t` of each
honest probability onto ballots in proportion to how much they raise the value `v` above `t · V`.
-/
def tiltBallot (p : FinDist α) (v : α → ℝ) (V t : ℝ) : FinDist α :=
  ofWeightsOr (fun a => p.pmf a * (v a / V - t) / ((∑ b, p.pmf b * v b) / V - t)) p

/-- The tilted ballot law `t · p + (1 - t) · tiltBallot` is a probability weight that never exceeds
`p a · v a / V`: Bayes' rule with the value `v` in place of the chance of heads, shrunk toward the
floor `t`. -/
theorem tilt_weight_le {p : FinDist α} {v : α → ℝ} {V t : ℝ} (hV : 0 < V) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (hvt : ∀ a, t * V ≤ v a) (hE : V ≤ ∑ a, p.pmf a * v a) (a : α) :
    0 ≤ t * p.pmf a + (1 - t) * (tiltBallot p v V t).pmf a ∧
      t * p.pmf a + (1 - t) * (tiltBallot p v V t).pmf a ≤ p.pmf a * v a / V := by
  have hpa := p.nonneg a
  have hgap : ∀ b, 0 ≤ v b / V - t := fun b => by
    rw [sub_nonneg, le_div_iff₀ hV]
    exact hvt b
  rcases eq_or_lt_of_le ht1 with h1 | h1
  · subst h1
    have hva : 1 ≤ v a / V := by
      rw [le_div_iff₀ hV]
      linarith [hvt a]
    simp only [sub_self, zero_mul, add_zero, one_mul]
    exact ⟨hpa, by rw [mul_div_assoc]; exact le_mul_of_one_le_right hpa hva⟩
  · have hE' : 1 ≤ (∑ c, p.pmf c * v c) / V := by
      rw [le_div_iff₀ hV]
      linarith
    have hD : 0 < (∑ c, p.pmf c * v c) / V - t := by linarith
    have hw0 : ∀ b, 0 ≤ p.pmf b * (v b / V - t) / ((∑ c, p.pmf c * v c) / V - t) := fun b =>
      div_nonneg (mul_nonneg (p.nonneg b) (hgap b)) hD.le
    have hw1 : ∑ b, p.pmf b * (v b / V - t) / ((∑ c, p.pmf c * v c) / V - t) = 1 := by
      rw [← Finset.sum_div, div_eq_one_iff_eq hD.ne']
      calc ∑ b, p.pmf b * (v b / V - t) = ∑ b, (p.pmf b * v b / V - t * p.pmf b) :=
            Finset.sum_congr rfl fun b _ => by ring
        _ = (∑ b, p.pmf b * v b) / V - t * ∑ b, p.pmf b := by
            rw [Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum]
        _ = (∑ b, p.pmf b * v b) / V - t := by rw [p.sum_one, mul_one]
    simp only [tiltBallot, ofWeightsOr_pmf hw0 hw1]
    have hk : (1 - t) / ((∑ c, p.pmf c * v c) / V - t) ≤ 1 := (div_le_one hD).2 (by linarith)
    have hpg : 0 ≤ p.pmf a * (v a / V - t) := mul_nonneg hpa (hgap a)
    refine ⟨add_nonneg (mul_nonneg ht0 hpa) (mul_nonneg (by linarith) (hw0 a)), ?_⟩
    calc t * p.pmf a + (1 - t) * (p.pmf a * (v a / V - t) / ((∑ c, p.pmf c * v c) / V - t))
        = t * p.pmf a + p.pmf a * (v a / V - t) * ((1 - t) / ((∑ c, p.pmf c * v c) / V - t)) := by
          ring
      _ ≤ t * p.pmf a + p.pmf a * (v a / V - t) * 1 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hk hpg)
      _ = p.pmf a * v a / V := by ring

/-- One step of the change of measure: if every continuation makes tails no likelier than
`L / v a`, the tilted turn makes it no likelier than `L / V`. -/
theorem tilt_step_le {p : FinDist α} {v Q : α → ℝ} {V t L : ℝ} (hV : 0 < V) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (hvt : ∀ a, t * V ≤ v a) (hE : V ≤ ∑ a, p.pmf a * v a) (hv : ∀ a, 0 < v a)
    (hQ0 : ∀ a, 0 ≤ Q a) (hQ : ∀ a, Q a ≤ L / v a) :
    t * ∑ a, p.pmf a * Q a + (1 - t) * ∑ a, (tiltBallot p v V t).pmf a * Q a ≤ L / V := by
  have h := tilt_weight_le hV ht0 ht1 hvt hE
  calc t * ∑ a, p.pmf a * Q a + (1 - t) * ∑ a, (tiltBallot p v V t).pmf a * Q a
      = ∑ a, (t * p.pmf a + (1 - t) * (tiltBallot p v V t).pmf a) * Q a := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
    _ ≤ ∑ a, (p.pmf a * v a / V) * (L / v a) := Finset.sum_le_sum fun a _ =>
        mul_le_mul (h a).2 (hQ a) (hQ0 a) (div_nonneg (mul_nonneg (p.nonneg a) (hv a).le) hV.le)
    _ = ∑ a, p.pmf a * (L / V) := Finset.sum_congr rfl fun a _ => by
        calc p.pmf a * v a / V * (L / v a) = p.pmf a * (L / V) * (v a / v a) := by ring
          _ = p.pmf a * (L / V) := by rw [div_self (hv a).ne', mul_one]
    _ = L / V := by rw [← Finset.sum_mul, p.sum_one, one_mul]

/-- Steer by the pessimistic value: at each turn keep the honest share `exp (-rate · price)` and
let bought voters cast the `tiltBallot` for the pessimistic values of the continuations. -/
def tiltPlan (rate L : ℝ) : VoteTree α → List α → Purchase α
  | decided _, _ => ⟨1, FinDist.uniform⟩
  | turn price p next, [] =>
      ⟨shareOf (Real.exp (-(rate * price))),
        tiltBallot p (fun a => pessimistValue rate L (next a))
          (pessimistValue rate L (turn price p next)) (Real.exp (-(rate * price)))⟩
  | turn _ _ next, a :: h => tiltPlan rate L (next a) h

theorem tiltPlan_shift (rate L price : ℝ) (p : FinDist α) (next : α → VoteTree α) (a : α) :
    (fun h => tiltPlan rate L (turn price p next) (a :: h)) = tiltPlan rate L (next a) := by
  funext h
  simp only [tiltPlan]

/-- **Heads by tilting.** Under the tilt, tails has probability at most
`L / pessimistValue rate L T`. -/
theorem tilt_tails_le {rate L : ℝ} (hrate : 0 ≤ rate) (hL : 0 < L) :
    ∀ T : VoteTree α, T.PricesNonneg →
      attackExpect T (tiltPlan rate L T) (fun b _ => if b then 0 else 1) ≤
        L / pessimistValue rate L T
  | .decided b, _ => by
      rcases b with _ | _ <;> simp [attackExpect, pessimistValue, hL.ne', hL.le]
  | .turn price p next, hT => by
      have ⟨hpr, hnext⟩ : 0 ≤ price ∧ ∀ a, (next a).PricesNonneg := hT
      have ht0 : 0 ≤ Real.exp (-(rate * price)) := (Real.exp_pos _).le
      have ht1 : Real.exp (-(rate * price)) ≤ 1 :=
        Real.exp_zero ▸ Real.exp_le_exp.2 (by linarith [mul_nonneg hrate hpr])
      have hfacts := pessimistValue_turn_le rate L price p next
      have key : ∀ a, attackExpect (next a)
          (fun h => tiltPlan rate L (turn price p next) (a :: h))
          (fun b _ => if b then 0 else 1) ≤ L / pessimistValue rate L (next a) := fun a => by
        rw [tiltPlan_shift]
        exact tilt_tails_le hrate hL (next a) (hnext a)
      have hsh : ((tiltPlan rate L (turn price p next) []).honestShare : ℝ) =
          Real.exp (-(rate * price)) := coe_shareOf ht0 ht1
      have hball : (tiltPlan rate L (turn price p next) []).ballot =
          tiltBallot p (fun a => pessimistValue rate L (next a))
            (pessimistValue rate L (turn price p next)) (Real.exp (-(rate * price))) := rfl
      simp only [attackExpect]
      rw [hsh, hball]
      exact tilt_step_le (v := fun a => pessimistValue rate L (next a))
        (Q := fun a => attackExpect (next a)
          (fun h => tiltPlan rate L (turn price p next) (a :: h)) (fun b _ => if b then 0 else 1))
        (pessimistValue_pos hL _) ht0 ht1 hfacts.2 hfacts.1
        (fun a => pessimistValue_pos hL _)
        (fun a => attackExpect_nonneg _ _ _ fun b _ => by cases b <;> simp) key

/-- The largest sum of squared prices along a ballot path. -/
def sqPriceDepth : VoteTree α → ℝ
  | decided _ => 0
  | turn price _ next =>
      price ^ 2 + Finset.univ.sup' Finset.univ_nonempty fun a => sqPriceDepth (next a)

/-- **The tilt is cheap.** Its expected total price is at most `rate · sqPriceDepth T`. -/
theorem tilt_cost_le {rate L : ℝ} (hrate : 0 ≤ rate) :
    ∀ T : VoteTree α, T.PricesNonneg →
      attackExpect T (tiltPlan rate L T) (fun _ c => c) ≤ rate * T.sqPriceDepth
  | .decided b, _ => by simp [attackExpect, sqPriceDepth]
  | .turn price p next, hT => by
      have ⟨hpr, hnext⟩ : 0 ≤ price ∧ ∀ a, (next a).PricesNonneg := hT
      have ht0 : 0 ≤ Real.exp (-(rate * price)) := (Real.exp_pos _).le
      have ht1 : Real.exp (-(rate * price)) ≤ 1 :=
        Real.exp_zero ▸ Real.exp_le_exp.2 (by linarith [mul_nonneg hrate hpr])
      have hC : ∀ a, attackExpect (next a)
          (fun h => tiltPlan rate L (turn price p next) (a :: h)) (fun _ c => c) ≤
            rate * Finset.univ.sup' Finset.univ_nonempty fun a => sqPriceDepth (next a) :=
        fun a => by
          rw [tiltPlan_shift]
          exact (tilt_cost_le hrate (next a) (hnext a)).trans
            (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun a => sqPriceDepth (next a))
              (Finset.mem_univ a)) hrate)
      have key' : ∀ a, attackExpect (next a)
          (fun h => tiltPlan rate L (turn price p next) (a :: h)) (fun _ c => price + c) =
            price + attackExpect (next a)
              (fun h => tiltPlan rate L (turn price p next) (a :: h)) (fun _ c => c) :=
        fun a => attackExpect_const_add (next a) _ price (fun _ c => c)
      have hsh : ((tiltPlan rate L (turn price p next) []).honestShare : ℝ) =
          Real.exp (-(rate * price)) := coe_shareOf ht0 ht1
      have hball : (tiltPlan rate L (turn price p next) []).ballot =
          tiltBallot p (fun a => pessimistValue rate L (next a))
            (pessimistValue rate L (turn price p next)) (Real.exp (-(rate * price))) := rfl
      have h1t : 1 - Real.exp (-(rate * price)) ≤ rate * price := by
        have := Real.add_one_le_exp (-(rate * price))
        linarith
      simp only [attackExpect, key', sqPriceDepth]
      rw [hsh, hball]
      refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (hC a) (p.nonneg a)) ht0)
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (add_le_add le_rfl (hC a))
            ((tiltBallot _ _ _ _).nonneg a)) (by linarith))) ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul, FinDist.sum_one, FinDist.sum_one]
      nlinarith [mul_le_mul_of_nonneg_right h1t hpr]

end Tilt

/-! ### The dichotomy -/

/-- **Adaptive vote buying: dictate one outcome or tilt to the other.** In every sequential public
vote with nonnegative prices, for every `ε ∈ (0, 1)` and budget `K > 0`, either a buying plan
gets tails while paying less than `K`, except with probability `ε`, or a buying plan gets heads
except with probability `ε` and pays at most `2 · ln(1/ε) · W / K` in expectation, where `W` is
the largest sum of squared prices along a ballot path. -/
theorem adaptive_buying_dichotomy [Nonempty α] [DecidableEq α] (T : VoteTree α)
    (hT : T.PricesNonneg) {ε K : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hK : 0 < K) :
    (∃ β : List α → Purchase α,
        attackExpect T β (fun b c => if b = true ∨ K ≤ c then 1 else 0) ≤ ε) ∨
      (∃ β : List α → Purchase α,
        attackExpect T β (fun b _ => if b then 0 else 1) ≤ ε ∧
          attackExpect T β (fun _ c => c) ≤ 2 * Real.log (1 / ε) * T.sqPriceDepth / K) := by
  have hε0' := hε0.ne'
  have hlog : 0 ≤ Real.log (1 / ε) :=
    Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have hexp : Real.exp (Real.log (1 / ε)) = 1 / ε := Real.exp_log (one_div_pos.2 hε0)
  generalize Real.log (1 / ε) = l at hlog hexp ⊢
  obtain ⟨rate, hrate_def⟩ : ∃ r : ℝ, r = 2 * l / K := ⟨_, rfl⟩
  have hrate : 0 ≤ rate := by
    rw [hrate_def]
    exact div_nonneg (by linarith) hK.le
  have hL : 0 < ε ^ 2 := pow_pos hε0 2
  have hKL : 1 ≤ ε ^ 2 * Real.exp (rate * K) := by
    have hrK : rate * K = l + l := by
      rw [hrate_def, div_mul_cancel₀ _ hK.ne']
      ring
    have hsq : ε ^ 2 * (1 / ε * (1 / ε)) = 1 := by
      rw [one_div, ← mul_inv, ← sq, mul_inv_cancel₀ (pow_ne_zero 2 hε0')]
    rw [hrK, Real.exp_add, hexp]
    exact hsq.ge
  by_cases hV : pessimistValue rate (ε ^ 2) T ≤ ε
  · exact Or.inl ⟨dictationPlan rate (ε ^ 2) T,
      (dictation_forces_tails hrate hL.le hKL T hT).trans hV⟩
  · replace hV := not_le.1 hV
    refine Or.inr ⟨tiltPlan rate (ε ^ 2) T, ?_, ?_⟩
    · calc _ ≤ ε ^ 2 / pessimistValue rate (ε ^ 2) T := tilt_tails_le hrate hL T hT
        _ ≤ ε ^ 2 / ε := div_le_div_of_nonneg_left hL.le hε0 hV.le
        _ = ε := by rw [sq, mul_div_assoc, div_self hε0', mul_one]
    · calc _ ≤ rate * T.sqPriceDepth := tilt_cost_le hrate T hT
        _ = 2 * Real.log (1 / ε) * T.sqPriceDepth / K := by
          rw [hrate_def]
          ring

/-- **Forcing at an `ℓ²` price.** With `K = √(2 · ln(1/ε) · W)`, where `W` is the largest sum of
squared prices along a ballot path, either a buyer gets tails while paying less than `K` except
with probability `ε`, or a buyer gets heads except with probability `ε` while paying at most `K`
in expectation. With unit prices and `n` voters this is `√(2 n ln(1/ε))`. -/
theorem forcing_at_l2_price [Nonempty α] [DecidableEq α] (T : VoteTree α) (hT : T.PricesNonneg)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hW : 0 < T.sqPriceDepth) :
    (∃ β : List α → Purchase α, attackExpect T β
        (fun b c => if b = true ∨ Real.sqrt (2 * Real.log (1 / ε) * T.sqPriceDepth) ≤ c
          then 1 else 0) ≤ ε) ∨
      (∃ β : List α → Purchase α,
        attackExpect T β (fun b _ => if b then 0 else 1) ≤ ε ∧
          attackExpect T β (fun _ c => c) ≤ Real.sqrt (2 * Real.log (1 / ε) * T.sqPriceDepth)) := by
  have hlog : 0 < Real.log (1 / ε) := Real.log_pos (by rw [lt_div_iff₀ hε0]; linarith)
  have harg : 0 < 2 * Real.log (1 / ε) * T.sqPriceDepth := mul_pos (mul_pos two_pos hlog) hW
  have hK : 0 < Real.sqrt (2 * Real.log (1 / ε) * T.sqPriceDepth) := Real.sqrt_pos.2 harg
  have hKK : 2 * Real.log (1 / ε) * T.sqPriceDepth /
      Real.sqrt (2 * Real.log (1 / ε) * T.sqPriceDepth) =
        Real.sqrt (2 * Real.log (1 / ε) * T.sqPriceDepth) := by
    rw [div_eq_iff hK.ne', Real.mul_self_sqrt harg.le]
  rcases adaptive_buying_dichotomy T hT hε0 hε1 hK with h | ⟨β, h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨β, h1, h2.trans_eq hKK⟩

end VoteTree

end MathEconLib.Probability
