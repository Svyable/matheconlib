/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.AdaptiveVoteBuying

/-!
# Paying in advance misses the adaptive buyer: the leader lottery

The budget in `adaptive_buying_dichotomy` is paid on use: a voter's price is charged only when the
buyer, having seen the earlier ballots, actually buys that voter. This file shows that the
distinction is not cosmetic. In a leader lottery a free first ballot names one of `n + 2` voters
as leader, the leader votes, and the outcome is heads exactly when the leader votes `0` (as an
honest leader does).

* `buyNamedLeader_forces_tails`: the adaptive buyer waits for the lottery and buys the named
  leader. It gets tails with probability one and pays exactly `1`.
* `advance_contracts_cost`: a buyer who must sign contracts before the lottery (voter `i` under
  contract with probability `q i`, paid whether or not it is named) and who gets tails with
  probability at least `1 - ε` pays at least `(n + 2) · (1 - ε)` in expectation.

So no lower bound on budgets paid in advance can bound what an adaptive buyer pays: the ratio is
`(n + 2) · (1 - ε)`. This is the elementary leader-election example behind Ben-Or and Linial's
question; in vote-buying terms it matches the observation of Dal Bó ("Bribing voters", 2007) that
offers conditioned on how the vote unfolds make bribery cheap.
-/

@[expose] public noncomputable section

namespace MathEconLib.Probability.VoteTree

/-- The leader lottery with `n + 2` voters. A free lottery ballot (drawn uniformly) names the
leader; the leader's honest ballot is `0`; the outcome is heads exactly when the leader votes `0`.
-/
def leaderLottery (n : ℕ) : VoteTree (Fin (n + 2)) :=
  turn 0 FinDist.uniform fun _ => turn 1 (FinDist.pure 0) fun b => decided (decide (b = 0))

/-- The adaptive buyer: leave the lottery alone, then buy the named leader and have it vote `1`. -/
def buyNamedLeader (n : ℕ) : List (Fin (n + 2)) → Purchase (Fin (n + 2))
  | [] => ⟨1, FinDist.uniform⟩
  | [_] => ⟨0, FinDist.pure 1⟩
  | _ :: _ :: _ => ⟨1, FinDist.uniform⟩

/-- **The adaptive buyer forces tails at unit cost.** With probability one the outcome is tails
and the buyer pays exactly `1`. -/
theorem buyNamedLeader_forces_tails (n : ℕ) :
    attackExpect (leaderLottery n) (buyNamedLeader n)
      (fun b c => if b = true ∨ c ≠ 1 then 1 else 0) = 0 := by
  simp [attackExpect, leaderLottery, buyNamedLeader]

/-- Contracts signed before the lottery: voter `i` is under contract with probability `q i`, and a
contracted leader votes `1`. -/
def advanceContracts (n : ℕ) (q : Fin (n + 2) → unitInterval) :
    List (Fin (n + 2)) → Purchase (Fin (n + 2))
  | [] => ⟨1, FinDist.uniform⟩
  | [i] => ⟨unitInterval.symm (q i), FinDist.pure 1⟩
  | _ :: _ :: _ => ⟨1, FinDist.uniform⟩

/-- Under advance contracts, tails has probability equal to the average contract probability. -/
theorem advanceContracts_tails (n : ℕ) (q : Fin (n + 2) → unitInterval) :
    attackExpect (leaderLottery n) (advanceContracts n q) (fun b _ => if b then 0 else 1) =
      ∑ i, ((n : ℝ) + 2)⁻¹ * (q i : ℝ) := by
  have h0 : ∑ a : Fin (n + 2), (if a = 0 then (0 : ℝ) else if 0 = a then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun a _ => by
      split_ifs with ha hb
      · rfl
      · exact absurd hb.symm ha
      · rfl
  have h1 : ∑ a : Fin (n + 2), (if a = 0 then (0 : ℝ) else if 1 = a then 1 else 0) = 1 := by
    rw [Finset.sum_eq_single 1 (fun b _ hb => by simp [Ne.symm hb])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp
  simp [attackExpect, leaderLottery, advanceContracts, h0, h1]

/-- **Advance contracts cost `(n + 2) · (1 - ε)`.** If contracts signed before the lottery get
tails with probability at least `1 - ε`, the expected number of contracts (each paid `1`,
whether or not its voter is named) is at least `(n + 2) · (1 - ε)`. -/
theorem advance_contracts_cost (n : ℕ) (q : Fin (n + 2) → unitInterval) {ε : ℝ}
    (h : 1 - ε ≤
      attackExpect (leaderLottery n) (advanceContracts n q) (fun b _ => if b then 0 else 1)) :
    ((n : ℝ) + 2) * (1 - ε) ≤ ∑ i, (q i : ℝ) := by
  rw [advanceContracts_tails, ← Finset.mul_sum] at h
  have hn : (0 : ℝ) < n + 2 := by positivity
  calc ((n : ℝ) + 2) * (1 - ε) ≤ ((n : ℝ) + 2) * (((n : ℝ) + 2)⁻¹ * ∑ i, (q i : ℝ)) :=
        mul_le_mul_of_nonneg_left h hn.le
    _ = ∑ i, (q i : ℝ) := by rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]

end MathEconLib.Probability.VoteTree
