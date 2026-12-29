/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.AssetPricing.ConvexPayoff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# An unbounded nonconvex payoff-compression gap

There are m adjacent pairs with prices 4j, 4j+2 and equiprobable states.
The report retains their pair index. Each cell's exact call loss peaks at
1/(2m), and the cells are intervals. The distance to the set of conditional
means is one-Lipschitz, equals one at all original prices and zero at all
reported means. Thus there is no finite universal multiplier comparing the
loss for arbitrary one-Lipschitz payoffs to the worst call loss.
-/
@[expose] public noncomputable section

open Finset MathEconLib.Probability
namespace MathEconLib.Examples.CompressedCall.ConvexPayoff.NonconvexFamily

variable {m : ℕ}

def price (i : Fin m × Bool) : ℝ :=
  4 * (i.1.val : ℝ) + if i.2 then 2 else 0

def center (j : Fin m) : ℝ := 4 * (j.val : ℝ) + 1

def report (i : Fin m × Bool) : Fin m := i.1

/-- The underlying uniform pricing distribution, including both state atoms
of every report label. -/
def law (hm : 0 < m) : FinDist (Fin m × Bool) :=
  letI : Nonempty (Fin m × Bool) := ⟨(⟨0,hm⟩,false)⟩
  FinDist.uniform

theorem law_pmf (hm : 0 < m) (i : Fin m × Bool) :
    (law hm).pmf i = 1 / (2 * (m : ℝ)) := by
  let : Nonempty (Fin m × Bool) := ⟨(⟨0,hm⟩,false)⟩
  unfold law
  rw [FinDist.uniform_pmf]
  simp [Fintype.card_prod, one_div, mul_comm]

private theorem price_low (i : Fin m × Bool) : 4 * (i.1.val : ℝ) ≤ price i := by
  rcases i with ⟨j,b⟩
  cases b <;> norm_num [price]

private theorem price_high (i : Fin m × Bool) : price i ≤ 4 * (i.1.val : ℝ) + 2 := by
  rcases i with ⟨j,b⟩
  cases b <;> norm_num [price]

/-- The pairing is an interval report in the actual observed prices. -/
theorem interval : IntervalReport (price (m := m)) report := by
  intro i j k hij hjk hr
  change i.1 = k.1 at hr
  change i.1 = j.1
  apply Fin.ext
  by_contra h
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have q : (i.1.val : ℝ) + 1 ≤ (j.1.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have e := price_high k
    rw [← hr] at e
    linarith only [q,price_low j,hjk,e]
  · have q : (j.1.val : ℝ) + 1 ≤ (i.1.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    linarith only [q,price_low i,hij,price_high j]

private theorem sum_cell (j : Fin m) (f : Fin m × Bool → ℝ) :
    (∑ i ∈ univ with report i = j, f i) = f (j,false) + f (j,true) := by
  rw [sum_filter]
  simp only [report,Fintype.sum_prod_type]
  rw [sum_eq_single_of_mem j (mem_univ j)]
  · simp [Fintype.univ_bool, add_comm]
  · intro k _ hk
    simp [hk]

private theorem denominator (hm : 0 < m) (j : Fin m) :
    0 < (∑ i ∈ univ with report i = j, (law hm).pmf i) := by
  rw [sum_cell,law_pmf,law_pmf]
  have hp : 0 < (m : ℝ) := by exact_mod_cast hm
  positivity

/-- Every report cell is centered at its midpoint. -/
theorem quote_mean (hm : 0 < m) (j : Fin m) :
    (IntervalDP.quote price (law hm).pmf (univ.filter fun i => report i = j)).2 = center j := by
  unfold IntervalDP.quote
  dsimp only
  apply (div_eq_iff (denominator hm j).ne').mpr
  rw [sum_cell,sum_cell]
  simp only [law_pmf,price,center,Bool.false_eq_true,ite_false,ite_true,add_zero]
  ring

/-- Each cell's exact peak call loss is its atom mass. -/
theorem quote_peak (hm : 0 < m) (j : Fin m) :
    (IntervalDP.quote price (law hm).pmf (univ.filter fun i => report i = j)).1 =
      1 / (2 * (m : ℝ)) := by
  have h := quote_mean hm j
  change (∑ i ∈ univ with report i = j, (law hm).pmf i * price i) /
    (∑ i ∈ univ with report i = j, (law hm).pmf i) = center j at h
  unfold IntervalDP.quote
  dsimp only
  rw [h,sum_cell]
  simp only [law_pmf,price,center,Bool.false_eq_true,ite_false,ite_true,add_zero]
  have h1 : 4*(j.val : ℝ) - (4*(j.val : ℝ)+1) = -1 := by ring
  have h2 : 4*(j.val : ℝ)+2 - (4*(j.val : ℝ)+1) = 1 := by ring
  rw [h1,h2]
  norm_num

/-- Native interval loss criterion: controlling the single-cell peak
controls every real strike, independently of the number of labels. -/
theorem call_bound (hm : 0 < m) (K : ℝ) :
    call price (law hm) K - compressed price report (law hm) K ≤ 1 / (2 * (m : ℝ)) := by
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  exact (IntervalDP.error_iff price (law hm) report interval _).mpr
    (fun j => (quote_peak hm j).le) K

/-- Every pair's midpoint attains the same global call loss. -/
theorem call_peak (hm : 0 < m) (j : Fin m) :
    call price (law hm) (center j) - compressed price report (law hm) (center j) =
      1 / (2 * (m : ℝ)) := by
  have eq := (IntervalDP.peak price (law hm) (univ.filter fun i => report i = j)).1
  rw [quote_mean hm j,quote_peak hm j] at eq
  have h := IntervalDP.single price (law hm) report j (center j)
  rw [eq] at h
  exact (call_bound hm _).antisymm h

/-- All absolute distances to the conditional mean prices, with duplicates removed. -/
def distances (z : ℝ) : Finset ℝ := by
  classical
  exact univ.image fun j : Fin m => |z - center j|

/-- A positive number of report cells ensures the set of distances is nonempty. -/
theorem distances_nonempty (hm : 0 < m) (z : ℝ) : (distances (m := m) z).Nonempty := by
  classical
  exact ⟨|z-center ⟨0,hm⟩|,mem_image_of_mem _ (mem_univ (⟨0,hm⟩ : Fin m))⟩

/-- The distance to the finite set of conditional mean prices. -/
def payoff (hm : 0 < m) (z : ℝ) : ℝ :=
  (distances (m := m) z).min' (distances_nonempty hm z)

private theorem payoff_le (hm : 0 < m) (z : ℝ) (j : Fin m) :
    payoff hm z ≤ |z - center j| := by
  classical
  unfold payoff
  apply Finset.min'_le
  unfold distances
  exact mem_image_of_mem (fun k : Fin m => |z-center k|) (mem_univ j)

private theorem payoff_attains (hm : 0 < m) (z : ℝ) :
    ∃ j : Fin m, payoff hm z = |z-center j| := by
  classical
  have h := (distances (m := m) z).min'_mem (distances_nonempty hm z)
  obtain ⟨j,_,hj⟩ := mem_image.mp h
  refine ⟨j,?_⟩
  unfold payoff
  exact hj.symm

theorem payoff_nonneg (hm : 0 < m) (z : ℝ) : 0 ≤ payoff hm z := by
  obtain ⟨j,h⟩ := payoff_attains hm z
  rw [h]
  exact abs_nonneg _

/-- The finite closest-center distance is globally one-Lipschitz. -/
theorem lipschitz (hm : 0 < m) : OneLipschitz (payoff hm) := by
  have ub (u v : ℝ) : payoff hm u ≤ payoff hm v + |u-v| := by
    obtain ⟨j,hj⟩ := payoff_attains hm v
    rw [hj]
    exact (payoff_le hm u j).trans (by
      linarith only [(abs_le.mp (abs_lipschitz (center j) u v)).2])
  intro u v
  have h1 := ub u v
  have h2 := ub v u
  rw [abs_sub_comm v u] at h2
  exact abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩

theorem payoff_center (hm : 0 < m) (j : Fin m) : payoff hm (center j) = 0 := by
  have h := payoff_le hm (center j) j
  rw [sub_self,abs_zero] at h
  exact h.antisymm (payoff_nonneg hm _)

private theorem separation (i : Fin m × Bool) (j : Fin m) : 1 ≤ |price i-center j| := by
  rcases lt_trichotomy i.1.val j.val with h | h | h
  · have q : (i.1.val : ℝ)+1 ≤ (j.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    have e : price i-center j ≤ -1 := by
      unfold center
      linarith only [price_high i,q]
    rw [abs_of_nonpos (by linarith only [e])]
    linarith only [e]
  · have e : i.1 = j := Fin.ext h
    rcases i with ⟨k,b⟩
    change k = j at e
    subst k
    cases b <;> simp only [price,center,Bool.false_eq_true,ite_false,ite_true,add_zero]
    · rw [show 4*(j.val : ℝ) - (4*(j.val : ℝ)+1) = -1 by ring]
      norm_num
    · rw [show 4*(j.val : ℝ)+2 - (4*(j.val : ℝ)+1) = 1 by ring]
      norm_num
  · have q : (j.val : ℝ)+1 ≤ (i.1.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    have e : 1 ≤ price i-center j := by
      unfold center
      linarith only [price_low i,q]
    rw [abs_of_nonneg (by linarith only [e])]
    exact e

/-- All original state prices are exactly one away from the nearest
conditional mean, including the first and last pairs. -/
theorem payoff_price (hm : 0 < m) (i : Fin m × Bool) : payoff hm (price i) = 1 := by
  obtain ⟨j,he⟩ := payoff_attains hm (price i)
  have lo := separation i j
  rw [← he] at lo
  have hi := payoff_le hm (price i) i.1
  have ha : |price i - center i.1| = 1 := by
    rcases i with ⟨j,b⟩
    cases b <;> simp only [price,center,Bool.false_eq_true,ite_false,ite_true,add_zero]
    · rw [show 4*(j.val : ℝ) - (4*(j.val : ℝ)+1) = -1 by ring]
      norm_num
    · rw [show 4*(j.val : ℝ)+2 - (4*(j.val : ℝ)+1) = 1 by ring]
      norm_num
  rw [ha] at hi
  exact hi.antisymm lo

private theorem mass_eq (hm : 0 < m) (j : Fin m) :
    (law hm).probEvent {i | report i = j} =
      ∑ i ∈ univ with report i = j, (law hm).pmf i := by
  rfl

/-- The midpoint is also the original MEL conditional expectation. -/
theorem conditional_mean (hm : 0 < m) (j : Fin m) :
    ((law hm).conditionalOnOrSelf {i | report i = j}).expect price = center j := by
  have hpos : 0 < (law hm).probEvent {i | report i = j} := by
    rw [mass_eq]
    exact denominator hm j
  have hsum : (law hm).expect (fun i => if i ∈ {k | report k = j} then price i else 0) =
      ∑ i ∈ univ with report i = j, (law hm).pmf i * price i := by
    rw [FinDist.expect_eq_sum,sum_filter]
    simp only [smul_eq_mul,Set.mem_ofPred_eq,mul_ite,mul_zero]
  have h := (law hm).probEvent_smul_expect_conditionalOnOrSelf {i | report i = j} price
  rw [smul_eq_mul,hsum] at h
  have he := quote_mean hm j
  change (∑ i ∈ univ with report i = j, (law hm).pmf i * price i) /
    (∑ i ∈ univ with report i = j, (law hm).pmf i) = center j at he
  rw [← he,← mass_eq]
  apply (eq_div_iff hpos.ne').mpr
  rw [mul_comm]
  exact h

/-- The nonlinear payoff loses exactly one, at every positive m. -/
theorem gap_exact (hm : 0 < m) : payoffGap price report (law hm) (payoff hm) = 1 := by
  unfold payoffGap
  simp_rw [payoff_price hm,conditional_mean hm,payoff_center hm]
  rw [FinDist.expect_const]
  simp

/-- The gap-to-worst-call-loss ratio is exactly 2m. -/
theorem ratio (hm : 0 < m) :
    payoffGap price report (law hm) (payoff hm) =
      (2 * (m : ℝ)) * (1 / (2 * (m : ℝ))) := by
  rw [gap_exact]
  have h : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp [h]

/-- Two or more separated means break convexity. This follows from the
verified convex-payoff transfer rather than a plot or sampled test. -/
theorem not_convex (hm : 1 < m) : ¬ ConvexOn ℝ Set.univ (payoff (show 0 < m by omega)) := by
  let hp : 0 < m := by omega
  intro hc
  have e := (transfer price report (law hp) (1 / (2 * (m : ℝ))) (call_bound hp)
    (payoff hp) hc (lipschitz hp)).2
  rw [gap_exact] at e
  have h : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hd : 0 < (2 : ℝ) * (m : ℝ) := by positivity
  have hh : 2 * (1 / (2 * (m : ℝ))) < 1 := by
    rw [show 2 * (1 / (2 * (m : ℝ))) = 2 / (2 * (m : ℝ)) by ring]
    exact (div_lt_iff₀ hd).mpr (by linarith)
  exact hh.not_ge e

/-- No finite universal multiplier controls arbitrary one-Lipschitz
payoffs by the worst call-pricing error. The witness has arbitrary positive
m, explicit price pairs and an attaining strike. -/
theorem no_universal_multiplier (C : ℝ) :
    ∃ (m : ℕ) (hm : 0 < m),
      OneLipschitz (payoff hm) ∧
      (∀ K, call price (law hm) K - compressed price report (law hm) K ≤ 1 / (2 * (m : ℝ))) ∧
      (∃ K, call price (law hm) K - compressed price report (law hm) K = 1 / (2 * (m : ℝ))) ∧
      C * (1 / (2 * (m : ℝ))) < payoffGap price report (law hm) (payoff hm) := by
  obtain ⟨m,h⟩ := exists_nat_gt (max 0 (C/2))
  have hpos : (0 : ℝ) < (m : ℝ) := (le_max_left _ _).trans_lt h
  have hm : 0 < m := by exact_mod_cast hpos
  have hC : C/2 < (m : ℝ) := (le_max_right _ _).trans_lt h
  refine ⟨m,hm,lipschitz hm,call_bound hm,⟨center ⟨0,hm⟩,call_peak hm ⟨0,hm⟩⟩,?_⟩
  rw [gap_exact,show C * (1 / (2 * (m : ℝ))) = C / (2 * (m : ℝ)) by ring]
  exact (div_lt_iff₀ (by positivity : 0 < 2 * (m : ℝ))).mpr (by linarith only [hC])

end MathEconLib.Examples.CompressedCall.ConvexPayoff.NonconvexFamily
