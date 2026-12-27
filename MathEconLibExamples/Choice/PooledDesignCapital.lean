/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Choice.SharedCapital
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Capital pooling with joint design selection

Separate financing allows each project to choose its own minimax design.
A shared reserve allows a compatible tuple of designs from a finite joint menu.
The signed benefit of pooling is the largest attainable scenario-diversification
credit less the total regret in stand-alone design choices. This does not assume
that individually optimal designs can be combined, or that different projects
face different states.

The native operating design adapter counts each project's up-front expenditure,
settlement top-ups and procurement obligations exactly once. Between-project
obligations are assumed additive: shared checks or cross-project cash recycling
would require a different cost model.
-/

@[expose] public section

namespace MathEconLib.Examples.Choice.PooledDesignCapital

open CommitmentCapital

variable {I A S : Type*} {states : Finset S} (hs : states.Nonempty)
  (need : I → A → S → ℕ) {localMenu : I → Finset A}
  (hm : ∀ i, (localMenu i).Nonempty)

/-- The individually optimized reserve of one project. -/
def localOpt (i : I) : ℕ := committed (hm i) hs (need i)

/-- The sum of the separately optimized reserves. -/
def benchmark [Fintype I] : ℕ := ∑ i, localOpt hs need hm i

variable [Fintype I]

/-- Costs of all projects in the same state and chosen design tuple. -/
def totalNeed (d : I → A) (s : S) : ℕ := ∑ i, need i (d i) s

/-- The native minimax reserve of a chosen joint design. -/
def pool (d : I → A) : ℕ := reserve hs (totalNeed need) d

/-- The sum of individual worst-state reserves for a chosen tuple. -/
def ringFence (d : I → A) : ℕ := ∑ i, reserve hs (need i) (d i)

/-- Diversification credit, using signed arithmetic to expose the full ledger. -/
def credit (d : I → A) : ℤ := (ringFence hs need d : ℤ) - pool hs need d

/-- Total regret relative to individually optimized stand-alone reserves. -/
def localRegret (d : I → A) : ℤ :=
  (ringFence hs need d : ℤ) - benchmark hs need hm

/-- Separate state maxima dominate a common-state total. -/
theorem pool_le_ringFence (d : I → A) : pool hs need d ≤ ringFence hs need d := by
  unfold pool reserve
  apply (Finset.sup'_le_iff ..).mpr
  intro s hstate
  exact Finset.sum_le_sum fun i _ => Finset.le_sup' (need i (d i)) hstate

/-- The pooling credit is always nonnegative. -/
theorem credit_nonneg (d : I → A) : 0 ≤ credit hs need d := by
  have h := pool_le_ringFence hs need d
  unfold credit
  omega

/-- The signed pooling ledger is precisely the established ScenarioRegret
gap, with the natural-valued costs transported into integers. -/
theorem credit_eq_scenario_gap (d : I → A) :
    credit hs need d =
      ScenarioRegret.separate hs (fun x i s => (need i (x i) s : ℤ)) d -
        ScenarioRegret.joint hs (fun x i s => (need i (x i) s : ℤ)) d := by
  have castSup (g : S → ℕ) :
      ((states.sup' hs g : ℕ) : ℤ) = states.sup' hs (fun s => (g s : ℤ)) := by
    obtain ⟨s, hs', he⟩ := Finset.exists_mem_eq_sup' hs g
    apply le_antisymm
    · rw [he]
      exact Finset.le_sup' (fun t => (g t : ℤ)) hs'
    · apply (Finset.sup'_le_iff ..).mpr
      intro t ht
      exact Int.ofNat_le.mpr (Finset.le_sup' g ht)
  unfold credit ringFence pool reserve ScenarioRegret.separate ScenarioRegret.joint
  push_cast
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    exact castSup (need i (d i))
  · rw [castSup]
    congr 1
    funext s
    simp [totalNeed, Nat.cast_sum]

/-- Every locally feasible joint design has nonnegative stand-alone regret.
The finite joint menu need not be the entire product. -/
theorem regret_nonneg (d : I → A) (hd : ∀ i, d i ∈ localMenu i) :
    0 ≤ localRegret hs need hm d := by
  have h : benchmark hs need hm ≤ ringFence hs need d :=
    Finset.sum_le_sum fun i _ => Finset.inf'_le (reserve hs (need i)) (hd i)
  unfold localRegret
  omega

/-- The regret ledger is the sum of signed individual regrets. -/
theorem regret_sum (d : I → A) :
    localRegret hs need hm d =
      ∑ i, ((reserve hs (need i) (d i) : ℤ) - localOpt hs need hm i) := by
  rw [Finset.sum_sub_distrib]
  simp only [localRegret, ringFence, benchmark, Nat.cast_sum]

/-- The exact gain of any tuple relative to the stand-alone benchmark. -/
theorem tuple_gain (d : I → A) :
    (benchmark hs need hm : ℤ) - pool hs need d =
      credit hs need d - localRegret hs need hm d := by
  unfold credit localRegret
  ring

variable {jointMenu : Finset (I → A)} (hj : jointMenu.Nonempty)

/-- The pooled optimum uses the same commitment API as a single project. -/
def jointOpt : ℕ := committed hj hs (totalNeed need)

/-- The largest attainable diversification credit net of local design regret. -/
def maximumGain : ℤ := jointMenu.sup' hj fun d => credit hs need d - localRegret hs need hm d

/-- One admissible tuple attains the signed net gain, and the maximum equals
the difference of the individually optimized and jointly optimized reserves. -/
theorem maximum_gain :
    (benchmark hs need hm : ℤ) - jointOpt hs need hj = maximumGain hs need hm hj := by
  apply le_antisymm
  · obtain ⟨d, hd, he⟩ := Finset.exists_mem_eq_inf' hj (reserve hs (totalNeed need))
    have h := Finset.le_sup' (fun x => credit hs need x - localRegret hs need hm x) hd
    rw [← tuple_gain hs need hm d] at h
    change jointOpt hs need hj = pool hs need d at he
    rw [he]
    exact h
  · apply (Finset.sup'_le_iff ..).mpr
    intro d hd
    rw [← tuple_gain hs need hm d]
    have h : jointOpt hs need hj ≤ pool hs need d :=
      Finset.inf'_le (reserve hs (totalNeed need)) hd
    omega

/-- Actual attaining optimal design and exact credit/regret ledger. -/
theorem gain_attained :
    ∃ d ∈ jointMenu, pool hs need d = jointOpt hs need hj ∧
      credit hs need d - localRegret hs need hm d = maximumGain hs need hm hj := by
  obtain ⟨d, hd, he⟩ := Finset.exists_mem_eq_inf' hj (reserve hs (totalNeed need))
  change jointOpt hs need hj = pool hs need d at he
  refine ⟨d, hd, he.symm, ?_⟩
  rw [← tuple_gain hs need hm d, ← he, maximum_gain hs need hm hj]

/-- A fee fits the original budget exactly when some admissible tuple's
diversification credit covers both its stand-alone regret and the fee. -/
theorem fee_iff (fee : ℕ) :
    fee + jointOpt hs need hj ≤ benchmark hs need hm ↔
      ∃ d ∈ jointMenu, localRegret hs need hm d + (fee : ℤ) ≤ credit hs need d := by
  constructor
  · intro h
    obtain ⟨d, hd, he, _⟩ := gain_attained hs need hm hj
    refine ⟨d, hd, ?_⟩
    have hh := tuple_gain hs need hm d
    rw [he] at hh
    omega
  · rintro ⟨d, hd, h⟩
    have hh := tuple_gain hs need hm d
    have hmin : jointOpt hs need hj ≤ pool hs need d :=
      Finset.inf'_le (reserve hs (totalNeed need)) hd
    omega

/-- A compatible tuple of stand-alone minimizers is a sufficient condition
for pooling not to increase the required capital. It is not necessary. -/
theorem joint_le_of_compatible_minimizers
    (h : ∃ d ∈ jointMenu, ∀ i, reserve hs (need i) (d i) = localOpt hs need hm i) :
    jointOpt hs need hj ≤ benchmark hs need hm := by
  obtain ⟨d, hd, he⟩ := h
  have h₁ : jointOpt hs need hj ≤ pool hs need d :=
    Finset.inf'_le (reserve hs (totalNeed need)) hd
  have h₂ : ringFence hs need d = benchmark hs need hm :=
    Finset.sum_congr rfl fun i _ => he i
  exact h₁.trans ((pool_le_ringFence hs need d).trans h₂.le)

/-! ## Native operating capital adapter -/

open SharedCapital

variable {R K L X P J : Type*} [DecidableEq R] [DecidableEq P] [Fintype P] [Fintype J]

/-- For the native operating design, its scenario need is the exact budget
for that project's own fixed checks, repair, settlement and purchases. -/
noncomputable def operatingNeed (design : I → A → Design R K L X P J S)
    (i : I) (a : A) (s : S) : ℕ := demand (design i a) s

/-- A pool is sufficient in one state precisely when it can support a
budget split making each native operating design fundable in that state. -/
theorem operating_state_iff (design : I → A → Design R K L X P J S)
    (d : I → A) (s : S) (b : ℕ) :
    totalNeed (operatingNeed design) d s ≤ b ↔
      ∃ allocation : I → ℕ, (∑ i, allocation i) ≤ b ∧
        ∀ i, fundable (design i (d i)) {s} (allocation i) := by
  classical
  constructor
  · intro h
    refine ⟨fun i => operatingNeed design i (d i) s, h, fun i => ?_⟩
    apply (fundable_iff ..).mpr
    intro t ht
    have hts := Finset.mem_singleton.mp ht
    subst t
    exact le_rfl
  · rintro ⟨allocation, hb, ha⟩
    exact (Finset.sum_le_sum fun i _ =>
      (fundable_iff ..).mp (ha i) s (Finset.mem_singleton_self _)).trans hb

/-- Exact finite design threshold in terms of the native state budget split.
Each project's minimizing up-front pair can be fixed before the shock by
SharedCapital.fundable_iff; the residual allocation is state-dependent. -/
theorem operating_joint_budget (design : I → A → Design R K L X P J S)
    (b : ℕ) :
    jointOpt hs (operatingNeed design) hj ≤ b ↔
      ∃ d ∈ jointMenu, ∀ s ∈ states, ∃ allocation : I → ℕ,
        (∑ i, allocation i) ≤ b ∧
          ∀ i, fundable (design i (d i)) {s} (allocation i) := by
  classical
  rw [jointOpt, committed_le_iff]
  constructor
  · rintro ⟨d, hd, h⟩
    exact ⟨d, hd, fun s hstate => (operating_state_iff design d s b).mp (h s hstate)⟩
  · rintro ⟨d, hd, h⟩
    exact ⟨d, hd, fun s hstate => (operating_state_iff design d s b).mpr (h s hstate)⟩

/-! ## Sharp controls -/

/-- A locally optimal design of the first project costs n in both states.
Its alternative adds one unit to its standalone reserve. The second
project's fixed cost is concentrated in the opposite state. -/
def exampleNeed (n : ℕ) (i a s : Bool) : ℕ :=
  if i then (if s then n + 1 else 0)
  else if a then (if s then 0 else n + 1) else n

/-- The two-state menu used in the sharp controls is nonempty. -/
theorem bool_nonempty : ({true, false} : Finset Bool).Nonempty := ⟨true, by simp⟩

private theorem example_local_reserve (n : ℕ) (i a : Bool) :
    reserve bool_nonempty (exampleNeed n i) a = if i || a then n + 1 else n := by
  rw [reserve, Finset.sup'_insert (Finset.singleton_nonempty _)]
  cases i <;> cases a <;> simp [exampleNeed]

private theorem example_pool (n : ℕ) (d : Bool → Bool) :
    pool bool_nonempty (exampleNeed n) d = if d false then n + 1 else 2 * n + 1 := by
  rw [pool, reserve, Finset.sup'_insert (Finset.singleton_nonempty _)]
  cases hd : d false <;> simp [totalNeed, exampleNeed, hd]; omega

/-- A single unit of local design regret can buy an arbitrarily large gain
in common operating capital, even with just two projects and two states. -/
theorem sharp (n : ℕ) :
    let hm : ∀ _ : Bool, ({true, false} : Finset Bool).Nonempty := fun _ => bool_nonempty
    let hj : (Finset.univ : Finset (Bool → Bool)).Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
    benchmark bool_nonempty (exampleNeed n) hm = 2 * n + 1 ∧
      jointOpt bool_nonempty (exampleNeed n) hj = n + 1 ∧
      localRegret bool_nonempty (exampleNeed n) hm (fun _ => true) = 1 ∧
      maximumGain bool_nonempty (exampleNeed n) hm hj = n := by
  intro hm hj
  have hloc (i : Bool) : localOpt bool_nonempty (exampleNeed n) hm i = if i then n + 1 else n := by
    unfold localOpt committed
    rw [Finset.inf'_insert (Finset.singleton_nonempty _)]
    cases i <;> simp [example_local_reserve]
  have hb : benchmark bool_nonempty (exampleNeed n) hm = 2 * n + 1 := by
    simp [benchmark, hloc]
    omega
  have hp : jointOpt bool_nonempty (exampleNeed n) hj = n + 1 := by
    apply le_antisymm
    · have h := Finset.inf'_le (reserve bool_nonempty (totalNeed (exampleNeed n)))
        (Finset.mem_univ (fun _ : Bool => true))
      change jointOpt bool_nonempty (exampleNeed n) hj ≤ pool bool_nonempty (exampleNeed n)
        (fun _ => true) at h
      simpa [example_pool] using h
    · obtain ⟨d, _, he⟩ := Finset.exists_mem_eq_inf' hj
        (reserve bool_nonempty (totalNeed (exampleNeed n)))
      change jointOpt bool_nonempty (exampleNeed n) hj = pool bool_nonempty (exampleNeed n) d at he
      rw [he, example_pool]
      split <;> omega
  refine ⟨hb, hp, ?_, ?_⟩
  · rw [localRegret, hb, ringFence, Fintype.sum_bool]
    simp [example_local_reserve]
    omega
  · rw [← maximum_gain bool_nonempty (exampleNeed n) hm hj, hb, hp]
    omega

/-- A concrete native operating design with only procurement obligations.
Empty checking, waiver and settlement obligations are deliberately specified,
not silently removed. -/
def procurementDesign (purchase : S → ℕ) : Design Unit Unit Unit Unit Unit Unit S where
  claim := id
  needs := fun _ => ∅
  rank := fun _ => 0
  catalogue := ∅
  goals := ∅
  price := fun _ => 0
  cache := ∅
  available := by simp
  backed := by simp [VerificationExpenditure.supported]
  verifiable := ⟨∅, by simp [VerificationExpenditure.plans, VerificationExpenditure.supported]⟩
  hard := fun _ => True
  keep := fun _ _ => True
  terms := ∅
  waiver := fun _ => 0
  possible := ⟨(), trivial⟩
  cash := fun _ => 0
  batch := fun _ => []
  purchase := fun _ => purchase

/-- The native requirement is exactly the specified procurement cost. -/
theorem procurement_demand (purchase : S → ℕ) (s : S) :
    demand (procurementDesign purchase) s = purchase s := by
  have h : upfront (procurementDesign purchase) ≤ fixedBill (procurementDesign purchase) ∅ ∅ :=
    (least_fixed (procurementDesign purchase)).choose_spec.2
      ⟨∅, ∅, by simp [ready, procurementDesign, VerificationExpenditure.plans,
        VerificationExpenditure.supported, ConflictRepair.repairs], rfl⟩
  have hz : upfront (procurementDesign purchase) = 0 :=
    Nat.eq_zero_of_le_zero (by simpa [fixedBill] using h)
  rw [demand, hz]
  simp [contingent, procurementDesign, PaymentLiquidity.funding, PaymentLiquidity.serial]

/-- The sharp example is realized by actual native SharedCapital designs. -/
theorem sharp_operating_need (n : ℕ) :
    operatingNeed (fun i a : Bool => procurementDesign (exampleNeed n i a)) = exampleNeed n := by
  funext i a s
  exact procurement_demand _ _

/-- Failure of admissibility of individual minimizers can make pooling strictly
more expensive. One project with two designs suffices. -/
theorem constrained_counterexample :
    let hm : ∀ _ : Unit, ({true, false} : Finset Bool).Nonempty := fun _ => bool_nonempty
    let hj : ({fun _ : Unit => true} : Finset (Unit → Bool)).Nonempty :=
      Finset.singleton_nonempty _
    let need := fun (_ : Unit) (a : Bool) (_ : Bool) => if a then 1 else 0
    benchmark bool_nonempty need hm = 0 ∧ jointOpt bool_nonempty need hj = 1 := by
  intro hm hj need
  have hr (a : Bool) : reserve bool_nonempty (need ()) a = if a then 1 else 0 := by
    rw [reserve, Finset.sup'_insert (Finset.singleton_nonempty _)]
    cases a <;> simp [need]
  have hlocal : localOpt bool_nonempty need hm () = 0 := by
    unfold localOpt committed
    rw [Finset.inf'_insert (Finset.singleton_nonempty _)]
    simp [hr]
  constructor
  · simpa [benchmark] using hlocal
  · change ( {fun _ : Unit => true} : Finset (Unit → Bool)).inf' hj
      (reserve bool_nonempty (totalNeed need)) = 1
    rw [Finset.inf'_singleton, reserve, Finset.sup'_insert (Finset.singleton_nonempty _)]
    simp [totalNeed, need]

end MathEconLib.Examples.Choice.PooledDesignCapital
