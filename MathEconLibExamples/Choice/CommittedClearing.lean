/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (with AI assistance)
-/
module

public import MathEconLibExamples.Choice.ExactPaymentTargets
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Prod

/-!
# The cost of committing a multi-asset rescue before stress is observed

A stress changes both cash and the matrix of routed payments. The regulator wants
the same exact settlement in every stress. Adaptive finance waits for the stress
before allocating a hard budget. Committed finance places the money in advance.

At an interior payment, incoming resources plus the injection must equal the target.
Consequently uncertainty there can defeat every committed budget. Otherwise the
least common injection consists of the separate worst shortfalls at each node.
The sharp multiplier over adaptive finance is the smaller of the number of stresses
and the number of bank–asset nodes. No independence of shocks is needed.

For a single missing unit, limited information has an exact price. With L reports
and K units of funding, at most L times K distinct exposed locations can be covered,
and every such exposure set admits a feasible reporting rule.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.Choice.InterbankClearing

variable {B A S : Type*} [Fintype B] [Fintype A]
  (w : S → B × A → B × A → ℝ) (cash : S → B × A → ℝ)
  (face floor q : B × A → ℝ)

/-- An appropriation that can be reallocated after observing the stress. -/
def AdaptiveBudget (K : ℝ) : Prop :=
  ∀ s, ∃ u : B × A → ℝ, (∀ i, 0 ≤ u i) ∧ (∑ i, u i) ≤ K ∧
    clears (w s) face (cash s + u) floor q ∧
    ∀ p, clears (w s) face (cash s + u) floor p → p = q

/-- A single irrevocable allocation, with unique clearing under every stress. -/
def CommittedBudget (K : ℝ) : Prop :=
  ∃ u : B × A → ℝ, (∀ i, 0 ≤ u i) ∧ (∑ i, u i) ≤ K ∧
    ∀ s, clears (w s) face (cash s + u) floor q ∧
      ∀ p, clears (w s) face (cash s + u) floor p → p = q

/-- Cash and receipts may offset one another, but their sum must be stable
where neither the floor nor the cap absorbs a change. -/
def StableInterior : Prop :=
  ∀ i, floor i < q i → q i < face i → ∀ s t,
    cash s i + receipts (w s) q i = cash t i + receipts (w t) q i

/-- One test per stress suffices when funding can respond to the observation. -/
theorem adaptive_budget_iff (hw : ∀ s i j, 0 ≤ w s i j)
    (out : ∀ s i, ∑ j, w s i j < 1) (hg : ∀ i, 0 ≤ floor i)
    (hf : ∀ i, floor i ≤ face i) (K : ℝ) :
    AdaptiveBudget w cash face floor q K ↔
      ∀ s, ExactTarget (w s) face (cash s) floor q ∧
        (∑ i, targetFunding (w s) (cash s) floor q i) ≤ K :=
  forall_congr' fun s =>
    exact_target_budget_iff (w s) face (cash s) floor q (hw s) (out s) hg hf K

/-- At a strictly interior settlement, the available resources are pinned
even when the network admits other equilibria. -/
theorem committed_stable {K : ℝ} (h : CommittedBudget w cash face floor q K) :
    StableInterior w cash face floor q := by
  obtain ⟨u, _, _, hq⟩ := h
  intro i hl hr s t
  have pin (a : S) : cash a i + u i + receipts (w a) q i = q i := by
    have hstep : min (face i) (max (floor i)
        (cash a i + u i + receipts (w a) q i)) = q i :=
      congrFun (hq a).1.2 i
    grind
  linarith only [pin s, pin t]

variable [Fintype S] [Nonempty S]

/-- Each node is funded against its own worst scenario. -/
def committedFunding (i : B × A) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun s => targetFunding (w s) (cash s) floor q i

/-- The envelope is necessary node by node, including for budgets with
different prices at different nodes. -/
theorem committedFunding_le (hf : ∀ i, floor i ≤ face i)
    {u : B × A → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hq : ∀ s, clears (w s) face (cash s + u) floor q) :
    committedFunding w cash floor q ≤ u :=
  fun i => Finset.sup'_le _ _ fun s _ =>
    (exact_target_necessary (w s) face (cash s) floor q hf hu (hq s)).2 i

/-- The largest shortfall suffices. At the floor all shortfalls vanish,
at interior nodes they coincide, and the face cap absorbs overfunding. -/
theorem committedFunding_clears (hg : ∀ i, 0 ≤ floor i)
    (ht : ∀ s, ExactTarget (w s) face (cash s) floor q)
    (hs : StableInterior w cash face floor q) :
    (∀ i, 0 ≤ committedFunding w cash floor q i) ∧
    ∀ s, clears (w s) face (cash s + committedFunding w cash floor q) floor q := by
  have worst (i : B × A) : ∃ t, committedFunding w cash floor q i =
      targetFunding (w t) (cash t) floor q i := by
    obtain ⟨t, _, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun a => targetFunding (w a) (cash a) floor q i)
    exact ⟨t, h⟩
  constructor
  · intro i
    obtain ⟨t, h⟩ := worst i
    rw [h]
    exact (exact_target_sufficient (w t) face (cash t) floor q hg (ht t)).1 i
  · intro s
    refine ⟨fun i => ⟨(hg i).trans (ht s i).1, (ht s i).2.1⟩, funext fun i => ?_⟩
    obtain ⟨t, h⟩ := worst i
    have hle : targetFunding (w s) (cash s) floor q i ≤ committedFunding w cash floor q i :=
      Finset.le_sup' (fun a => targetFunding (w a) (cash a) floor q i) (Finset.mem_univ s)
    obtain ⟨hl, hr, hc⟩ := ht s i
    have heq : floor i < q i → q i < face i →
        cash s i + receipts (w s) q i = cash t i + receipts (w t) q i :=
      fun a b => hs i a b s t
    simp only [step, Pi.add_apply]
    unfold targetFunding at h hle
    split at h <;> grind

/-- Exact budget test with correlated changes in both routing and cash. -/
theorem committed_budget_iff (hw : ∀ s i j, 0 ≤ w s i j)
    (out : ∀ s i, ∑ j, w s i j < 1) (hg : ∀ i, 0 ≤ floor i)
    (hf : ∀ i, floor i ≤ face i) (K : ℝ) :
    CommittedBudget w cash face floor q K ↔
      (∀ s, ExactTarget (w s) face (cash s) floor q) ∧
      StableInterior w cash face floor q ∧ (∑ i, committedFunding w cash floor q i) ≤ K := by
  constructor
  · intro h
    have hs := committed_stable w cash face floor q h
    obtain ⟨u, hu, hb, hq⟩ := h
    have hle := committedFunding_le w cash face floor q hf hu (fun s => (hq s).1)
    exact ⟨fun s => (exact_target_necessary (w s) face (cash s) floor q hf hu (hq s).1).1,
      hs, (Finset.sum_le_sum fun i _ => hle i).trans hb⟩
  · rintro ⟨ht, hs, hb⟩
    obtain ⟨hu, hq⟩ := committedFunding_clears w cash face floor q hg ht hs
    exact ⟨_, hu, hb, fun s => ⟨hq s, fun _ hp =>
      unique (w s) face _ floor (hw s) (out s) hp (hq s)⟩⟩

/-- The exact feasibility obstruction also gives a sharp bound on the
extra appropriation. Sum first over stresses or first over nodes. -/
theorem commitment_multiplier_iff (hw : ∀ s i j, 0 ≤ w s i j)
    (out : ∀ s i, ∑ j, w s i j < 1) (hg : ∀ i, 0 ≤ floor i)
    (hf : ∀ i, floor i ≤ face i) {K : ℝ} (h : AdaptiveBudget w cash face floor q K) :
    CommittedBudget w cash face floor q
      ((min (Fintype.card S) (Fintype.card (B × A)) : ℕ) * K) ↔
    StableInterior w cash face floor q := by
  refine ⟨committed_stable w cash face floor q, fun hs => ?_⟩
  have ha := (adaptive_budget_iff w cash face floor q hw out hg hf K).mp h
  refine (committed_budget_iff w cash face floor q hw out hg hf _).mpr
    ⟨fun s => (ha s).1, hs, ?_⟩
  let d := fun s => targetFunding (w s) (cash s) floor q
  have hn (s : S) (i : B × A) : 0 ≤ d s i :=
    (exact_target_sufficient (w s) face (cash s) floor q hg (ha s).1).1 i
  rcases le_total (Fintype.card S) (Fintype.card (B × A)) with hm | hn'
  · rw [min_eq_left hm]
    calc
      _ ≤ ∑ i, ∑ s, d s i := Finset.sum_le_sum fun i _ =>
        Finset.sup'_le _ _ fun s _ =>
          Finset.single_le_sum (f := fun t => d t i) (fun t _ => hn t i) (Finset.mem_univ s)
      _ = ∑ s, ∑ i, d s i := Finset.sum_comm
      _ ≤ ∑ _s : S, K := Finset.sum_le_sum fun s _ => (ha s).2
      _ = _ := by simp
  · rw [min_eq_right hn']
    calc
      _ ≤ ∑ _i : B × A, K := Finset.sum_le_sum fun _i _ =>
        Finset.sup'_le _ _ fun s _ =>
          (Finset.single_le_sum (f := d s) (fun j _ => hn s j) (Finset.mem_univ _i)).trans (ha s).2
      _ = _ := by simp

/-- One missing unit per stress. The exact committed cost counts distinct
exposed nodes, so duplicating a stress cannot increase the appropriation. -/
theorem one_shortfall_budgets [DecidableEq (B × A)] (f : S → B × A) (K : ℝ) :
    let c := fun s i => if i = f s then (0 : ℝ) else 1
    (AdaptiveBudget 0 c 1 0 1 K ↔ 1 ≤ K) ∧
      (CommittedBudget 0 c 1 0 1 K ↔ ((Finset.univ.image f).card : ℝ) ≤ K) := by
  intro c
  let w₀ : S → B × A → B × A → ℝ := 0
  have hw : ∀ s i j, 0 ≤ w₀ s i j := by simp [w₀]
  have out : ∀ s i, ∑ j, w₀ s i j < 1 := by simp [w₀]
  have ht (s : S) : ExactTarget (w₀ s) 1 (c s) 0 1 := by simp [ExactTarget]
  have hs : StableInterior w₀ c 1 0 1 := by simp [StableInterior]
  have hd (s : S) (i : B × A) : targetFunding (w₀ s) (c s) 0 1 i =
      if i = f s then (1 : ℝ) else 0 := by
    by_cases h : i = f s <;> simp [targetFunding, receipts, c, w₀, h]
  have he (i : B × A) : committedFunding w₀ c 0 1 i =
      if i ∈ Finset.univ.image f then (1 : ℝ) else 0 := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro s h
      rw [hd]
      by_cases hi : i = f s
      · subst i
        simp [Finset.mem_image_of_mem f h]
      · rw [ite_eq_right hi]
        split <;> simp
    · split
      next hi =>
        obtain ⟨s, h, rfl⟩ := Finset.mem_image.mp hi
        exact Finset.le_sup'_of_le _ h (by simp [hd])
      next hi =>
        obtain ⟨s⟩ := ‹Nonempty S›
        exact Finset.le_sup'_of_le _ (Finset.mem_univ s) (by rw [hd]; split <;> simp)
  constructor
  · rw [adaptive_budget_iff w₀ c 1 0 1 hw out (by simp) (by simp)]
    simp [ht, hd]
  · rw [committed_budget_iff w₀ c 1 0 1 hw out (by simp) (by simp)]
    have hsum : (∑ i, committedFunding w₀ c 0 1 i) = ((Finset.univ.image f).card : ℝ) := by
      simp_rw [he]
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp [ht, hs, hsum]

/-- Attain the multiplier in every nonempty rectangular dimension. With
more stresses than nodes, simply repeat some of the unit shortfalls. -/
theorem commitment_multiplier_sharp (B A S : Type*) [Fintype B] [Fintype A] [Fintype S]
    [Nonempty B] [Nonempty A] [Nonempty S] :
    ∃ c : S → B × A → ℝ, (∀ s i, 0 ≤ c s i) ∧ ∀ K : ℝ,
      (AdaptiveBudget 0 c 1 0 1 K ↔ 1 ≤ K) ∧
      (CommittedBudget 0 c 1 0 1 K ↔ (min (Fintype.card S) (Fintype.card (B × A)) : ℕ) ≤ K) := by
  classical
  have hex : ∃ f : S → B × A, (Finset.univ.image f).card =
      min (Fintype.card S) (Fintype.card (B × A)) := by
    rcases le_total (Fintype.card S) (Fintype.card (B × A)) with h | h
    · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
      refine ⟨e, ?_⟩
      rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, min_eq_left h]
    · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
      refine ⟨Function.invFun e, ?_⟩
      rw [Finset.image_univ_of_surjective (Function.invFun_surjective e.injective),
        Finset.card_univ, min_eq_right h]
  obtain ⟨f, hf⟩ := hex
  refine ⟨fun s i => if i = f s then 0 else 1, ?_, fun K => ?_⟩
  · intro s i
    dsimp only
    split <;> simp
  · rw [← hf]
    exact one_shortfall_budgets f K

/-- Even a single interior node can separate adaptive feasibility from
committed feasibility at every budget. -/
theorem interior_commitment_impossible :
    let c := fun (s : Bool) (_ : Unit × Unit) => if s then (1 : ℝ) else 0
    let d := fun _ : Unit × Unit => (2 : ℝ)
    AdaptiveBudget 0 c d 0 1 1 ∧ ∀ K, ¬CommittedBudget 0 c d 0 1 K := by
  intro c d
  constructor
  · rw [adaptive_budget_iff 0 c d 0 1 (by simp) (by simp) (by simp) (by norm_num [d])]
    intro s
    cases s <;> norm_num [ExactTarget, targetFunding, receipts, c, d]
  · intro K h
    have he := committed_stable 0 c d 0 1 h ((), ()) (by simp) (by norm_num [d]) false true
    norm_num [c, receipts] at he

omit [Nonempty S]
variable {L : Type*}

/-- An allocation may depend on the observed report, and must work in every
stress producing that report. An unused report needs no resources. -/
def ReportedBudget (signal : S → L) (K : ℝ) : Prop :=
  ∀ l : L, CommittedBudget (fun s : {s // signal s = l} => w s.val)
    (fun s => cash s.val) face floor q K

/-- Given one missing unit at node f(s), a report is affordable exactly when
its possible deficit locations fit in the budget. Different reports may cover
the same location. -/
theorem one_shortfall_report_iff [DecidableEq (B × A)] [DecidableEq L]
    (f : S → B × A) (signal : S → L) (K : ℕ) :
    ReportedBudget 0 (fun s i => if i = f s then 0 else 1) 1 0 1 signal K ↔
      ∀ l, (Finset.univ.image (fun s : {s // signal s = l} => f s.val)).card ≤ K := by
  unfold ReportedBudget
  apply forall_congr'
  intro l
  cases isEmpty_or_nonempty {s // signal s = l} with
  | inl h =>
    constructor
    · intro _
      simp
    · intro _
      exact ⟨0, by simp, by simp, fun s => isEmptyElim s⟩
  | inr h =>
    simpa only [Nat.cast_le] using!
      (one_shortfall_budgets (fun s : {s // signal s = l} => f s.val) K).2

/-- Exact communication versus cash frontier. Each of the available reports
can cover K distinct missing units in mutually exclusive stresses. A code
assigns each exposed location an unused slot in a report. -/
theorem one_shortfall_report_capacity [DecidableEq (B × A)] (f : S → B × A)
    (L : Type*) [Fintype L] (K : ℕ) :
    (∃ signal : S → L, ReportedBudget 0 (fun s i => if i = f s then 0 else 1)
      1 0 1 signal K) ↔ (Finset.univ.image f).card ≤ Fintype.card L * K := by
  classical
  constructor
  · rintro ⟨g, h⟩
    let D := fun l => Finset.univ.image (fun s : {s // g s = l} => f s.val)
    have cover : Finset.univ.image f ⊆ Finset.univ.biUnion D := by
      intro i hi
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_biUnion.mpr ⟨g s, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨⟨s, rfl⟩, Finset.mem_univ _, rfl⟩⟩
    have bound := (one_shortfall_report_iff f g K).mp h
    rw [← Finset.card_univ]
    exact (Finset.card_le_card cover).trans (Finset.card_biUnion_le_card_mul _ D K
      (fun l _ => bound l))
  · intro h
    let U := Finset.univ.image f
    have size : Fintype.card U ≤ Fintype.card (L × Fin K) := by
      rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin]
      exact h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
    let node (s : S) : U := ⟨f s, Finset.mem_image_of_mem f (Finset.mem_univ s)⟩
    let g (s : S) := (e (node s)).1
    refine ⟨g, (one_shortfall_report_iff f g K).mpr ?_⟩
    intro l
    let D := Finset.univ.image (fun s : {s // g s = l} => f s.val)
    have sub : D ⊆ U := by
      intro i hi
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hi
      exact (node s.val).property
    let lift (i : D) : U := ⟨i.val, sub i.property⟩
    have first (i : D) : (e (lift i)).1 = l := by
      rcases i with ⟨i, hi⟩
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hi
      exact s.property
    have inj : Function.Injective (fun i : D => (e (lift i)).2) := by
      intro i j he
      have hEq := e.injective (Prod.ext ((first i).trans (first j).symm) he)
      exact Subtype.ext (congrArg (fun a : U => a.val) hEq)
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective _ inj

end MathEconLib.Examples.Choice.InterbankClearing
