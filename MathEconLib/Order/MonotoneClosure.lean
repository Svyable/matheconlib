/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.FixedPoints
import Mathlib.Tactic.Linarith

/-!
# Monotone closure on a finite powerset

The trunk of the strategic-complements / tipping-points lane: a single generic,
domain-free closure operator for monotone consequence operators on the powerset
of a finite type, proved once and reused by every branch.

No circular certification: rules enter only as externally verified implications;
the operator propagates, it never certifies its own rules.

## Main definitions

* `MonotoneOperator α`: a monotone map `Set α → Set α`.
* `MonotoneOperator.iterateFrom T X n`: the `n`-fold parallel step
  `Y ↦ X ∪ T Y` applied to `∅` (at each step, *all* of `T` is applied at once).
* `MonotoneOperator.closureFrom T X`: the stabilized iterate, at stage
  `Fintype.card α + 1`.

## Main statements

* `MonotoneOperator.closureFrom_subset_of_forall_subset` (T1, soundness).
* `MonotoneOperator.exists_stable_iterate` and
  `MonotoneOperator.closureFrom_eq_iterateFrom_of_stable` (T2, termination:
  some stage `n ≤ Fintype.card α` is stable, and the closure is that iterate).
* `MonotoneOperator.subset_closureFrom`, `MonotoneOperator.closureFrom_closed`,
  `MonotoneOperator.closureFrom_le_of_closed` (T3: the closure is the least
  closed set containing the seed).
* `MonotoneOperator.closureFrom_mono_operator` (T4: rule monotonicity — a
  pointwise-larger operator and a larger seed only expand the closure).
* `MonotoneOperator.FairSequence.eventually_eq_closureFrom` (T5: order
  independence / confluence under fairness — any fair one-rule-at-a-time
  sequence stabilizes at exactly `closureFrom`; see `FairSequence`).

T5 is what licenses parallel discovery lanes to share certified facts
asynchronously: the parallel-step operator (`iterateFrom`) and fair
one-rule-at-a-time sequences agree on the limit.
-/

@[expose] public section

namespace MathEconLib

/-- A monotone consequence operator on the powerset of `α`: the bundled,
domain-free rule engine of this lane. Rules enter only as externally verified
implications; the operator propagates, it never certifies its own rules. -/
structure MonotoneOperator (α : Type*) where
  /-- The consequence map on configurations. -/
  toFun : Set α → Set α
  /-- Consequences only grow as the configuration grows. -/
  monotone' : Monotone toFun

namespace MonotoneOperator

variable {α : Type*} (T : MonotoneOperator α)

/-- One parallel step from the seed `X`: keep the seed and apply all of `T`. -/
def stepFrom (X Y : Set α) : Set α := X ∪ T.toFun Y

/-- The `n`-fold parallel iteration of `stepFrom T X`, started from `∅`. -/
def iterateFrom (X : Set α) (n : ℕ) : Set α :=
  (T.stepFrom X)^[n] ∅

theorem iterateFrom_zero (X : Set α) : T.iterateFrom X 0 = ∅ := rfl

theorem iterateFrom_succ (X : Set α) (n : ℕ) :
    T.iterateFrom X (n + 1) = X ∪ T.toFun (T.iterateFrom X n) := by
  rw [iterateFrom, Function.iterate_succ_apply']
  rfl

theorem iterateFrom_subset_iterateFrom_succ (X : Set α) (n : ℕ) :
    T.iterateFrom X n ⊆ T.iterateFrom X (n + 1) := by
  induction n with
  | zero => exact Set.empty_subset _
  | succ k ih =>
    calc T.iterateFrom X (k + 1) = X ∪ T.toFun (T.iterateFrom X k) :=
          T.iterateFrom_succ X k
      _ ⊆ X ∪ T.toFun (T.iterateFrom X (k + 1)) :=
          Set.union_subset_union_right _ (T.monotone' ih)
      _ = T.iterateFrom X (k + 2) := (T.iterateFrom_succ X (k + 1)).symm

theorem iterateFrom_mono (X : Set α) {m n : ℕ} (h : m ≤ n) :
    T.iterateFrom X m ⊆ T.iterateFrom X n := by
  induction h with
  | refl => exact Set.Subset.refl _
  | @step n _ ih => exact ih.trans (T.iterateFrom_subset_iterateFrom_succ X n)

theorem iterateFrom_le_of_closed {X Y : Set α} (hX : X ⊆ Y)
    (hY : T.toFun Y ⊆ Y) (n : ℕ) : T.iterateFrom X n ⊆ Y := by
  induction n with
  | zero => exact Set.empty_subset _
  | succ k ih =>
    rw [T.iterateFrom_succ]
    exact Set.union_subset hX ((T.monotone' ih).trans hY)

/-- **Termination, existence form (T2).** Some stage `n ≤ Fintype.card α` is
stable: the powerset of a finite type has height `Fintype.card α`, so a
strictly growing chain of iterates cannot have more strict steps than that. -/
theorem exists_stable_iterate [Fintype α] (X : Set α) :
    ∃ n ≤ Fintype.card α, T.iterateFrom X (n + 1) = T.iterateFrom X n := by
  classical
  by_contra hcon
  push_neg at hcon
  -- If no stage `≤ Fintype.card α` is stable, the cardinality of the iterates
  -- grows by at least one at each of the first `Fintype.card α + 1` steps.
  have key : ∀ k, k ≤ (T.iterateFrom X k).ncard := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hne := hcon k (by
        by_contra hk
        push_neg at hk
        have := ih
        have hcard : (T.iterateFrom X k).ncard ≤ Fintype.card α := by
          calc (T.iterateFrom X k).ncard ≤ (Set.univ : Set α).ncard :=
                Set.ncard_le_ncard (Set.subset_univ _)
            _ = Fintype.card α := by
                rw [Set.ncard_univ, Nat.card_eq_fintype_card]
        omega)
      have hsub := T.iterateFrom_subset_iterateFrom_succ X k
      have hss : T.iterateFrom X k ⊂ T.iterateFrom X (k + 1) :=
        Set.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hne h.symm⟩
      have hlt := Set.ncard_strictMono hss
      omega
  have htop := key (Fintype.card α + 1)
  have hcard : (T.iterateFrom X (Fintype.card α + 1)).ncard ≤ Fintype.card α := by
    calc (T.iterateFrom X (Fintype.card α + 1)).ncard ≤ (Set.univ : Set α).ncard :=
          Set.ncard_le_ncard (Set.subset_univ _)
      _ = Fintype.card α := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  omega

theorem iterateFrom_eq_of_stable {X : Set α} {n : ℕ}
    (hstab : T.iterateFrom X (n + 1) = T.iterateFrom X n) :
    ∀ k, T.iterateFrom X (n + k) = T.iterateFrom X n := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : T.iterateFrom X (n + (k + 1)) = T.stepFrom X (T.iterateFrom X (n + k)) := by
      rw [show n + (k + 1) = (n + k) + 1 by omega]
      exact Function.iterate_succ_apply' _ _ _
    rw [h1, ih]
    have h2 : T.iterateFrom X (n + 1) = T.stepFrom X (T.iterateFrom X n) :=
      Function.iterate_succ_apply' _ _ _
    rw [hstab] at h2
    exact h2.symm

/-- The stabilized iterate: the least closed set containing the seed, reached
by parallel iteration at stage `Fintype.card α + 1` at the latest. -/
def closureFrom [Fintype α] (X : Set α) : Set α :=
  T.iterateFrom X (Fintype.card α + 1)

/-- **Termination (T2).** The closure is the iterate at any stable stage
`n ≤ Fintype.card α`. -/
theorem closureFrom_eq_iterateFrom_of_stable [Fintype α] {X : Set α} {n : ℕ}
    (hn : n ≤ Fintype.card α)
    (hstab : T.iterateFrom X (n + 1) = T.iterateFrom X n) :
    T.closureFrom X = T.iterateFrom X n := by
  have h := T.iterateFrom_eq_of_stable hstab (Fintype.card α + 1 - n)
  rw [show n + (Fintype.card α + 1 - n) = Fintype.card α + 1 by omega] at h
  exact h

theorem stepFrom_closureFrom [Fintype α] (X : Set α) :
    T.stepFrom X (T.closureFrom X) = T.closureFrom X := by
  obtain ⟨n, hn, hstab⟩ := T.exists_stable_iterate X
  have hcl : T.closureFrom X = T.iterateFrom X n :=
    T.closureFrom_eq_iterateFrom_of_stable hn hstab
  rw [hcl]
  have h2 : T.iterateFrom X (n + 1) = T.stepFrom X (T.iterateFrom X n) :=
    Function.iterate_succ_apply' _ _ _
  rw [hstab] at h2
  exact h2.symm

/-- **T3, seed inclusion.** The seed is contained in its closure. -/
theorem subset_closureFrom [Fintype α] (X : Set α) : X ⊆ T.closureFrom X := by
  have hle : T.iterateFrom X 1 ⊆ T.closureFrom X :=
    T.iterateFrom_mono X (by omega)
  have h1 : X ⊆ T.iterateFrom X 1 := by
    rw [T.iterateFrom_succ]
    exact Set.subset_union_left
  exact h1.trans hle

/-- **T3, closedness.** The closure is closed under `T`. -/
theorem closureFrom_closed [Fintype α] (X : Set α) :
    T.toFun (T.closureFrom X) ⊆ T.closureFrom X := by
  have h : X ∪ T.toFun (T.closureFrom X) = T.closureFrom X :=
    T.stepFrom_closureFrom X
  intro i hi
  rw [← h]
  exact Set.mem_union_right _ hi

/-- **T3, least closed set.** The closure is contained in every closed
superset of the seed. -/
theorem closureFrom_le_of_closed [Fintype α] {X Y : Set α} (hX : X ⊆ Y)
    (hY : T.toFun Y ⊆ Y) : T.closureFrom X ⊆ Y :=
  T.iterateFrom_le_of_closed hX hY _

/-- **T1, soundness.** If the seed lies in a truth set `Truth` and `T` maps
every subset of `Truth` back into `Truth`, then the whole closure lies in
`Truth`: propagation from verified rules derives only truths. -/
theorem closureFrom_subset_of_forall_subset [Fintype α] {X Truth : Set α}
    (hX : X ⊆ Truth) (hT : ∀ Y ⊆ Truth, T.toFun Y ⊆ Truth) :
    T.closureFrom X ⊆ Truth :=
  T.closureFrom_le_of_closed hX (hT Truth (Set.Subset.refl _))

theorem iterateFrom_mono_operator {T' : MonotoneOperator α}
    (hT : T.toFun ≤ T'.toFun) {X X' : Set α} (hX : X ⊆ X') (n : ℕ) :
    T.iterateFrom X n ⊆ T'.iterateFrom X' n := by
  induction n with
  | zero => exact Set.empty_subset _
  | succ k ih =>
    calc T.iterateFrom X (k + 1) = X ∪ T.toFun (T.iterateFrom X k) :=
          T.iterateFrom_succ X k
      _ ⊆ X' ∪ T'.toFun (T'.iterateFrom X' k) :=
          Set.union_subset_union hX ((hT _).trans (T'.monotone' ih))
      _ = T'.iterateFrom X' (k + 1) := (T'.iterateFrom_succ X' k).symm

/-- **T4, rule monotonicity.** A pointwise-larger operator (more verified
rules) applied to a larger seed produces a larger closure: adding verified
rules only expands the closure. -/
theorem closureFrom_mono_operator [Fintype α] {T' : MonotoneOperator α}
    (hT : T.toFun ≤ T'.toFun) {X X' : Set α} (hX : X ⊆ X') :
    T.closureFrom X ⊆ T'.closureFrom X' :=
  T.iterateFrom_mono_operator hT hX _

/-- The closure is monotone in the seed. -/
theorem closureFrom_mono [Fintype α] {X X' : Set α} (hX : X ⊆ X') :
    T.closureFrom X ⊆ T.closureFrom X' :=
  T.closureFrom_mono_operator (le_refl _) hX

/-- Idempotence: closing a closed set changes nothing. -/
theorem closureFrom_closureFrom [Fintype α] (X : Set α) :
    T.closureFrom (T.closureFrom X) = T.closureFrom X :=
  le_antisymm
    (T.closureFrom_le_of_closed (Set.Subset.refl _) (T.closureFrom_closed X))
    (T.subset_closureFrom _)

/-- The closure is a fixed point of the one-step operator `Y ↦ X ∪ T Y`. -/
theorem closureFrom_fixed [Fintype α] (X : Set α) :
    X ∪ T.toFun (T.closureFrom X) = T.closureFrom X :=
  T.stepFrom_closureFrom X

/-! ### T5: order independence / confluence under fairness

The parallel-step operator `iterateFrom` applies *all* of `T` at every stage.
A `FairSequence` instead applies *one rule at a time*: each step either idles
or inserts a single currently-enabled consequence `y ∈ T (Xₙ)`. Fairness says
no enabled rule is starved forever: every `y` enabled at some stage appears at
some later stage (monotonicity means enabled is never disabled, so this is the
only fairness condition needed). T5 says every fair sequence stabilizes at
exactly the parallel closure — the outcome is independent of the order of rule
application, including interleavings produced by parallel lanes sharing
certified facts asynchronously. -/

/-- A fair one-rule-at-a-time application sequence for `T` from the seed `X₀`:
each step idles or inserts one enabled consequence, and every consequence
enabled at any stage is inserted at some later stage. -/
structure FairSequence (T : MonotoneOperator α) (X₀ : Set α) where
  /-- The configuration at each stage. -/
  seq : ℕ → Set α
  /-- The sequence starts at the seed. -/
  start : seq 0 = X₀
  /-- Each step idles or inserts a single enabled consequence. -/
  step : ∀ n, seq (n + 1) = seq n ∨
    ∃ y ∈ T.toFun (seq n), seq (n + 1) = insert y (seq n)
  /-- Fairness: no enabled rule is starved forever. -/
  fair : ∀ n, ∀ y ∈ T.toFun (seq n), ∃ m ≥ n, y ∈ seq m

namespace FairSequence

variable {T : MonotoneOperator α} {X₀ : Set α} (σ : T.FairSequence X₀)

theorem seq_mono {m n : ℕ} (h : m ≤ n) : σ.seq m ⊆ σ.seq n := by
  induction h with
  | refl => exact Set.Subset.refl _
  | @step n _ ih =>
    rcases σ.step n with h | ⟨y, _, hy⟩
    · rw [h]; exact ih
    · rw [hy]; exact ih.trans (Set.subset_insert _ _)

/-- **T5(i), upper bound.** Every stage of a fair sequence stays inside the
parallel closure. -/
theorem seq_subset_closureFrom [Fintype α] (n : ℕ) :
    σ.seq n ⊆ T.closureFrom X₀ := by
  induction n with
  | zero => rw [σ.start]; exact T.subset_closureFrom X₀
  | succ k ih =>
    rcases σ.step k with h | ⟨y, hy, hy'⟩
    · rw [h]; exact ih
    · rw [hy']
      exact Set.insert_subset
        (T.closureFrom_closed X₀ ((T.monotone' ih) hy)) ih

private theorem exists_stage_superset_finset (m₀ : ℕ)
    (s : Finset α) (hs : ∀ y ∈ s, ∃ m ≥ m₀, y ∈ σ.seq m) :
    ∃ m ≥ m₀, ∀ y ∈ s, y ∈ σ.seq m := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨m₀, le_refl _, by simp⟩
  | insert a s ha ih =>
    obtain ⟨m₁, hm₁, h₁⟩ := ih (fun y hy => hs y (Finset.mem_insert_of_mem hy))
    obtain ⟨m₂, hm₂, h₂⟩ := hs a (Finset.mem_insert_self a s)
    refine ⟨max m₁ m₂, le_trans hm₁ (le_max_left _ _), fun y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact σ.seq_mono (le_max_right _ _) h₂
    · exact σ.seq_mono (le_max_left _ _) (h₁ y hy)

/-- **T5(ii), lower bound.** Every parallel iterate appears inside some stage
of the fair sequence: fairness plus monotonicity force each derivation rank
to be derived. -/
theorem iterateFrom_subset_seq [Fintype α] (k : ℕ) :
    ∃ m, T.iterateFrom X₀ k ⊆ σ.seq m := by
  induction k with
  | zero => exact ⟨0, by simp [iterateFrom_zero]⟩
  | succ k ih =>
    obtain ⟨m₀, hm₀⟩ := ih
    classical
    have hfin : ∀ y ∈ (T.toFun (T.iterateFrom X₀ k)).toFinset,
        ∃ m ≥ m₀, y ∈ σ.seq m := by
      intro y hy
      rw [Set.mem_toFinset] at hy
      exact σ.fair m₀ y (T.monotone' hm₀ hy)
    obtain ⟨m, hm, hmall⟩ :=
      σ.exists_stage_superset_finset m₀ (T.toFun (T.iterateFrom X₀ k)).toFinset hfin
    refine ⟨m, ?_⟩
    rw [T.iterateFrom_succ]
    apply Set.union_subset
    · have h0 : σ.seq 0 ⊆ σ.seq m := σ.seq_mono (Nat.zero_le m)
      rw [σ.start] at h0
      exact h0
    · intro y hy
      exact hmall y (by rwa [Set.mem_toFinset])

/-- **T5, confluence under fairness.** Every fair one-rule-at-a-time sequence
stabilizes at exactly the parallel closure `closureFrom T X₀`: the outcome is
independent of the order of rule application. -/
theorem eventually_eq_closureFrom [Fintype α] :
    ∃ m, ∀ n ≥ m, σ.seq n = T.closureFrom X₀ := by
  obtain ⟨m, hm⟩ := σ.iterateFrom_subset_seq (Fintype.card α + 1)
  refine ⟨m, fun n hn => le_antisymm (σ.seq_subset_closureFrom n) ?_⟩
  exact hm.trans (σ.seq_mono hn)

/-- Any two fair sequences from the same seed have the same limit. -/
theorem eventually_eq_of_fair [Fintype α] (τ : T.FairSequence X₀) :
    ∃ m, ∀ n ≥ m, σ.seq n = τ.seq n := by
  obtain ⟨m₁, h₁⟩ := σ.eventually_eq_closureFrom
  obtain ⟨m₂, h₂⟩ := τ.eventually_eq_closureFrom
  exact ⟨max m₁ m₂, fun n hn =>
    (h₁ n (le_trans (le_max_left _ _) hn)).trans (h₂ n (le_trans (le_max_right _ _) hn)).symm⟩

end FairSequence

end MonotoneOperator

end MathEconLib
