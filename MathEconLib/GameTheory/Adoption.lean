/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Order.MonotoneClosure
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.Ring.Unbundled.Rat
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.FixedPoints
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Adoption games, cascades, and tipping points

Branch 1 of the strategic-complements / tipping-points lane, built on the
generic trunk `MathEconLib.Order.MonotoneClosure`. Trunk facts are used as
corollaries here, never reproved.

An adoption game has finitely many agents, each with a rational gain from
adopting that depends on the set of current adopters. The
strategic-complements hypothesis is `Monotone (gain i)`: more adopters never
lower any agent's gain. On the powerset lattice this is exactly the
monotonicity of the adoption response; in the language of
`MathEconLib.ComparativeStatics.Topkis` (the cardinal Topkis bridge, upstream
PR #607, merged), supermodularity plus increasing differences of an objective
on a lattice imply precisely this kind of monotone response of maximizers
(Milgrom–Shannon). Here monotonicity of `gain i` is a *hypothesis* of the
structure; what is *derived* is everything below: extremal equilibria,
cascades, and the tipping-point certificate. The falsifier at the end of this
file shows the hypothesis is load-bearing: without it, an adoption response
can have no equilibrium at all.

This module is the finite population-game shape named in MathEconLib issue
#277 (finite-action population games), with technology adoption under network
effects as the named application.

## Main statements

* `AdoptionGame.leastEquilibrium` / `greatestEquilibrium`: the equilibria
  `response G s X = X` have a least and a greatest element (Knaster–Tarski,
  via Mathlib's `OrderHom.lfp` / `OrderHom.gfp`; Tarski is not reproved).
* `AdoptionGame.cascade_isEquilibrium`: the cascade from the empty seed is
  the least equilibrium; the cascade from any seed is the least
  adoption-saturated (response-closed) configuration containing the seed.
* `AdoptionGame.cascade_eventually_eq_of_fair`: the cascade outcome is
  independent of the order in which agents adopt, under fairness (T5
  corollary): no agent who would adopt at the current configuration is
  starved forever.
* `AdoptionGame.exists_candidate_le_of_cascade_eq_univ` (attainment) and
  `AdoptionGame.IsTippingPoint`: the tipping-point certificate — correctness
  and sharpness of the least full-adoption subsidy among the finitely many
  critical candidates.
-/

@[expose] public section

namespace MathEconLib.GameTheory

/-- A finite adoption game with strategic complements: each agent's rational
gain from adopting is monotone in the set of adopters, bundled as a monotone
map `Set I →o ℚ` (the strategic-complements hypothesis `Hmono`). -/
structure AdoptionGame (I : Type*) [Fintype I] where
  /-- The gain of agent `i` from adopting when the adopters are `X`, as a
  monotone map in `X`. -/
  gain : I → Set I →o ℚ

namespace AdoptionGame

variable {I : Type*} [Fintype I] (G : AdoptionGame I)

/-- Strategic complements: more adopters never lower any agent's gain. -/
theorem monotone_gain (i : I) : Monotone (G.gain i) := (G.gain i).monotone'

/-- The adoption response at uniform subsidy `s`: the agents who (weakly)
want to adopt at configuration `X`. -/
def response (s : ℚ) (X : Set I) : Set I := {i | 0 ≤ G.gain i X + s}

theorem response_mono (s : ℚ) : Monotone (G.response s) := by
  intro X Y hXY i hi
  have h := G.monotone_gain i hXY
  exact le_trans hi (by linarith : G.gain i X + s ≤ G.gain i Y + s)

theorem response_mono_subsidy {s s' : ℚ} (hs : s ≤ s') (X : Set I) :
    G.response s X ⊆ G.response s' X := by
  intro i hi
  simp only [response, Set.mem_setOf_eq] at hi ⊢
  linarith

/-- The inflationary cascade operator at subsidy `s`, as a trunk
`MonotoneOperator`: keep current adopters and add everyone who wants in. -/
def cascadeOperator (s : ℚ) : MonotoneOperator I where
  toFun X := X ∪ G.response s X
  monotone' := by
    intro X Y hXY
    exact Set.union_subset_union hXY (G.response_mono s hXY)

theorem cascadeOperator_toFun (s : ℚ) (X : Set I) :
    (G.cascadeOperator s).toFun X = X ∪ G.response s X := rfl

/-- The cascade from a seed: the trunk closure of the seed under the cascade
operator. -/
def cascade (s : ℚ) (seed : Set I) : Set I :=
  (G.cascadeOperator s).closureFrom seed

theorem cascade_eq_iterateFrom (s : ℚ) (seed : Set I) :
    G.cascade s seed =
      (G.cascadeOperator s).iterateFrom seed (Fintype.card I + 1) := rfl

/-- An equilibrium at subsidy `s`: adopters are exactly the agents who want
to adopt. -/
def IsEquilibrium (s : ℚ) (X : Set I) : Prop := G.response s X = X

theorem cascade_response_subset (s : ℚ) (seed : Set I) :
    G.response s (G.cascade s seed) ⊆ G.cascade s seed := by
  have h := (G.cascadeOperator s).closureFrom_closed seed
  exact fun i hi => h (Set.mem_union_right _ hi)

/-- The cascade from a seed is the least adoption-saturated configuration
containing the seed: it is response-closed, and contained in every
response-closed superset of the seed (trunk T3, specialized). -/
theorem cascade_le_of_response_closed {s : ℚ} {seed Y : Set I}
    (hseed : seed ⊆ Y) (hY : G.response s Y ⊆ Y) :
    G.cascade s seed ⊆ Y :=
  (G.cascadeOperator s).closureFrom_le_of_closed hseed
    (Set.union_subset (Set.Subset.refl _) hY)

/-- Soundness of the cascade (trunk T1, specialized): if the seed lies in a
set `Truth` and the response maps subsets of `Truth` into `Truth`, every
cascaded adopter lies in `Truth` — every cascaded adopter is forced by the
rules. -/
theorem cascade_subset_of_forall_subset {s : ℚ} {seed Truth : Set I}
    (hseed : seed ⊆ Truth)
    (hT : ∀ Y ⊆ Truth, G.response s Y ⊆ Truth) :
    G.cascade s seed ⊆ Truth :=
  (G.cascadeOperator s).closureFrom_subset_of_forall_subset hseed
    (fun Y hY => Set.union_subset hY (hT Y hY))

/-- Termination of the cascade (trunk T2, specialized): the cascade is the
iterate at some stable stage `n ≤ Fintype.card I`. -/
theorem exists_stable_cascade_iterate (s : ℚ) (seed : Set I) :
    ∃ n ≤ Fintype.card I,
      (G.cascadeOperator s).iterateFrom seed (n + 1) =
        (G.cascadeOperator s).iterateFrom seed n :=
  (G.cascadeOperator s).exists_stable_iterate seed

/-- The cascade is monotone in the seed (trunk T4 corollary). -/
theorem cascade_mono_seed {s : ℚ} {seed seed' : Set I} (h : seed ⊆ seed') :
    G.cascade s seed ⊆ G.cascade s seed' :=
  (G.cascadeOperator s).closureFrom_mono h

/-- The cascade is monotone in the subsidy (trunk T4): a larger subsidy is a
pointwise-larger cascade operator, so it only expands the cascade. -/
theorem cascade_mono_subsidy {s s' : ℚ} (hs : s ≤ s') (seed : Set I) :
    G.cascade s seed ⊆ G.cascade s' seed :=
  (G.cascadeOperator s).closureFrom_mono_operator
    (fun X => Set.union_subset_union le_rfl (G.response_mono_subsidy hs X)) le_rfl

/-- **Order independence of cascades (T5 corollary).** Any fair
one-agent-at-a-time adoption sequence from a seed — agents adopt one at a
time, in any order, provided no agent who would adopt at the current
configuration is starved forever — stabilizes at exactly the cascade. The
tipping outcome does not depend on adoption sequencing. This is trunk T5
applied to the cascade operator; the chaotic-iteration argument is not
reproved here. -/
theorem cascade_eventually_eq_of_fair {s : ℚ} {seed : Set I}
    (σ : (G.cascadeOperator s).FairSequence seed) :
    ∃ m, ∀ n ≥ m, σ.seq n = G.cascade s seed :=
  σ.eventually_eq_closureFrom

/-- The cascade from the empty seed is an equilibrium. -/
theorem cascade_isEquilibrium (s : ℚ) : G.IsEquilibrium s (G.cascade s ∅) := by
  apply le_antisymm (G.cascade_response_subset s ∅)
  apply G.cascade_le_of_response_closed (Set.empty_subset _)
  exact G.response_mono s (G.cascade_response_subset s ∅)

/-- The cascade from the empty seed is the least equilibrium. (An equilibrium
above an arbitrary seed need not exist — a seed agent who never wants to
adopt blocks it — so least-equilibrium is stated for the empty seed, and for
general seeds the cascade is the least response-closed configuration, above.) -/
theorem cascade_le_of_isEquilibrium {s : ℚ} {X : Set I}
    (hX : G.IsEquilibrium s X) : G.cascade s ∅ ⊆ X :=
  G.cascade_le_of_response_closed (Set.empty_subset _) hX.le

/-- The response as a monotone map on the powerset lattice, for
Knaster–Tarski. -/
def responseOrderHom (s : ℚ) : Set I →o Set I where
  toFun := G.response s
  monotone' := G.response_mono s

/-- The least equilibrium, as the Knaster–Tarski least fixed point of the
response. -/
noncomputable def leastEquilibrium (s : ℚ) : Set I := (G.responseOrderHom s).lfp

theorem leastEquilibrium_isEquilibrium (s : ℚ) :
    G.IsEquilibrium s (G.leastEquilibrium s) :=
  (G.responseOrderHom s).isFixedPt_lfp

theorem leastEquilibrium_le {s : ℚ} {X : Set I} (hX : G.IsEquilibrium s X) :
    G.leastEquilibrium s ⊆ X :=
  (G.responseOrderHom s).lfp_le_fixed hX

/-- The least equilibrium is the cascade from the empty seed. -/
theorem leastEquilibrium_eq_cascade (s : ℚ) :
    G.leastEquilibrium s = G.cascade s ∅ :=
  le_antisymm (G.leastEquilibrium_le (G.cascade_isEquilibrium s))
    (G.cascade_le_of_isEquilibrium (G.leastEquilibrium_isEquilibrium s))

/-- The greatest equilibrium, as the Knaster–Tarski greatest fixed point of
the response. -/
noncomputable def greatestEquilibrium (s : ℚ) : Set I := (G.responseOrderHom s).gfp

theorem greatestEquilibrium_isEquilibrium (s : ℚ) :
    G.IsEquilibrium s (G.greatestEquilibrium s) :=
  (G.responseOrderHom s).isFixedPt_gfp

theorem le_greatestEquilibrium {s : ℚ} {X : Set I} (hX : G.IsEquilibrium s X) :
    X ⊆ G.greatestEquilibrium s :=
  (G.responseOrderHom s).le_gfp hX.ge

/-! ### The tipping-point certificate -/

/-- The finitely many critical subsidies: `0` and `-gain i X` over all agents
and configurations. Between consecutive candidates the cascade is constant,
so the least full-adoption subsidy, if any, is attained at a candidate. -/
def candidates : Finset ℚ :=
  {0} ∪ (Finset.univ : Finset (I × Set I)).image (fun p => - G.gain p.1 p.2)

theorem zero_mem_candidates : (0 : ℚ) ∈ G.candidates :=
  Finset.mem_union_left _ (Finset.mem_singleton_self 0)

theorem neg_gain_mem_candidates (i : I) (X : Set I) :
    - G.gain i X ∈ G.candidates :=
  Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨(i, X), Finset.mem_univ _, rfl⟩)

/-- The decidable full-adoption check (as a proposition): the cascade from
the empty seed at subsidy `s` reaches every agent. -/
def CascadeFull (s : ℚ) : Prop := G.cascade s ∅ = ⊤

noncomputable instance (s : ℚ) : Decidable (G.CascadeFull s) := by
  unfold CascadeFull
  classical
  infer_instance

private theorem iterateFrom_subset_of_le {s c : ℚ} (hc : ∀ k, ∀ i ∈ G.response s
      ((G.cascadeOperator s).iterateFrom ∅ k),
      - G.gain i ((G.cascadeOperator s).iterateFrom ∅ k) ≤ c) :
    ∀ k, (G.cascadeOperator s).iterateFrom ∅ k ⊆
      (G.cascadeOperator c).iterateFrom ∅ k := by
  intro k
  induction k with
  | zero => exact Set.empty_subset _
  | succ k ih =>
    rw [(G.cascadeOperator s).iterateFrom_succ, (G.cascadeOperator c).iterateFrom_succ,
      G.cascadeOperator_toFun, G.cascadeOperator_toFun]
    apply Set.union_subset_union (Set.Subset.refl _)
    apply Set.union_subset_union ih
    intro i hi
    have hle := hc k i hi
    have hg := G.monotone_gain i ih
    have hi' : i ∈ G.response c ((G.cascadeOperator c).iterateFrom ∅ k) := by
      simp only [response, Set.mem_setOf_eq] at hi ⊢
      linarith
    exact hi'

/-- **Attainment.** If the cascade at subsidy `s` is full, some critical
candidate `c ≤ s` already has a full cascade: the binding constraints are
among the finitely many values `-gain i X`. -/
theorem exists_candidate_le_of_cascade_eq_univ [Nonempty I] {s : ℚ}
    (hs : G.cascade s ∅ = ⊤) :
    ∃ c ∈ G.candidates, c ≤ s ∧ G.cascade c ∅ = ⊤ := by
  classical
  -- Entry lemma: an agent appearing at stage `k + 1` of the `s`-cascade
  -- either was present at stage `0` (impossible, it is empty) or entered
  -- through the response at some earlier stage, at a binding value `≤ s`.
  have henter : ∀ k, ∀ i ∈ (G.cascadeOperator s).iterateFrom ∅ k,
      ∃ j, i ∈ G.response s ((G.cascadeOperator s).iterateFrom ∅ j) ∧
        - G.gain i ((G.cascadeOperator s).iterateFrom ∅ j) ≤ s := by
    intro k
    induction k with
    | zero => intro i hi; simp [(G.cascadeOperator s).iterateFrom_zero] at hi
    | succ k ih =>
      intro i hi
      rw [(G.cascadeOperator s).iterateFrom_succ, G.cascadeOperator_toFun] at hi
      rcases hi with hi | hi | hi
      · exact absurd hi (Set.notMem_empty i)
      · obtain ⟨j, hj, hjle⟩ := ih i hi
        exact ⟨j, hj, hjle⟩
      · exact ⟨k, hi, by
          simp only [response, Set.mem_setOf_eq] at hi
          linarith⟩
  -- Take `c` to be the max of the candidates not exceeding `s`.
  set V := G.candidates.filter (· ≤ s) with hV
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hi₀ : i₀ ∈ (G.cascadeOperator s).iterateFrom ∅ (Fintype.card I + 1) := by
    rw [← G.cascade_eq_iterateFrom, hs]; exact Set.mem_univ i₀
  obtain ⟨j₀, hj₀, hj₀le⟩ := henter _ i₀ hi₀
  have hVne : V.Nonempty := by
    refine ⟨- G.gain i₀ ((G.cascadeOperator s).iterateFrom ∅ j₀), ?_⟩
    rw [hV, Finset.mem_filter]
    exact ⟨G.neg_gain_mem_candidates i₀ _, hj₀le⟩
  refine ⟨V.max' hVne, Finset.mem_filter.mp (V.max'_mem hVne) |>.1,
    Finset.mem_filter.mp (V.max'_mem hVne) |>.2, ?_⟩
  -- The cascade at `c = V.max'` covers the `s`-cascade stage by stage.
  have hc : ∀ k, ∀ i ∈ G.response s ((G.cascadeOperator s).iterateFrom ∅ k),
      - G.gain i ((G.cascadeOperator s).iterateFrom ∅ k) ≤ V.max' hVne := by
    intro k i hi
    have hmem : - G.gain i ((G.cascadeOperator s).iterateFrom ∅ k) ∈ V := by
      rw [hV, Finset.mem_filter]
      refine ⟨G.neg_gain_mem_candidates i _, ?_⟩
      simp only [response, Set.mem_setOf_eq] at hi
      linarith
    exact Finset.le_max' V _ hmem
  have hsub := G.iterateFrom_subset_of_le hc (Fintype.card I + 1)
  rw [G.cascade_eq_iterateFrom]
  exact Set.eq_univ_of_forall (fun i => hsub (by
    rw [← G.cascade_eq_iterateFrom, hs]; exact Set.mem_univ i))

/-- A tipping point: the least critical candidate whose cascade from the
empty seed is full. -/
def IsTippingPoint (c : ℚ) : Prop :=
  c ∈ G.candidates ∧ G.CascadeFull c ∧
    ∀ c' ∈ G.candidates, G.CascadeFull c' → c ≤ c'

open Classical in
/-- The tipping subsidy, when a full-adoption candidate exists (`0`
otherwise, in which case `IsTippingPoint` fails and nothing below applies). -/
noncomputable def sStar : ℚ :=
  if h : ∃ c, G.IsTippingPoint c then h.choose else 0

theorem sStar_isTippingPoint (h : ∃ c, G.IsTippingPoint c) :
    G.IsTippingPoint G.sStar := by
  rw [sStar, dif_pos h]
  exact h.choose_spec

theorem exists_isTippingPoint_of_cascadeFull [Nonempty I] {s : ℚ}
    (hs : G.CascadeFull s) : ∃ c, G.IsTippingPoint c := by
  classical
  obtain ⟨c₀, hc₀, _, hfull₀⟩ := G.exists_candidate_le_of_cascade_eq_univ hs
  set V := G.candidates.filter (fun c => G.CascadeFull c) with hV
  have hVne : V.Nonempty := ⟨c₀, by
    rw [hV, Finset.mem_filter]; exact ⟨hc₀, hfull₀⟩⟩
  exact ⟨V.min' hVne, by
    have hmem : V.min' hVne ∈ G.candidates ∧ G.CascadeFull (V.min' hVne) :=
      Finset.mem_filter.mp (by rw [← hV]; exact V.min'_mem hVne)
    refine ⟨hmem.1, hmem.2, fun c' hc' hfull' => ?_⟩
    exact Finset.min'_le V c' (by rw [hV, Finset.mem_filter]; exact ⟨hc', hfull'⟩)⟩

/-- **Certificate correctness.** At any subsidy at or above the tipping
point, the cascade from the empty seed is full. -/
theorem cascade_eq_univ_of_sStar_le {s : ℚ} (hc : G.IsTippingPoint G.sStar)
    (hs : G.sStar ≤ s) : G.cascade s ∅ = ⊤ :=
  Set.eq_univ_of_forall (fun i =>
    G.cascade_mono_subsidy hs ∅ (by rw [hc.2.1]; exact Set.mem_univ i))

/-- **Certificate sharpness.** Below the tipping point the cascade from the
empty seed is not full; the surviving cascade configuration itself is the
falsifier witness — a proper response-closed set. -/
theorem cascade_ne_univ_of_lt_sStar [Nonempty I] {s : ℚ}
    (hc : G.IsTippingPoint G.sStar)
    (hs : s < G.sStar) : G.cascade s ∅ ≠ ⊤ ∧
      G.response s (G.cascade s ∅) ⊆ G.cascade s ∅ := by
  refine ⟨fun hfull => ?_, G.cascade_response_subset s ∅⟩
  obtain ⟨c, hcand, hcs, hfullc⟩ := G.exists_candidate_le_of_cascade_eq_univ hfull
  exact absurd (hc.2.2 c hcand hfullc) (by linarith)

/-! ### Non-complementarity falsifier (control)

Without monotonicity of the gain, an adoption response can have **no**
equilibrium at all, so the strategic-complements hypothesis is load-bearing
for everything above. Two agents: agent `0` wants to adopt exactly when
agent `1` has (matching), agent `1` wants to adopt exactly when agent `0`
has not — agent `1`'s gain decreases when agent `0` adopts. At subsidy `0`
no configuration is a fixed point of the response, checked over all four
configurations. -/

/-- The raw adoption response of a (not necessarily monotone) gain. -/
def rawResponse (gain : Fin 2 → Set (Fin 2) → ℚ) (s : ℚ) (X : Set (Fin 2)) :
    Set (Fin 2) := {i | 0 ≤ gain i X + s}

open Classical in
/-- The falsifier gain: agent `0` gains `1` iff agent `1` has adopted
(matching), agent `1` gains `1` iff agent `0` has not adopted. Agent `1`'s
gain *decreases* when agent `0` adopts, violating monotonicity. -/
noncomputable def antiGain (i : Fin 2) (X : Set (Fin 2)) : ℚ :=
  if i = 0 then (if (1 : Fin 2) ∈ X then 1 else -1)
  else (if (0 : Fin 2) ∈ X then -1 else 1)

theorem antiGain_no_equilibrium :
    ∀ X : Set (Fin 2), rawResponse antiGain 0 X ≠ X := by
  classical
  intro X hX
  have hclass : ∀ f : Finset (Fin 2),
      f = ∅ ∨ f = {0} ∨ f = {1} ∨ f = {0, 1} := by decide
  have hXf : X = (X.toFinset : Set (Fin 2)) := (Set.coe_toFinset X).symm
  have hset : X = ∅ ∨ X = {0} ∨ X = {1} ∨ X = Set.univ := by
    rcases hclass X.toFinset with hf | hf | hf | hf
    · left; rw [hXf, hf]; simp
    · right; left; rw [hXf, hf]; simp
    · right; right; left; rw [hXf, hf]; simp
    · right; right; right; rw [hXf, hf]
      ext i; fin_cases i <;> simp
  rcases hset with rfl | rfl | rfl | rfl
  · have h1 : (1 : Fin 2) ∈ rawResponse antiGain 0 (∅ : Set (Fin 2)) := by
      simp [rawResponse, antiGain]
    rw [hX] at h1
    exact (Set.notMem_empty 1) h1
  · have h0 : (0 : Fin 2) ∉ rawResponse antiGain 0 ({0} : Set (Fin 2)) := by
      simp [rawResponse, antiGain]
    rw [hX] at h0
    exact h0 (by simp)
  · have h0 : (0 : Fin 2) ∈ rawResponse antiGain 0 ({1} : Set (Fin 2)) := by
      simp [rawResponse, antiGain]
    rw [hX] at h0
    simp at h0
  · have h1 : (1 : Fin 2) ∉ rawResponse antiGain 0 (Set.univ : Set (Fin 2)) := by
      simp [rawResponse, antiGain]
    rw [hX] at h1
    exact h1 (Set.mem_univ 1)

end AdoptionGame

end MathEconLib.GameTheory
