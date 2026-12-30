/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.HistoryMemory
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

/-!
# Exact online memory for a finite behavior policy

Unlike an unrestricted report of the entire history, an online register must be updated
from its old value and the new action-signal pair. With a free public clock, the correct
quotient at each layer is equality of all residual action-product tables. Only edges
whose action probability is positive constrain the update; every signal is considered
because the implementation must work uniformly over environments.

The minimal register size is the largest number of these classes at a layer. This is a
deterministic-register theorem with possibly randomized action laws. It does not
characterize the optimal randomized register or a fixed plant with impossible signals.

The sequential-machine comparison was inspired by E. F. Moore, *Gedanken-experiments
on sequential machines* (1956),
https://www.cs.cmu.edu/~cdm/resources/Moore1956-gedanken-experiments.pdf,
and the bibliographic lead of Ya. M. Barzdin and B. A. Trakhtenbrot,
*Finite Automata: Behavior and Synthesis* (1970), https://mtas.ipu.ru/library/1013.
We do not claim priority for machine minimization.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability

namespace MathEconLib.DynamicProgramming.HistoryGarbling

variable {A Y : Type*} [Fintype A]

/-- Concatenating two candidate continuations multiplies their action likelihoods. -/
theorem actionProduct_concat (τ : List (A × Y) → FinDist A)
    (h k g : List (A × Y)) :
    actionProduct τ (h ++ k) g =
      actionProduct τ h g * actionProduct τ k (g ++ h) := by
  induction h generalizing g with
  | nil => simp [actionProduct]
  | cons e h ih =>
    simp only [List.cons_append, actionProduct, ih]
    rw [show (g ++ [e]) ++ h = g ++ e :: h by simp]
    ring

/-- Appending a single action and report multiplies the action likelihood by the
probability of that action at the current history. -/
theorem actionProduct_snoc (τ : List (A × Y) → FinDist A) (h g : List (A × Y))
    (a : A) (y : Y) :
    actionProduct τ (h ++ [(a, y)]) g =
      actionProduct τ h g * (τ (g ++ h)).pmf a := by
  rw [actionProduct_concat]
  simp [actionProduct]

private theorem actionProduct_nonneg (τ : List (A × Y) → FinDist A)
    (h g : List (A × Y)) : 0 ≤ actionProduct τ h g := by
  induction h generalizing g with
  | nil => exact zero_le_one
  | cons e h ih => exact mul_nonneg ((τ g).nonneg e.1) (ih _)

/-- A live history uses only positive-probability actions. The signals are not weighted:
a universal implementation must handle every possible fine signal. -/
def Live (τ : List (A × Y) → FinDist A) (h : List (A × Y)) : Prop :=
  0 < actionProduct τ h []

/-- A one-stage extension is live precisely when the prefix and next action are positive. -/
theorem live_snoc_iff (τ : List (A × Y) → FinDist A) (h : List (A × Y))
    (a : A) (y : Y) : Live τ (h ++ [(a, y)]) ↔ Live τ h ∧ 0 < (τ h).pmf a := by
  unfold Live
  rw [actionProduct_snoc, List.nil_append]
  constructor
  · intro hp
    rcases mul_pos_iff.mp hp with hh | hh
    · exact hh
    · exact False.elim (not_lt_of_ge (actionProduct_nonneg τ h []) hh.1)
  · rintro ⟨hh, ha⟩
    exact mul_pos hh ha

/-- Equality of all rooted action products through a horizon is equivalent to agreeing on
the action distribution at each live decision history. -/
theorem rootProducts_iff_agree (τ ψ : List (A × Y) → FinDist A) (N : ℕ) [Nonempty Y] :
    (∀ h, h.length ≤ N → actionProduct τ h [] = actionProduct ψ h []) ↔
      ∀ h, h.length < N → Live τ h → τ h = ψ h := by
  constructor
  · intro hprod h hh hl
    apply FinDist.ext
    intro a
    let y : Y := Classical.choice inferInstance
    have hpre := hprod h hh.le
    have hext := hprod (h ++ [(a, y)]) (by simp; omega)
    simp only [actionProduct_snoc, List.nil_append] at hext
    rw [← hpre] at hext
    exact mul_left_cancel₀ (ne_of_gt hl) hext
  · intro hagree h
    induction h using List.reverseRecOn with
    | nil => intro _; rfl
    | append_singleton h e ih =>
      intro hh
      obtain ⟨a, y⟩ := e
      have hlt : h.length < N := by
        simp only [List.length_append, List.length_singleton] at hh
        omega
      simp only [actionProduct_snoc, List.nil_append]
      rw [← ih hlt.le]
      by_cases hl : Live τ h
      · rw [hagree h hlt hl]
      · have hz : actionProduct τ h [] = 0 :=
          le_antisymm (le_of_not_gt hl) (actionProduct_nonneg τ h [])
        rw [hz, zero_mul, zero_mul]

/-- The residual signature extends the finite continuation table by zero outside its horizon. -/
def residualSignature (τ : List (A × Y) → FinDist A) (N : ℕ)
    (h : List (A × Y)) : List (A × Y) → ℝ :=
  fun k ↦ if k.length ≤ N - h.length then actionProduct τ k h else 0

/-- Equal signatures of equal-length nonterminal histories have the same next-action law. -/
theorem residual_action_eq [Nonempty Y] (τ : List (A × Y) → FinDist A) (N : ℕ)
    (h h' : List (A × Y)) (hlen : h.length = h'.length) (ht : h.length < N)
    (he : residualSignature τ N h = residualSignature τ N h') : τ h = τ h' := by
  apply FinDist.ext
  intro a
  let y : Y := Classical.choice inferInstance
  have hk : ([(a, y)] : List (A × Y)).length ≤ N - h.length := by simp; omega
  have hk' : ([(a, y)] : List (A × Y)).length ≤ N - h'.length := by rwa [← hlen]
  have he' := congrFun he [(a, y)]
  simpa only [residualSignature, if_pos hk, if_pos hk', actionProduct, mul_one] using he'

/-- Equal signatures are successor-congruent on each positive-action edge, for every
possible fine report. Zero-action edges need not preserve future signatures. -/
theorem residual_successor_eq [Nonempty Y] (τ : List (A × Y) → FinDist A) (N : ℕ)
    (h h' : List (A × Y)) (hlen : h.length = h'.length) (ht : h.length < N)
    (he : residualSignature τ N h = residualSignature τ N h') (a : A) (y : Y)
    (ha : 0 < (τ h).pmf a) :
    residualSignature τ N (h ++ [(a, y)]) = residualSignature τ N (h' ++ [(a, y)]) := by
  have hAct := residual_action_eq τ N h h' hlen ht he
  have hnext : (h ++ [(a, y)]).length = (h' ++ [(a, y)]).length := by simp [hlen]
  funext k
  by_cases hk : k.length ≤ N - (h ++ [(a, y)]).length
  · have hk' : k.length ≤ N - (h' ++ [(a, y)]).length := by rwa [← hnext]
    have hkk : ((a, y) :: k).length ≤ N - h.length := by
      simp only [List.length_append, List.length_singleton] at hk
      simp only [List.length_cons]
      omega
    have hkk' : ((a, y) :: k).length ≤ N - h'.length := by rwa [← hlen]
    have hprod := congrFun he ((a, y) :: k)
    simp only [residualSignature, if_pos hkk, if_pos hkk', actionProduct] at hprod
    have hpmf := congrArg (fun p : FinDist A ↦ p.pmf a) hAct
    rw [← hpmf] at hprod
    simp only [residualSignature, if_pos hk, if_pos hk']
    exact mul_left_cancel₀ ha.ne' hprod
  · have hk' : ¬ k.length ≤ N - (h' ++ [(a, y)]).length := by rwa [← hnext]
    simp only [residualSignature, if_neg hk, if_neg hk']

/-- Rooted equality gives equality of the future action-product table at every live prefix. -/
theorem residual_of_rootProducts (τ ψ : List (A × Y) → FinDist A) (N : ℕ)
    (he : ∀ h, h.length ≤ N → actionProduct τ h [] = actionProduct ψ h [])
    (h : List (A × Y)) (hh : h.length ≤ N) (hl : Live τ h)
    (k : List (A × Y)) (hk : k.length ≤ N - h.length) :
    actionProduct τ k h = actionProduct ψ k h := by
  have hpre := he h hh
  have hfull := he (h ++ k) (by simp only [List.length_append]; omega)
  simp only [actionProduct_concat, List.nil_append] at hfull
  rw [← hpre] at hfull
  exact mul_left_cancel₀ (ne_of_gt hl) hfull

section Plant

variable {X : Type*} [Fintype X] [Fintype Y]

private theorem trajectory_factor (row : X → A → FinDist X) (signal : A → X → FinDist Y)
    (τ : List (A × Y) → FinDist A) (g : List (A × Y)) (x : X)
    (t : List (A × (Y × X))) :
    fineTrajectoryMass row signal τ g x t =
      actionProduct τ (observedHistory t) g * stateTrajectoryMass row signal x t := by
  induction t generalizing g x with
  | nil => simp [fineTrajectoryMass, observedHistory, actionProduct, stateTrajectoryMass]
  | cons e t ih =>
    simp only [fineTrajectoryMass, observedHistory, List.map_cons, actionProduct,
      stateTrajectoryMass, ih]
    ring

/-- Equal future action products preserve the future joint law in every environment. -/
theorem trajectory_eq_of_actionProducts (row : X → A → FinDist X)
    (signal : A → X → FinDist Y) (τ ψ : List (A × Y) → FinDist A)
    (h h' : List (A × Y)) (n : ℕ)
    (he : ∀ k, k.length ≤ n → actionProduct τ k h = actionProduct ψ k h')
    (x : X) (t : List (A × (Y × X))) (ht : t.length ≤ n) :
    fineTrajectoryMass row signal τ h x t = fineTrajectoryMass row signal ψ h' x t := by
  rw [trajectory_factor, trajectory_factor]
  rw [he _ (by simpa [observedHistory] using ht)]

end Plant

section FullSupport

variable [Fintype Y]

/-- The one-state plant has a deterministic hidden-state transition. -/
def unitRow (_ : Unit) (_ : A) : FinDist Unit := FinDist.pure ()

private theorem unit_state_mass_pos (signal : A → Unit → FinDist Y)
    (hs : ∀ a y, 0 < (signal a ()).pmf y) (t : List (A × (Y × Unit))) :
    0 < stateTrajectoryMass unitRow signal () t := by
  induction t with
  | nil => exact zero_lt_one
  | cons e t ih =>
    obtain ⟨a, y, u⟩ := e
    cases u
    simp only [stateTrajectoryMass, unitRow, FinDist.pure_pmf_self, one_mul]
    exact mul_pos (hs a y) ih

/-- A single one-state plant whose signal rows have full support detects equality of all
future action products. Therefore the preceding universal sufficiency is sharp. -/
theorem actionProducts_iff_fullSupport_law (signal : A → Unit → FinDist Y)
    (hs : ∀ a y, 0 < (signal a ()).pmf y) (τ ψ : List (A × Y) → FinDist A)
    (h h' : List (A × Y)) (n : ℕ) :
    (∀ k, k.length ≤ n → actionProduct τ k h = actionProduct ψ k h') ↔
      ∀ t : List (A × (Y × Unit)), t.length ≤ n →
        fineTrajectoryMass unitRow signal τ h () t =
          fineTrajectoryMass unitRow signal ψ h' () t := by
  constructor
  · intro he t ht
    exact trajectory_eq_of_actionProducts unitRow signal τ ψ h h' n he () t ht
  · intro hl k hk
    let t : List (A × (Y × Unit)) := k.map fun e ↦ (e.1, (e.2, ()))
    have ht : t.length ≤ n := by simpa [t] using hk
    have hobs : observedHistory t = k := by
      unfold observedHistory t
      rw [List.map_map]
      change k.map (fun e ↦ (e.1, e.2)) = k
      simp
    have he := hl t ht
    rw [trajectory_factor, trajectory_factor, hobs] at he
    exact mul_right_cancel₀ (unit_state_mass_pos signal hs t).ne' he

end FullSupport

section Register

variable {L : Type*}

/-- A clocked deterministic register update. Actions may themselves be randomized. -/
def clockedStep (u : ℕ → L → A → Y → L) (p : ℕ × L) (e : A × Y) : ℕ × L :=
  (p.1 + 1, u p.1 p.2 e.1 e.2)

/-- Register value after a fine action-signal history, starting at a fixed register. -/
def registerAlong (u : ℕ → L → A → Y → L) (l₀ : L) (h : List (A × Y)) : L :=
  (h.foldl (clockedStep u) (0, l₀)).2

private theorem fold_clock (u : ℕ → L → A → Y → L) (l₀ : L) (h : List (A × Y)) :
    (h.foldl (clockedStep u) (0, l₀)).1 = h.length := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton h e ih => simp [List.foldl_append, clockedStep, ih]

/-- Appending an observed pair performs exactly one deterministic register update. -/
theorem registerAlong_snoc (u : ℕ → L → A → Y → L) (l₀ : L) (h : List (A × Y))
    (a : A) (y : Y) :
    registerAlong u l₀ (h ++ [(a, y)]) = u h.length (registerAlong u l₀ h) a y := by
  unfold registerAlong
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, clockedStep, fold_clock]

/-- The ordinary behavior policy realized by a clocked deterministic register. -/
def onlinePolicy (d : ℕ → L → FinDist A) (u : ℕ → L → A → Y → L) (l₀ : L)
    (h : List (A × Y)) : FinDist A :=
  d h.length (registerAlong u l₀ h)

/-- Histories at the same clock value and register give identical continuation products. -/
theorem online_residual (d : ℕ → L → FinDist A) (u : ℕ → L → A → Y → L) (l₀ : L)
    (h h' : List (A × Y)) (hlen : h.length = h'.length)
    (hreg : registerAlong u l₀ h = registerAlong u l₀ h') (k : List (A × Y)) :
    actionProduct (onlinePolicy d u l₀) k h =
      actionProduct (onlinePolicy d u l₀) k h' := by
  induction k generalizing h h' with
  | nil => rfl
  | cons e k ih =>
    obtain ⟨a, y⟩ := e
    have hd : onlinePolicy d u l₀ h = onlinePolicy d u l₀ h' := by
      simp only [onlinePolicy, hlen, hreg]
    have hl : (h ++ [(a, y)]).length = (h' ++ [(a, y)]).length := by simp [hlen]
    have hr : registerAlong u l₀ (h ++ [(a, y)]) =
        registerAlong u l₀ (h' ++ [(a, y)]) := by
      simp only [registerAlong_snoc, hlen, hreg]
    simp only [actionProduct, hd, ih _ _ hl hr]

/-- All live histories sharing a register and clock must belong to the same residual class
if the online controller preserves the rooted action products. -/
theorem register_residual_necessary (τ : List (A × Y) → FinDist A) (N : ℕ)
    (d : ℕ → L → FinDist A) (u : ℕ → L → A → Y → L) (l₀ : L)
    (he : ∀ k, k.length ≤ N →
      actionProduct τ k [] = actionProduct (onlinePolicy d u l₀) k [])
    (h h' : List (A × Y)) (hlen : h.length = h'.length) (hh : h.length ≤ N)
    (hl : Live τ h) (hl' : Live τ h')
    (hreg : registerAlong u l₀ h = registerAlong u l₀ h') :
    residualSignature τ N h = residualSignature τ N h' := by
  funext k
  by_cases hk : k.length ≤ N - h.length
  · have hk' : k.length ≤ N - h'.length := by rwa [← hlen]
    have hh' : h'.length ≤ N := by rwa [← hlen]
    simp only [residualSignature, if_pos hk, if_pos hk']
    exact (residual_of_rootProducts τ _ N he h hh hl k hk).trans
      ((online_residual d u l₀ h h' hlen hreg k).trans
        (residual_of_rootProducts τ _ N he h' hh' hl' k hk').symm)
  · have hk' : ¬ k.length ≤ N - h'.length := by rwa [← hlen]
    simp only [residualSignature, if_neg hk, if_neg hk']

/-- A lower bound on the register alphabet from the residual classes of a fixed live layer. -/
theorem online_layer_card_lower [Fintype L] [DecidableEq (List (A × Y) → ℝ)]
    (τ : List (A × Y) → FinDist A) (N t : ℕ) (ht : t ≤ N)
    (d : ℕ → L → FinDist A) (u : ℕ → L → A → Y → L) (l₀ : L)
    (he : ∀ k, k.length ≤ N →
      actionProduct τ k [] = actionProduct (onlinePolicy d u l₀) k [])
    (H : Finset (List (A × Y))) (hH : ∀ h ∈ H, h.length = t ∧ Live τ h) :
    (H.image (residualSignature τ N)).card ≤ Fintype.card L := by
  classical
  let recover (l : L) : List (A × Y) → ℝ :=
    if hex : ∃ h ∈ H, registerAlong u l₀ h = l then
      residualSignature τ N (Classical.choose hex)
    else fun _ ↦ 0
  have hsub : H.image (residualSignature τ N) ⊆
      (H.image (registerAlong u l₀)).image recover := by
    intro q hq
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hq
    let l := registerAlong u l₀ h
    have hex : ∃ g ∈ H, registerAlong u l₀ g = l := ⟨h, hh, rfl⟩
    have hc := Classical.choose_spec hex
    have h1 := hH (Classical.choose hex) hc.1
    have h2 := hH h hh
    have hs := register_residual_necessary τ N d u l₀ he (Classical.choose hex) h
      (h1.1.trans h2.1.symm) (by rwa [h1.1]) h1.2 h2.2 hc.2
    refine Finset.mem_image.mpr ⟨l, Finset.mem_image.mpr ⟨h, hh, rfl⟩, ?_⟩
    simpa only [recover, dite_eq_left hex] using hs
  calc (H.image (residualSignature τ N)).card ≤
      ((H.image (registerAlong u l₀)).image recover).card := Finset.card_le_card hsub
    _ ≤ (H.image (registerAlong u l₀)).card := Finset.card_image_le
    _ ≤ Fintype.card L := Finset.card_le_univ _

end Register
/-! ### Constructing the sharp clocked register -/

/-- A finite layer presentation is exact if each layer contains precisely its live histories
through the horizon. Layers after the horizon are empty. -/
def ExactLayers (τ : List (A × Y) → FinDist A) (N : ℕ)
    (H : ℕ → Finset (List (A × Y))) : Prop :=
  ∀ t h, h ∈ H t ↔ h.length = t ∧ t ≤ N ∧ Live τ h

/-- The largest residual-class count among the live time layers. -/
def maxLayerCard [DecidableEq (List (A × Y) → ℝ)] (τ : List (A × Y) → FinDist A)
    (N : ℕ) (H : ℕ → Finset (List (A × Y))) : ℕ :=
  (Finset.range (N + 1)).sup fun t ↦ ((H t).image (residualSignature τ N)).card

/-- Every faithful online controller has at least the maximum layer class count. -/
theorem online_maxLayer_lower {L : Type*} [Fintype L]
    [DecidableEq (List (A × Y) → ℝ)] (τ : List (A × Y) → FinDist A)
    (N : ℕ) (H : ℕ → Finset (List (A × Y))) (hH : ExactLayers τ N H)
    (d : ℕ → L → FinDist A) (u : ℕ → L → A → Y → L) (l₀ : L)
    (he : ∀ k, k.length ≤ N →
      actionProduct τ k [] = actionProduct (onlinePolicy d u l₀) k []) :
    maxLayerCard τ N H ≤ Fintype.card L := by
  unfold maxLayerCard
  apply Finset.sup_le
  intro t ht
  have ht' : t ≤ N := by
    have h := Finset.mem_range.mp ht
    omega
  exact online_layer_card_lower τ N t ht' d u l₀ he (H t) fun h hh ↦
    ⟨((hH t h).mp hh).1, ((hH t h).mp hh).2.2⟩

/-- If the register can hold every layer's residual classes, an online realization exists.
The decoder remains feasible at every label, including labels and updates never visited. -/
theorem online_attains_bound [Nonempty Y] [DecidableEq (List (A × Y) → ℝ)]
    (τ : List (A × Y) → FinDist A) (N : ℕ) (H : ℕ → Finset (List (A × Y)))
    (hH : ExactLayers τ N H) (M : ℕ) (hM : 0 < M)
    (hcard : ∀ t, ((H t).image (residualSignature τ N)).card ≤ M)
    (menu : Finset A) (hτ : ∀ h a, a ∉ menu → (τ h).pmf a = 0) :
    ∃ l₀ : Fin M, ∃ d : ℕ → Fin M → FinDist A, ∃ u : ℕ → Fin M → A → Y → Fin M,
      (∀ t l a, a ∉ menu → (d t l).pmf a = 0) ∧
      ∀ h, h.length ≤ N →
        actionProduct τ h [] = actionProduct (onlinePolicy d u l₀) h [] := by
  classical
  let enc (t : ℕ) : ↥((H t).image (residualSignature τ N)) ↪ Fin M :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by
      simpa only [Fintype.card_coe] using hcard t))
  let code (t : ℕ) (h : List (A × Y)) : Fin M :=
    if hh : h ∈ H t then
      enc t ⟨residualSignature τ N h, Finset.mem_image.mpr ⟨h, hh, rfl⟩⟩
    else ⟨0, hM⟩
  have code_iff (t : ℕ) (h h' : List (A × Y)) (hh : h ∈ H t) (hh' : h' ∈ H t) :
      code t h = code t h' ↔ residualSignature τ N h = residualSignature τ N h' := by
    simp only [code, dite_eq_left hh, dite_eq_left hh']
    constructor
    · intro he
      exact congrArg Subtype.val ((enc t).injective he)
    · intro he
      exact congrArg (enc t) (Subtype.ext he)
  let rep (t : ℕ) (l : Fin M) : List (A × Y) :=
    if hex : ∃ h ∈ H t, code t h = l then Classical.choose hex else []
  have rep_mem (t : ℕ) (h : List (A × Y)) (hh : h ∈ H t) :
      rep t (code t h) ∈ H t := by
    have hex : ∃ g ∈ H t, code t g = code t h := ⟨h, hh, rfl⟩
    simpa only [rep, dite_eq_left hex] using (Classical.choose_spec hex).1
  have rep_sig (t : ℕ) (h : List (A × Y)) (hh : h ∈ H t) :
      residualSignature τ N (rep t (code t h)) = residualSignature τ N h := by
    have hex : ∃ g ∈ H t, code t g = code t h := ⟨h, hh, rfl⟩
    apply (code_iff t _ h (rep_mem t h hh) hh).mp
    simpa only [rep, dite_eq_left hex] using (Classical.choose_spec hex).2
  let d (t : ℕ) (l : Fin M) : FinDist A := τ (rep t l)
  let u (t : ℕ) (l : Fin M) (a : A) (y : Y) : Fin M :=
    code (t + 1) (rep t l ++ [(a, y)])
  let l₀ : Fin M := code 0 []
  have hregister (h : List (A × Y)) (hN : h.length ≤ N) (hl : Live τ h) :
      registerAlong u l₀ h = code h.length h := by
    induction h using List.reverseRecOn with
    | nil => rfl
    | append_singleton h e ih =>
      obtain ⟨a, y⟩ := e
      have hlt : h.length < N := by
        simp only [List.length_append, List.length_singleton] at hN
        omega
      have hp := (live_snoc_iff τ h a y).mp hl
      have hh : h ∈ H h.length := (hH _ _).mpr ⟨rfl, hlt.le, hp.1⟩
      let g := rep h.length (code h.length h)
      have hg : g ∈ H h.length := rep_mem _ _ hh
      have hglen := ((hH _ _).mp hg).1
      have hgsig : residualSignature τ N g = residualSignature τ N h := rep_sig _ _ hh
      have hglt : g.length < N := by rwa [hglen]
      have hact : τ g = τ h := residual_action_eq τ N g h hglen hglt hgsig
      have hga : 0 < (τ g).pmf a := by rwa [hact]
      have hgLive := (live_snoc_iff τ g a y).mpr ⟨((hH _ _).mp hg).2.2, hga⟩
      have hgNext : g ++ [(a, y)] ∈ H (h.length + 1) :=
        (hH _ _).mpr ⟨by simp [hglen], hlt, hgLive⟩
      have hhNext : h ++ [(a, y)] ∈ H (h.length + 1) :=
        (hH _ _).mpr ⟨by simp, hlt, hl⟩
      have hsNext := residual_successor_eq τ N g h hglen hglt hgsig a y hga
      rw [registerAlong_snoc, ih hlt.le hp.1]
      change code (h.length + 1) (g ++ [(a, y)]) =
        code (h ++ [(a, y)]).length (h ++ [(a, y)])
      simp only [List.length_append, List.length_singleton]
      exact (code_iff _ _ _ hgNext hhNext).mpr hsNext
  refine ⟨l₀, d, u, (fun t l a ha ↦ hτ (rep t l) a ha), ?_⟩
  apply (rootProducts_iff_agree τ _ N).mpr
  intro h ht hl
  have hh : h ∈ H h.length := (hH _ _).mpr ⟨rfl, ht.le, hl⟩
  have hg := (hH _ _).mp (rep_mem _ _ hh)
  have hs := rep_sig _ _ hh
  have ha := residual_action_eq τ N _ h hg.1 (by rwa [hg.1]) hs
  change τ h = τ (rep h.length (registerAlong u l₀ h))
  rw [hregister h ht.le hl]
  exact ha.symm

/-- The maximum of the finite layer counts is attainable, hence is the exact register budget. -/
theorem online_maxLayer_attained [Nonempty Y] [DecidableEq (List (A × Y) → ℝ)]
    (τ : List (A × Y) → FinDist A) (N : ℕ) (H : ℕ → Finset (List (A × Y)))
    (hH : ExactLayers τ N H) (menu : Finset A)
    (hτ : ∀ h a, a ∉ menu → (τ h).pmf a = 0) :
    ∃ l₀ : Fin (maxLayerCard τ N H),
      ∃ d : ℕ → Fin (maxLayerCard τ N H) → FinDist A,
      ∃ u : ℕ → Fin (maxLayerCard τ N H) → A → Y → Fin (maxLayerCard τ N H),
      (∀ t l a, a ∉ menu → (d t l).pmf a = 0) ∧
      ∀ h, h.length ≤ N →
        actionProduct τ h [] = actionProduct (onlinePolicy d u l₀) h [] := by
  have hcards (t : ℕ) : ((H t).image (residualSignature τ N)).card ≤
      maxLayerCard τ N H := by
    by_cases ht : t ≤ N
    · exact Finset.le_sup (f := fun i ↦ ((H i).image (residualSignature τ N)).card)
        (Finset.mem_range.mpr (by omega))
    · have hempty : H t = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro h hh
        exact ht ((hH t h).mp hh).2.1
      simp [hempty]
  have h0 : ([] : List (A × Y)) ∈ H 0 :=
    (hH 0 []).mpr ⟨rfl, Nat.zero_le _, zero_lt_one⟩
  have hpos : 0 < ((H 0).image (residualSignature τ N)).card :=
    Finset.card_pos.mpr ⟨_, Finset.mem_image.mpr ⟨[], h0, rfl⟩⟩
  exact online_attains_bound τ N H hH _ (hpos.trans_le (hcards 0)) hcards menu hτ

/-! ### Reading and replaying bits -/

/-- The read phase presents every input bit after taking action zero. -/
def readHistory {n : ℕ} (w : Fin n → Bool) : List (Bool × Option Bool) :=
  List.ofFn fun i ↦ (false, some (w i))

/-- A deterministic decoder plays back actions while the fine report stays blank. -/
def replayOutput {L : Type*} (d : ℕ → L → Bool)
    (u : ℕ → L → Bool → Option Bool → L) : ℕ → L → ℕ → List Bool
  | _, _, 0 => []
  | t, l, n + 1 =>
    let a := d t l
    a :: replayOutput d u (t + 1) (u t l a none) n

/-- Reading n bits and replaying them in order through blank reports forces at least
2^n switch-register values. The decoder has only two possible actions and a free clock. -/
theorem read_replay_register_lower {L : Type*} [Fintype L] (d : ℕ → L → Bool)
    (u : ℕ → L → Bool → Option Bool → L) (l₀ : L) (n : ℕ)
    (correct : ∀ w : Fin n → Bool,
      replayOutput d u n (registerAlong u l₀ (readHistory w)) n = List.ofFn w) :
    2 ^ n ≤ Fintype.card L := by
  have hinj : Function.Injective (fun w : Fin n → Bool ↦
      registerAlong u l₀ (readHistory w)) := by
    intro w v he
    apply List.ofFn_injective
    rw [← correct w, ← correct v, he]
  have hc := Fintype.card_le_of_injective _ hinj
  simpa [Fintype.card_pi_const, Fintype.card_bool] using hc

end MathEconLib.DynamicProgramming.HistoryGarbling
