/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.HistoryGarbling
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Exact policy-memory quotients

For a fixed ordinary behavior policy, a memory label can replace a history exactly when
the action distributions agree across the reachable part of every label fibre. Reachability
is relative to the given horizon and the union of all permitted initial hidden states.
The law compared records each hidden state, action and fine observation, not just rewards.

A single decoder depending only on the memory label needs as many labels on reachable
histories as there are distinct action distributions there. For the finite-cardinality
characterization, we use the finite set of reachable histories explicitly. If that set is
empty, one label with a feasible fallback suffices for a total report. The result does not
require the label to be updatable online from its old value and a new action-observation
pair; that stronger requirement calls for successor congruence.

The classical background is H. W. Kuhn, *Extensive Games and the Problem of Information*
(1953), https://doi.org/10.1515/9781400881970-012, and N. N. Vorob'ev's
strategy reduction paper (1957), https://www.mathnet.ru/rus/dan22257.
We prove a specific finite trajectory-law criterion for a fixed policy; neither paper's
general game-theoretic theorem is asserted here.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability

namespace MathEconLib.DynamicProgramming.HistoryGarbling

variable {X A Y : Type*} [Fintype X] [Fintype A] [Fintype Y]

/-- The hidden state at the end of a specified trajectory. -/
def terminalState : X → List (A × (Y × X)) → X
  | x, [] => x
  | _, e :: t => terminalState e.2.2 t

private theorem fineTrajectoryMass_nonneg (row : X → A → FinDist X)
    (signal : A → X → FinDist Y) (τ : List (A × Y) → FinDist A)
    (h : List (A × Y)) (x : X) (t : List (A × (Y × X))) :
    0 ≤ fineTrajectoryMass row signal τ h x t := by
  induction t generalizing h x with
  | nil => exact zero_le_one
  | cons e t ih =>
    rw [fineTrajectoryMass]
    exact mul_nonneg (mul_nonneg (mul_nonneg ((τ h).nonneg e.1)
      ((row x e.1).nonneg e.2.2)) ((signal e.1 e.2.2).nonneg e.2.1)) (ih _ _)

/-- Appending a realized stage multiplies the previous trajectory mass by the ordinary
action probability, hidden-state transition probability and fine signal probability. -/
theorem fineTrajectoryMass_snoc (row : X → A → FinDist X)
    (signal : A → X → FinDist Y) (τ : List (A × Y) → FinDist A)
    (h : List (A × Y)) (x : X) (t : List (A × (Y × X))) (e : A × (Y × X)) :
    fineTrajectoryMass row signal τ h x (t ++ [e]) =
      fineTrajectoryMass row signal τ h x t *
        ((τ (h ++ observedHistory t)).pmf e.1 *
          (row (terminalState x t) e.1).pmf e.2.2 *
          (signal e.1 e.2.2).pmf e.2.1) := by
  induction t generalizing h x with
  | nil => simp [fineTrajectoryMass, observedHistory, terminalState]
  | cons b t ih =>
    simp only [List.cons_append, fineTrajectoryMass, observedHistory, List.map_cons,
      terminalState, ih, List.append_assoc, List.singleton_append]
    ring

/-- A history at which another action will be selected before horizon `N`, attainable
with positive probability under at least one permitted initial hidden state. -/
def Reachable (row : X → A → FinDist X) (signal : A → X → FinDist Y)
    (initial : Set X) (N : ℕ) (τ : List (A × Y) → FinDist A) (h : List (A × Y)) : Prop :=
  h.length < N ∧ ∃ x ∈ initial, ∃ t : List (A × (Y × X)),
    observedHistory t = h ∧ 0 < fineTrajectoryMass row signal τ [] x t

/-- Equality of the entire finite trajectory law at all permitted initial hidden states
and every prefix through the horizon. -/
def SameLaw (row : X → A → FinDist X) (signal : A → X → FinDist Y)
    (initial : Set X) (N : ℕ) (τ ψ : List (A × Y) → FinDist A) : Prop :=
  ∀ x ∈ initial, ∀ t : List (A × (Y × X)), t.length ≤ N →
    fineTrajectoryMass row signal τ [] x t = fineTrajectoryMass row signal ψ [] x t

/-- The exact joint trajectory law determines precisely the action distributions on
reachable histories; decisions on null histories are immaterial. -/
theorem sameLaw_iff_agree (row : X → A → FinDist X) (signal : A → X → FinDist Y)
    (initial : Set X) (N : ℕ) (τ ψ : List (A × Y) → FinDist A) :
    SameLaw row signal initial N τ ψ ↔
      ∀ h, Reachable row signal initial N τ h → τ h = ψ h := by
  constructor
  · intro hlaw h hh
    rcases hh with ⟨hlen, x, hx, t, ht, hm⟩
    have htn : t.length < N := by
      rw [← ht] at hlen
      simpa [observedHistory] using hlen
    apply FinDist.ext
    intro a
    obtain ⟨x', hx'⟩ := (row (terminalState x t) a).exists_pmf_pos
    obtain ⟨y, hy⟩ := (signal a x').exists_pmf_pos
    have hpre := hlaw x hx t htn.le
    have hext := hlaw x hx (t ++ [(a, (y, x'))]) (by
      simp only [List.length_append, List.length_singleton]
      omega)
    simp only [fineTrajectoryMass_snoc, List.nil_append, ht] at hext
    rw [← hpre] at hext
    have h₁ := mul_left_cancel₀ hm.ne' hext
    have h₂ := mul_right_cancel₀ hy.ne' h₁
    exact mul_right_cancel₀ hx'.ne' h₂
  · intro hagree x hx t
    induction t using List.reverseRecOn with
    | nil => intro _; rfl
    | append_singleton t e ih =>
      intro hlen
      have hlt : t.length < N := by
        simp only [List.length_append, List.length_singleton] at hlen
        omega
      have hpre := ih hlt.le
      simp only [fineTrajectoryMass_snoc, List.nil_append]
      rw [← hpre]
      by_cases hp : 0 < fineTrajectoryMass row signal τ [] x t
      · have hr : Reachable row signal initial N τ (observedHistory t) :=
          ⟨by simpa [observedHistory] using hlt, x, hx, t, rfl, hp⟩
        rw [hagree _ hr]
      · have hz : fineTrajectoryMass row signal τ [] x t = 0 :=
          le_antisymm (le_of_not_gt hp) (fineTrajectoryMass_nonneg row signal τ [] x t)
        rw [hz, zero_mul, zero_mul]

/-- A memory-only decoder exists exactly when the fixed action law is constant on each
reachable fibre. Null fibres get a common feasible fallback action. -/
theorem exists_memory_decoder_iff {L : Type*}
    (row : X → A → FinDist X) (signal : A → X → FinDist Y)
    (initial : Set X) (N : ℕ) (τ : List (A × Y) → FinDist A)
    (r : List (A × Y) → L) (menu : Finset A) (fallback : A) (hf : fallback ∈ menu)
    (hτ : ∀ h a, a ∉ menu → (τ h).pmf a = 0) :
    (∃ d : L → FinDist A, (∀ l a, a ∉ menu → (d l).pmf a = 0) ∧
      SameLaw row signal initial N τ (fun h ↦ d (r h))) ↔
      ∀ h h', Reachable row signal initial N τ h →
        Reachable row signal initial N τ h' → r h = r h' → τ h = τ h' := by
  classical
  constructor
  · rintro ⟨d, _, hlaw⟩ h h' hh hh' he
    have ha := (sameLaw_iff_agree row signal initial N τ (fun g ↦ d (r g))).mp hlaw
    exact (ha h hh).trans ((congrArg d he).trans (ha h' hh').symm)
  · intro hc
    let d (l : L) : FinDist A :=
      if hex : ∃ h, Reachable row signal initial N τ h ∧ r h = l then
        τ (Classical.choose hex)
      else FinDist.pure fallback
    refine ⟨d, ?_, (sameLaw_iff_agree row signal initial N τ (fun h ↦ d (r h))).mpr ?_⟩
    · intro l a ha
      dsimp only [d]
      split
      · exact hτ _ _ ha
      · exact FinDist.pure_pmf_of_ne fun he ↦ ha (he ▸ hf)
    · intro h hh
      have hex : ∃ h', Reachable row signal initial N τ h' ∧ r h' = r h := ⟨h, hh, rfl⟩
      change τ h = d (r h)
      simp only [d, dif_pos hex]
      exact hc h (Classical.choose hex) hh (Classical.choose_spec hex).1
        (Classical.choose_spec hex).2.symm

/-- Any single memory decoder preserving the trajectory law needs at least as many labels
as distinct reachable action distributions. The finset may be any subset of reachable histories. -/
theorem memory_card_lower {L : Type*} [Fintype L] [DecidableEq (FinDist A)]
    (row : X → A → FinDist X) (signal : A → X → FinDist Y)
    (initial : Set X) (N : ℕ) (τ : List (A × Y) → FinDist A)
    (r : List (A × Y) → L) (d : L → FinDist A)
    (H : Finset (List (A × Y)))
    (hH : ∀ h ∈ H, Reachable row signal initial N τ h)
    (hlaw : SameLaw row signal initial N τ (fun h ↦ d (r h))) :
    (H.image τ).card ≤ Fintype.card L := by
  classical
  have ha := (sameLaw_iff_agree row signal initial N τ (fun g ↦ d (r g))).mp hlaw
  have hsub : H.image τ ⊆ (H.image r).image d := by
    intro q hq
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_image.mpr ⟨r h, Finset.mem_image.mpr ⟨h, hh, rfl⟩,
      (ha h (hH h hh)).symm⟩
  calc (H.image τ).card ≤ ((H.image r).image d).card := Finset.card_le_card hsub
    _ ≤ (H.image r).card := Finset.card_image_le
    _ ≤ Fintype.card L := Finset.card_le_univ _

/-- The lower bound is attained using the distinct action distributions themselves as
labels, when `H` is the nonempty finite set of reachable histories. No online update
constraint or free external clock is imposed. -/
theorem exists_minimal_memory [DecidableEq (FinDist A)]
    (row : X → A → FinDist X) (signal : A → X → FinDist Y)
    (initial : Set X) (N : ℕ) (τ : List (A × Y) → FinDist A)
    (H : Finset (List (A × Y))) (hH : ∀ h, Reachable row signal initial N τ h ↔ h ∈ H)
    (hNe : H.Nonempty) (menu : Finset A) (hτ : ∀ h a, a ∉ menu → (τ h).pmf a = 0) :
    ∃ r : List (A × Y) → (H.image τ), ∃ d : (H.image τ) → FinDist A,
      (∀ l a, a ∉ menu → (d l).pmf a = 0) ∧
      SameLaw row signal initial N τ (fun h ↦ d (r h)) := by
  classical
  let label (h : List (A × Y)) : H.image τ :=
    if hh : h ∈ H then ⟨τ h, Finset.mem_image.mpr ⟨h, hh, rfl⟩⟩
    else ⟨τ (Classical.choose hNe),
      Finset.mem_image.mpr ⟨Classical.choose hNe, Classical.choose_spec hNe, rfl⟩⟩
  refine ⟨label, Subtype.val, ?_, (sameLaw_iff_agree row signal initial N τ _).mpr ?_⟩
  · intro l a ha
    obtain ⟨h, _, he⟩ := Finset.mem_image.mp l.property
    rw [← he]
    exact hτ h a ha
  · intro h hh
    have hm := (hH h).mp hh
    simp only [label, dif_pos hm]

/-! ### Forgetting the first action can destroy correlation -/

namespace ForgottenAction

/-- A static hidden state; the fine report has no variation. -/
def row (_ : Unit) (_ : Bool) : FinDist Unit := FinDist.pure ()

/-- The fine report is constant. -/
def signal (_ : Bool) (_ : Unit) : FinDist Unit := FinDist.pure ()

/-- Flip a fair coin initially, then repeat the first action. -/
def policy : List (Bool × Unit) → FinDist Bool
  | [] => FinDist.uniform
  | e :: _ => FinDist.pure e.1

private theorem first_reachable (a : Bool) :
    Reachable row signal Set.univ 2 policy [(a, ())] := by
  refine ⟨by decide, (), Set.mem_univ _, [(a, ((), ()))], rfl, ?_⟩
  norm_num [fineTrajectoryMass, policy, row, signal, FinDist.uniform_pmf,
    FinDist.pure_pmf, Fintype.card_bool]

/-- A single memory label cannot preserve the two-step correlated action law of the
remembered-coin policy. The fine report itself is uninformative. -/
theorem forgetting_first_action_impossible :
    ¬ ∃ d : Unit → FinDist Bool, SameLaw row signal Set.univ 2 policy (fun _ ↦ d ()) := by
  rintro ⟨d, hlaw⟩
  have ha := (sameLaw_iff_agree row signal Set.univ 2 policy (fun _ ↦ d ())).mp hlaw
  have he : policy [(false, ())] = policy [(true, ())] :=
    (ha _ (first_reachable false)).trans (ha _ (first_reachable true)).symm
  have h := congrArg (fun p : FinDist Bool ↦ p.pmf false) he
  simp [policy, FinDist.pure_pmf] at h

end ForgottenAction

end MathEconLib.DynamicProgramming.HistoryGarbling
