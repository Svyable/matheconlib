/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (with AI assistance)
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.EquivFin

/-!
# Observation deletion and strict revealed-preference cycles

Take R to be direct revealed preference and S to be the strictly cheaper relation.
As in `RevealedPreference.GraphGARP`, a violation is an R-walk followed by a
strict return edge. We allow repeated vertices. Deletion removes all incident
edges before computing reachability. No bound on walk length is needed.
-/

@[expose] public section

namespace MathEconLib.Examples.CycleRepair

open Finset Relation

variable {T : Type*} [DecidableEq T]

/-- A directed walk carrying its exact support, including both endpoints. -/
inductive Walk (R : T → T → Prop) (s : T) : T → Finset T → Prop
  | start : Walk R s s {s}
  | step {u v : T} {A : Finset T} : Walk R s u A → R u v → Walk R s v (insert v A)

/-- GARP on the retained subtype. The paths themselves must stay inside it. -/
def Repairs (R S : T → T → Prop) (D : Finset T) : Prop :=
  ∀ a b : {i // i ∉ D}, ReflTransGen (fun x y ↦ R x.val y.val) a b → ¬ S b.val a.val

/-- Every weak walk closed by a strict edge visits a discarded observation. -/
def Hits (R S : T → T → Prop) (D : Finset T) : Prop :=
  ∀ a b A, Walk R a b A → S b a → ∃ i ∈ A, i ∈ D

variable {R S : T → T → Prop} {D : Finset T}

private theorem lift_walk {s t : T} {A : Finset T} (h : Walk R s t A)
    (hd : ∀ i ∈ A, i ∉ D) :
    ∃ (hs : s ∉ D) (ht : t ∉ D), ReflTransGen
      (fun x y : {i // i ∉ D} ↦ R x.val y.val) ⟨s, hs⟩ ⟨t, ht⟩ := by
  induction h with
  | start =>
    have hs := hd s (mem_singleton_self _)
    exact ⟨hs, hs, .refl⟩
  | @step u v A _ huv ih =>
    obtain ⟨hs, _, hp⟩ := ih fun i hi ↦ hd i (mem_insert_of_mem hi)
    exact ⟨hs, hd v (mem_insert_self _ _), hp.tail huv⟩

private theorem trace_walk {a b : {i // i ∉ D}}
    (h : ReflTransGen (fun x y ↦ R x.val y.val) a b) :
    ∃ A, Walk R a.val b.val A ∧ ∀ i ∈ A, i ∉ D := by
  induction h with
  | refl =>
    exact ⟨{a.val}, .start, fun i hi ↦ (mem_singleton.mp hi).symm ▸ a.property⟩
  | @tail u v _ huv ih =>
    obtain ⟨A, hw, hd⟩ := ih
    refine ⟨insert v.val A, hw.step huv, ?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact v.property
    · exact hd i hi

/-- The same deletion sets solve both problems, so arbitrary deletion costs work. -/
theorem repairs_iff_hits : Repairs R S D ↔ Hits R S D := by
  constructor
  · intro h a b A hw hs
    by_contra hmiss
    obtain ⟨ha, hb, hp⟩ := lift_walk (D := D) hw
      (fun i hi hD ↦ hmiss ⟨i, hi, hD⟩)
    exact h ⟨a, ha⟩ ⟨b, hb⟩ hp hs
  · intro h a b hp hs
    obtain ⟨A, hw, hd⟩ := trace_walk hp
    obtain ⟨i, hi, hit⟩ := h _ _ _ hw hs
    exact hd i hi hit

variable [Finite T]

/-- Both minima exist, coincide and have a common optimizing deletion set.
Taking cost = Finset.card counts discarded observations. -/
theorem common_minimum (R S : T → T → Prop) (cost : Finset T → ℕ) :
    ∃ D, Repairs R S D ∧ Hits R S D ∧
      (∀ E, Repairs R S E → cost D ≤ cost E) ∧
      (∀ E, Hits R S E → cost D ≤ cost E) := by
  classical
  let _ := Fintype.ofFinite T
  let good := univ.filter (Repairs R S)
  have hall : Repairs R S univ := fun a ↦ (a.property (mem_univ _)).elim
  have hne : good.Nonempty := ⟨univ, mem_filter.mpr ⟨mem_univ _, hall⟩⟩
  obtain ⟨D, hD, hmin⟩ := exists_min_image good cost hne
  have hd := (mem_filter.mp hD).2
  have low : ∀ E, Repairs R S E → cost D ≤ cost E :=
    fun E he ↦ hmin E (mem_filter.mpr ⟨mem_univ _, he⟩)
  exact ⟨D, hd, repairs_iff_hits.mp hd, low, fun E h ↦ low E (repairs_iff_hits.mpr h)⟩

end MathEconLib.Examples.CycleRepair
