/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.Decision.Recovery.OrderedDesign
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum

/-!
# Sequential purchase of observations

The public state can be the entire history or a sufficient statistic. The
planner can stop at every node. A fixed schedule still gets to decode all
answers at the end. Reports have arbitrary finite conditional distributions.
-/

@[expose] public section
open MathEconLib.Probability Finset
namespace Recovery.Acquisition

variable {X J Y A : Type}

/-- A stop action, or a purchase and one child per answer. -/
def Plan (J Y A : Type) : ℕ → Type
  | 0 => A
  | n+1 => A ⊕ (J × (Y → Plan J Y A n))

/-- A predetermined acquisition order and length. -/
def Script (J : Type) : ℕ → Type
  | 0 => Unit
  | n+1 => Option (J × Script J n)

instance planFinite [Finite A] [Finite J] [Finite Y] (n : ℕ) : Finite (Plan J Y A n) := by
  induction n with
  | zero => exact inferInstanceAs (Finite A)
  | succ n ih =>
    classical
    let := Fintype.ofFinite A
    let := Fintype.ofFinite J
    let := Fintype.ofFinite Y
    let := Fintype.ofFinite (Plan J Y A n)
    exact Finite.of_fintype (A ⊕ (J × (Y → Plan J Y A n)))

instance scriptFinite [Finite J] (n : ℕ) : Finite (Script J n) := by
  induction n with
  | zero => exact inferInstanceAs (Finite Unit)
  | succ n ih => exact inferInstanceAs (Finite (Option (J × Script J n)))

def quit (J Y : Type) (a : A) : (n : ℕ) → Plan J Y A n
  | 0 => a
  | _+1 => Sum.inl a

def empty (J : Type) : (n : ℕ) → Script J n
  | 0 => ()
  | _+1 => none

instance planNonempty [Nonempty A] (n : ℕ) : Nonempty (Plan J Y A n) :=
  ⟨quit J Y (Classical.arbitrary A) n⟩

instance scriptNonempty (n : ℕ) : Nonempty (Script J n) := ⟨empty J n⟩

/-- The schedule restricts purchases only. Different leaves can choose different actions. -/
def Follows : (n : ℕ) → Plan J Y A n → Script J n → Prop
  | 0, _, _ => True
  | n+1, t, s =>
    match (t : A ⊕ (J × (Y → Plan J Y A n))), (s : Option (J × Script J n)) with
    | .inl _, none => True
    | .inr (j,k), some (i,r) => j = i ∧ ∀ y, Follows n (k y) r
    | _, _ => False

variable [Fintype Y]

/-- Conditional experiment law and price. X contains only observed information. -/
structure Market (X J Y : Type) [Fintype Y] where
  fee : X → J → ℝ
  law : X → J → FinDist Y
  step : X → J → Y → X

variable (M : Market X J Y) (u : X → A → ℝ)

noncomputable def run : (n : ℕ) → X → Plan J Y A n → ℝ
  | 0, x, a => u x a
  | n+1, x, t =>
    match (t : A ⊕ (J × (Y → Plan J Y A n))) with
    | .inl a => u x a
    | .inr (j,k) => M.fee x j + (M.law x j).expect (fun y => run n (M.step x j y) (k y))

/-- Select an attaining index in a finite menu. -/
noncomputable def arg {D : Type} [Finite D] [Nonempty D] (f : D → ℝ) : D := by
  let := Fintype.ofFinite D
  exact Classical.choose (univ.exists_min_image f univ_nonempty)

theorem arg_le {D : Type} [Finite D] [Nonempty D] (f : D → ℝ) (d : D) :
    f (arg f) ≤ f d := by
  let := Fintype.ofFinite D
  exact (Classical.choose_spec (univ.exists_min_image f univ_nonempty)).2 d (mem_univ _)

variable [Finite A] [Nonempty A]

noncomputable def stop (x : X) := u x (arg (u x))

noncomputable def probe (v : X → ℝ) (x : X) (j : J) :=
  M.fee x j + (M.law x j).expect (fun y => v (M.step x j y))

noncomputable def menu (v : X → ℝ) (x : X) : Option J → ℝ
  | none => stop u x
  | some j => probe M v x j

variable [Finite J]

noncomputable def value : ℕ → X → ℝ
  | 0 => stop u
  | n+1 => fun x => menu M u (value n) x (arg (menu M u (value n) x))

theorem stop_bound (n : ℕ) (x : X) : value M u n x ≤ stop u x := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact arg_le (menu M u (value M u n) x) none

theorem probe_bound (n : ℕ) (x : X) (j : J) :
    value M u (n+1) x ≤ probe M (value M u n) x j :=
  arg_le (menu M u (value M u n) x) (some j)

/-- Compare the fee to the value of the entire remaining option, including
later purchases. A tie permits stopping. -/
theorem stop_iff (n : ℕ) (x : X) :
    value M u (n+1) x = stop u x ↔
    ∀ j, stop u x - (M.law x j).expect (fun y => value M u n (M.step x j y)) ≤ M.fee x j := by
  constructor
  · intro h j
    rw [sub_le_iff_le_add, ← h]
    exact probe_bound M u n x j
  · intro h
    apply le_antisymm (stop_bound M u _ _)
    change stop u x ≤ menu M u (value M u n) x _
    cases arg (menu M u (value M u n) x) with
    | none => exact le_rfl
    | some j => exact sub_le_iff_le_add.mp (h j)

theorem lower (n : ℕ) (x : X) (t : Plan J Y A n) :
    value M u n x ≤ run M u n x t := by
  induction n generalizing x with
  | zero => exact arg_le (u x) t
  | succ n ih =>
    change A ⊕ (J × (Y → Plan J Y A n)) at t
    rcases t with a | ⟨j,k⟩
    · exact (stop_bound M u (n+1) x).trans (arg_le (u x) a)
    · exact (probe_bound M u n x j).trans (add_le_add le_rfl
        ((M.law x j).expect_mono _ _ fun y => ih _ (k y)))

/-- The optimizer is a policy tree, with no independence requirement on reports. -/
theorem attain (n : ℕ) (x : X) : ∃ t : Plan J Y A n, run M u n x t = value M u n x := by
  induction n generalizing x with
  | zero => exact ⟨arg (u x), rfl⟩
  | succ n ih =>
    rw [value]
    dsimp only
    cases arg (menu M u (value M u n) x) with
    | none => exact ⟨Sum.inl (arg (u x)), rfl⟩
    | some j =>
      choose k hk using fun y => ih (M.step x j y)
      refine ⟨Sum.inr (j,k), ?_⟩
      change M.fee x j + (M.law x j).expect (fun y => run M u n (M.step x j y) (k y)) =
        M.fee x j + (M.law x j).expect (fun y => value M u n (M.step x j y))
      simp only [hk]

end Recovery.Acquisition
