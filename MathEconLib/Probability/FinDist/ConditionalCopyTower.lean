/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.ConditionalCopy

/-!
# Iterated conditional copies

A finite nested product keeps the original record and any natural number of
fresh copies. The key marginal is invariant at every stage. The entropy cost
telescopes exactly, and the full projected joint mass factors as the key
mass times the old and every new conditional value mass. This removes
per-copy-count probability constructions; no specific entropy inequality is
asserted.
-/

@[expose] public section

namespace MathEconLib.Probability

universe u

/-- The original type followed by k explicitly retained copies of the value type. -/
@[reducible] def CopyTower (α β : Type u) : Nat → Type u
  | 0 => α
  | k+1 => CopyTower α β k × β

namespace CopyTower

variable {α β δ : Type u}

instance [Fintype α] [Fintype β] (k : Nat) : Fintype (CopyTower α β k) := by
  induction k with
  | zero => exact inferInstanceAs (Fintype α)
  | succ k ih =>
    letI := ih
    exact inferInstanceAs (Fintype (CopyTower α β k × β))

instance [DecidableEq α] [DecidableEq β] (k : Nat) : DecidableEq (CopyTower α β k) := by
  induction k with
  | zero => exact inferInstanceAs (DecidableEq α)
  | succ k ih =>
    letI := ih
    exact inferInstanceAs (DecidableEq (CopyTower α β k × β))

/-- Recover the initial record. -/
def root : (k : Nat) → CopyTower α β k → α
  | 0, x => x
  | k+1, x => root k x.1

/-- Transport only the original record, retaining each fresh value. -/
def project (f : α → δ) : (k : Nat) → CopyTower α β k → CopyTower δ β k
  | 0, x => f x
  | k+1, x => (project f k x.1, x.2)

theorem root_project (f : α → δ) (k : Nat) (x : CopyTower α β k) :
    root k (project f k x) = f (root k x) := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih x.1

/-- Product of the row masses of all appended copies; the original record
is not charged by this factor. -/
noncomputable def weight [Fintype β] (ρ : FinDist β) :
    (k : Nat) → CopyTower α β k → ℝ
  | 0, _ => 1
  | k+1, x => weight ρ k x.1 * ρ x.2

end CopyTower

namespace FinDist

variable {α β γ : Type u} [Fintype α] [Fintype β]

/-- Start from a finite law, retain the initial record, and repeatedly
sample the same row at its original key. -/
noncomputable def towerLaw (d : FinDist α) (key : α → γ) (κ : γ → FinDist β) :
    (k : Nat) → FinDist (CopyTower α β k)
  | 0 => d
  | k+1 => compProd (towerLaw d key κ k) (fun x ↦ κ (key (CopyTower.root k x)))

/-- Exact probability mass of the full retained record and all fresh values. -/
theorem towerLaw_mass (d : FinDist α) (key : α → γ) (κ : γ → FinDist β) (k : Nat)
    (x : CopyTower α β k) :
    d.towerLaw key κ k x =
      d (CopyTower.root k x) *
        CopyTower.weight (κ (key (CopyTower.root k x))) k x := by
  induction k with
  | zero => simp [towerLaw, CopyTower.root, CopyTower.weight]
  | succ k ih =>
    change (d.towerLaw key κ k) x.1 * κ (key (CopyTower.root k x.1)) x.2 =
      d (CopyTower.root k x.1) *
        (CopyTower.weight (κ (key (CopyTower.root k x.1))) k x.1 *
          κ (key (CopyTower.root k x.1)) x.2)
    rw [ih]
    ring

section Key

variable [Fintype γ] [DecidableEq γ]

/-- The key law remains fixed at every iteration. -/
theorem towerLaw_map_key (d : FinDist α) (key : α → γ) (κ : γ → FinDist β)
    (k : Nat) :
    (d.towerLaw key κ k).map (fun x ↦ key (CopyTower.root k x)) = d.map key := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (compProd (d.towerLaw key κ k) (fun x ↦ κ (key (CopyTower.root k x)))).map
      (fun x ↦ key (CopyTower.root k x.1)) = _
    exact (compProd_map_base (d.towerLaw key κ k)
      (fun x ↦ κ (key (CopyTower.root k x))) (fun x ↦ key (CopyTower.root k x))).trans ih

/-- Each copy adds the same mean row entropy, without a horizon loss. -/
theorem shannon_towerLaw (d : FinDist α) (key : α → γ) (κ : γ → FinDist β)
    (k : Nat) :
    shannon (d.towerLaw key κ k) =
      shannon d + (k : ℝ) * (d.map key).expect (fun x ↦ shannon (κ x)) := by
  induction k with
  | zero => simp [towerLaw]
  | succ k ih =>
    change shannon (compProd (d.towerLaw key κ k)
      (fun x ↦ κ (key (CopyTower.root k x)))) = _
    rw [shannon_compProd, ih]
    have h := (d.towerLaw key κ k).expect_map
      (fun x ↦ key (CopyTower.root k x)) (fun x ↦ shannon (κ x))
    rw [towerLaw_map_key] at h
    simp only [Function.comp_def] at h
    rw [← h, Nat.cast_succ]
    ring

end Key

/-- The original record marginal, at arbitrary copy count. -/
theorem towerLaw_map_root [DecidableEq α] (d : FinDist α) (key : α → γ)
    (κ : γ → FinDist β) (k : Nat) :
    (d.towerLaw key κ k).map (CopyTower.root k) = d := by
  induction k with
  | zero =>
    ext x
    rw [map_apply, Finset.sum_filter]
    change (∑ a : α, if a = x then d a else 0) = d x
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hne
      simp [hne]
    · simp
  | succ k ih =>
    change (compProd (d.towerLaw key κ k) (fun x ↦ κ (key (CopyTower.root k x)))).map
      (fun x ↦ CopyTower.root k x.1) = _
    rw [compProd_map_base, ih]

section Project

variable {δ : Type u} [Fintype δ] [DecidableEq δ] [DecidableEq β]

/-- Transporting the original record commutes with appending every copy,
provided the key is preserved by that transport. -/
theorem towerLaw_map_project (d : FinDist α) (key : α → γ) (κ : γ → FinDist β)
    (f : α → δ) (key' : δ → γ) (hkey : ∀ x, key' (f x) = key x)
    (k : Nat) :
    (d.towerLaw key κ k).map (CopyTower.project f k) =
      (d.map f).towerLaw key' κ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (compProd (d.towerLaw key κ k)
      (fun x ↦ κ (key (CopyTower.root k x)))).map
      (fun x ↦ (CopyTower.project f k x.1, x.2)) =
        compProd ((d.map f).towerLaw key' κ k) (fun x ↦ κ (key' (CopyTower.root k x)))
    have hrow : (fun x : CopyTower α β k ↦ κ (key (CopyTower.root k x))) =
        fun x ↦ κ (key' (CopyTower.root k (CopyTower.project f k x))) := by
      funext x
      rw [CopyTower.root_project, hkey]
    rw [hrow]
    exact (compProd_map_key (d.towerLaw key κ k) (CopyTower.project f k)
      (fun x ↦ κ (key' (CopyTower.root k x)))).trans (by rw [ih])

end Project

section Conditional

variable [Fintype γ] [DecidableEq γ] [DecidableEq β]

/-- Arbitrarily many fresh conditional copies of a value, given a fixed key. -/
noncomputable def copyN (d : FinDist α) (key : α → γ) (value : α → β)
    (k : Nat) : FinDist (CopyTower α β k) :=
  d.towerLaw key (d.conditionalValue key value) k

omit [Fintype γ] in
/-- Original record preservation at arbitrary copy count. -/
theorem copyN_map_root [DecidableEq α] (d : FinDist α) (key : α → γ)
    (value : α → β) (k : Nat) :
    (d.copyN key value k).map (CopyTower.root k) = d :=
  d.towerLaw_map_root key (d.conditionalValue key value) k

/-- Full joint factorization of the key, old value and every fresh value.
The recursive weight is the product of all fresh conditional value masses. -/
theorem copyN_project_factorization (d : FinDist α) (key : α → γ)
    (value : α → β) (k : Nat) (x : CopyTower (γ × β) β k) :
    ((d.copyN key value k).map (CopyTower.project (fun x ↦ (key x, value x)) k)) x =
      d.map key (CopyTower.root k x).1 *
        d.conditionalValue key value (CopyTower.root k x).1 (CopyTower.root k x).2 *
        CopyTower.weight (d.conditionalValue key value (CopyTower.root k x).1) k x := by
  unfold copyN
  rw [towerLaw_map_project d key (d.conditionalValue key value)
    (fun x ↦ (key x, value x)) Prod.fst (fun _ ↦ rfl)]
  rw [towerLaw_mass]
  change d.map (fun x ↦ (key x, value x))
    ((CopyTower.root k x).1, (CopyTower.root k x).2) * _ = _
  rw [← map_key_mul_conditionalValue]

/-- A zero-mass key cannot acquire probability under any number of copies. -/
theorem copyN_project_zero_key (d : FinDist α) (key : α → γ)
    (value : α → β) (k : Nat) (x : CopyTower (γ × β) β k)
    (hzero : d.map key (CopyTower.root k x).1 = 0) :
    ((d.copyN key value k).map (CopyTower.project (fun x ↦ (key x, value x)) k)) x = 0 := by
  rw [copyN_project_factorization, hzero, zero_mul, zero_mul]

/-- **Exact copy entropy telescope.** k fresh conditional copies cost k times
the entropy of the value given the key. -/
theorem shannon_copyN (d : FinDist α) (key : α → γ) (value : α → β) (k : Nat) :
    shannon (d.copyN key value k) =
      shannon d + (k : ℝ) *
        (shannon (d.map (fun x ↦ (key x, value x))) - shannon (d.map key)) := by
  rw [copyN, shannon_towerLaw, map_key_value_eq_compProd, shannon_compProd]
  ring

end Conditional

end FinDist
end MathEconLib.Probability
