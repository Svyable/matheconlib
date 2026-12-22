/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

/-!
Independent research scratchpad, not a production API or Econlib adaptation.
A contracting block of iterates suffices for uniqueness of fixed points of
the original map. No positivity, topology, or finite-state assumption enters
this algebraic bridge. Existence and the concrete block estimate are separate.
-/

namespace MarkovBlockResearch

theorem fixed_iterate {X : Type*} (f : X → X) (x : X)
    (h : f x = x) (n : ℕ) : (f^[n]) x = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, h]

theorem block_fixed_unique {X : Type*} (f : X → X)
    (d : X → X → ℝ) (q : ℝ) (k : ℕ)
    (hq : q < 1)
    (hn : ∀ x y, 0 ≤ d x y)
    (hz : ∀ x y, d x y = 0 → x = y)
    (hc : ∀ x y, d ((f^[k]) x) ((f^[k]) y) ≤ q * d x y)
    (x y : X) (hx : f x = x) (hy : f y = y) : x = y := by
  have h := hc x y
  rw [fixed_iterate f x hx k, fixed_iterate f y hy k] at h
  apply hz
  by_contra hne
  have hd : 0 < d x y := lt_of_le_of_ne (hn x y) (Ne.symm hne)
  have hlt : q * d x y < 1 * d x y := mul_lt_mul_of_pos_right hq hd
  rw [one_mul] at hlt
  exact (not_lt_of_ge h) hlt

/-- A unique fixed point of a block is automatically fixed by one step. -/
theorem block_fixed_descends {X : Type*} (f : X → X) (k : ℕ)
    (x : X) (hx : (f^[k]) x = x)
    (hu : ∀ y : X, (f^[k]) y = y → y = x) : f x = x := by
  apply hu
  calc
    (f^[k]) (f x) = (f^[k + 1]) x := by
      rw [Function.iterate_succ_apply]
    _ = f ((f^[k]) x) := by rw [Function.iterate_succ_apply']
    _ = f x := by rw [hx]

/-- Geometric bound from a one-step scalar recurrence. -/
theorem geometric_recurrence (a : ℕ → ℝ) (q : ℝ)
    (hq : 0 ≤ q) (h : ∀ n, a (n + 1) ≤ q * a n) :
    ∀ n, a n ≤ q ^ n * a 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      a (n + 1) ≤ q * a n := h n
      _ ≤ q * (q ^ n * a 0) := mul_le_mul_of_nonneg_left ih hq
      _ = q ^ (n + 1) * a 0 := by rw [pow_succ]; ring

#print axioms block_fixed_unique
#print axioms block_fixed_descends
#print axioms geometric_recurrence

/-- Nonexpansiveness fills the remainder after any number of contracting blocks. -/
theorem block_geometric_recurrence (a : ℕ → ℝ) (q : ℝ) (k : ℕ)
    (hq : 0 ≤ q)
    (hstep : ∀ n, a (n + 1) ≤ a n)
    (hblock : ∀ n, a (n + k) ≤ q * a n) :
    ∀ n, a n ≤ q ^ (n / k) * a 0 := by
  have hmono : Antitone a := antitone_nat_of_succ_le hstep
  have hrec : ∀ m, a ((m + 1) * k) ≤ q * a (m * k) := by
    intro m
    simpa only [Nat.add_mul, Nat.one_mul] using hblock (m * k)
  have hmul : ∀ m, a (m * k) ≤ q ^ m * a 0 := by
    intro m
    simpa only [Nat.zero_mul] using geometric_recurrence (fun j => a (j * k)) q hq hrec m
  intro n
  have hle : n / k * k ≤ n := by
    exact Nat.div_mul_le_self n k
  exact (hmono hle).trans (hmul (n / k))

/-- The same estimate applies to distances between arbitrary trajectories. -/
theorem block_trajectory_bound {X : Type*} (f : X → X)
    (d : X → X → ℝ) (q : ℝ) (k : ℕ)
    (hq : 0 ≤ q)
    (hs : ∀ x y, d (f x) (f y) ≤ d x y)
    (hb : ∀ x y, d ((f^[k]) x) ((f^[k]) y) ≤ q * d x y)
    (x y : X) (n : ℕ) :
    d ((f^[n]) x) ((f^[n]) y) ≤ q ^ (n / k) * d x y := by
  let a : ℕ → ℝ := fun m => d ((f^[m]) x) ((f^[m]) y)
  have hs' : ∀ m, a (m + 1) ≤ a m := by
    intro m
    simpa only [a, Function.iterate_succ_apply'] using hs ((f^[m]) x) ((f^[m]) y)
  have hb' : ∀ m, a (m + k) ≤ q * a m := by
    intro m
    simpa only [a, Nat.add_comm m k, Function.iterate_add_apply] using
      hb ((f^[m]) x) ((f^[m]) y)
  exact block_geometric_recurrence a q k hq hs' hb' n

#print axioms block_geometric_recurrence
#print axioms block_trajectory_bound

end MarkovBlockResearch
