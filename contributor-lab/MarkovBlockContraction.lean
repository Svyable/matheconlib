import Mathlib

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
  have hp := mul_nonneg (sub_nonneg.mpr hq.le) (hn x y)
  have hle : (1 - q) * d x y ≤ 0 := by nlinarith
  by_contra hne
  have hd : 0 < d x y := lt_of_le_of_ne (hn x y) (Ne.symm hne)
  have hh := mul_pos (sub_pos.mpr hq) hd
  linarith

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

end MarkovBlockResearch
