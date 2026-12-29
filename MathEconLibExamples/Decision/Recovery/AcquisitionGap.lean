/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.Decision.Recovery.Acquisition

/-!
# The exact cost of committing to a common sequence

For each script the loss decomposes into expected local Bellman slacks.
Only branches of positive conditional mass enter the equality test.
-/

@[expose] public section
open MathEconLib.Probability
namespace Recovery.Acquisition

variable {X J Y A : Type} [Fintype Y] [Finite A] [Nonempty A]
variable (M : Market X J Y) (u : X → A → ℝ)

noncomputable def committed : (n : ℕ) → X → Script J n → ℝ
  | 0, x, _ => stop u x
  | n+1, x, s =>
    match (s : Option (J × Script J n)) with
    | none => stop u x
    | some (j,r) => probe M (fun z => committed n z r) x j

theorem decode (n : ℕ) (x : X) (s : Script J n) :
    ∃ t : Plan J Y A n, Follows n t s ∧ run M u n x t = committed M u n x s := by
  induction n generalizing x with
  | zero => exact ⟨arg (D := A) (u x), trivial, rfl⟩
  | succ n ih =>
    change Option (J × Script J n) at s
    rcases s with _ | ⟨j,r⟩
    · exact ⟨Sum.inl (arg (u x)), trivial, rfl⟩
    · choose k hk he using fun y => ih (M.step x j y) r
      refine ⟨Sum.inr (j,k), ?_, ?_⟩
      · exact And.intro (rfl : j = j) hk
      · change M.fee x j + (M.law x j).expect (fun y => run M u n (M.step x j y) (k y)) =
          M.fee x j + (M.law x j).expect (fun y => committed M u n (M.step x j y) r)
        simp only [he]

theorem decode_le (n : ℕ) (x : X) (s : Script J n) (t : Plan J Y A n) (h : Follows n t s) :
    committed M u n x s ≤ run M u n x t := by
  induction n generalizing x with
  | zero => exact arg_le (u x) t
  | succ n ih =>
    change A ⊕ (J × (Y → Plan J Y A n)) at t
    change Option (J × Script J n) at s
    rcases t with a | ⟨j,k⟩ <;> rcases s with _ | ⟨i,r⟩
    · exact arg_le (u x) a
    · exact False.elim h
    · exact False.elim h
    · change j = i ∧ ∀ y, Follows n (k y) r at h
      obtain ⟨rfl, hk⟩ := h
      exact add_le_add le_rfl ((M.law x j).expect_mono _ _ fun y => ih _ r (k y) (hk y))

variable [Finite J]

noncomputable def fixedValue (n : ℕ) (x : X) :=
  committed M u n x (arg (committed M u n x))

/-- No optimality is presumed in this accounting recursion. -/
noncomputable def waste : (n : ℕ) → X → Script J n → ℝ
  | 0, _, _ => 0
  | n+1, x, s =>
    match (s : Option (J × Script J n)) with
    | none => stop u x - value M u (n+1) x
    | some (j,r) => (probe M (value M u n) x j - value M u (n+1) x) +
        (M.law x j).expect (fun y => waste n (M.step x j y) r)

theorem accounting (n : ℕ) (x : X) (s : Script J n) :
    waste M u n x s = committed M u n x s - value M u n x := by
  induction n generalizing x with
  | zero => exact (sub_self _).symm
  | succ n ih =>
    change Option (J × Script J n) at s
    rcases s with _ | ⟨j,r⟩
    · rfl
    · simp only [waste, committed, probe, ih, FinDist.expect_sub]
      ring

theorem waste_nonneg (n : ℕ) (x : X) (s : Script J n) : 0 ≤ waste M u n x s := by
  obtain ⟨t, _, ht⟩ := decode M u n x s
  rw [accounting, ← ht, sub_nonneg]
  exact lower M u n x t

/-- Exact, attained price of fixing purchases. -/
theorem adaptivity (n : ℕ) (x : X) :
    IsLeast (Set.range (waste M u n x)) (fixedValue M u n x - value M u n x) := by
  refine ⟨⟨arg (committed M u n x), accounting M u n x _⟩, ?_⟩
  rintro _ ⟨s,rfl⟩
  rw [accounting]
  exact sub_le_sub (arg_le (committed M u n x) s) le_rfl


/-- A compatible script prescribes a Bellman-optimal move at every
positive-probability history. At depth zero all purchases are over. -/
def Compatible : (n : ℕ) → X → Script J n → Prop
  | 0, _, _ => True
  | n+1, x, s =>
    match (s : Option (J × Script J n)) with
    | none => stop u x = value M u (n+1) x
    | some (j,r) => probe M (value M u n) x j = value M u (n+1) x ∧
        ∀ y, 0 < (M.law x j).pmf y → Compatible n (M.step x j y) r

theorem expected_zero (p : FinDist Y) (f : Y → ℝ) (h : ∀ y, 0 ≤ f y) :
    p.expect f = 0 ↔ ∀ y, 0 < p.pmf y → f y = 0 := by
  rw [FinDist.expect_eq_sum]
  simp only [smul_eq_mul]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun y _ => mul_nonneg (p.nonneg y) (h y))]
  constructor
  · exact fun hz y hy => (mul_eq_zero.mp (hz y (Finset.mem_univ y))).resolve_left hy.ne'
  · intro hz y _
    rcases (p.nonneg y).eq_or_lt with he | hp
    · rw [← he, zero_mul]
    · rw [hz y hp, mul_zero]

theorem compatible_iff (n : ℕ) (x : X) (s : Script J n) :
    waste M u n x s = 0 ↔ Compatible M u n x s := by
  induction n generalizing x with
  | zero => exact iff_of_true rfl trivial
  | succ n ih =>
    change Option (J × Script J n) at s
    rcases s with _ | ⟨j,r⟩
    · exact sub_eq_zero
    · let f := fun y => waste M u n (M.step x j y) r
      have hf (y : Y) : 0 ≤ f y := waste_nonneg M u n _ _
      have he := expected_zero (M.law x j) f hf
      have hp := probe_bound M u n x j
      have hn := (M.law x j).expect_nonneg f hf
      change probe M (value M u n) x j - value M u (n+1) x + (M.law x j).expect f = 0 ↔
        probe M (value M u n) x j = value M u (n+1) x ∧
        ∀ y, 0 < (M.law x j).pmf y → Compatible M u n (M.step x j y) r
      constructor
      · intro h
        exact ⟨by linarith, fun y hy => (ih _ r).mp (he.mp (by linarith) y hy)⟩
      · rintro ⟨h, hc⟩
        rw [h, sub_self, zero_add]
        exact he.mpr fun y hy => (ih _ r).mpr (hc y hy)

/-- Zero price is equivalent to one schedule working simultaneously,
including ties and ignoring unreachable histories. -/
theorem free_iff (n : ℕ) (x : X) :
    fixedValue M u n x = value M u n x ↔ ∃ s, Compatible M u n x s := by
  obtain ⟨⟨s, hs⟩, h⟩ := adaptivity M u n x
  constructor
  · intro he
    exact ⟨s, (compatible_iff M u n x s).mp (by rw [hs, he, sub_self])⟩
  · rintro ⟨r, hr⟩
    have hu := h (Set.mem_range_self (f := waste M u n x) r)
    rw [(compatible_iff M u n x r).mpr hr] at hu
    exact sub_eq_zero.mp (le_antisymm hu (hs ▸ waste_nonneg M u n x s))

end Recovery.Acquisition
