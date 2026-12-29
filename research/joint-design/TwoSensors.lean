/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import Init

/-! Two sensors. Four times expected loss is integral. True selects X.
The two decoder outputs are the actions on low and high scores, respectively.
Each of the eight plans is realized at threshold 1. -/
namespace TwoSensors

abbrev Plan := Bool × Bool × Bool

def encode (sensor : Bool) (t : Int) (d : Bool → Bool) : Plan :=
  (sensor, d (decide (t ≤ 0)), d (decide (t ≤ 1)))

theorem realized (i : Plan) : ∃ t d, encode i.1 t d = i := by
  exact ⟨1, fun b => if b then i.2.2 else i.2.1, rfl⟩

def charge (p : Plan) (a b : Nat) : Nat :=
  let (x,lo,hi) := p
  (if x then 1 else 0) + (if hi then 0 else 16) +
  (if (if x then hi else lo) then a else 0) +
  (if (if x then lo else hi) then b else 0)

def first (p : Plan) := charge p 0 4
def second (p : Plan) := charge p 12 0

def X : Plan := (true,false,true)
def Y : Plan := (false,false,true)

theorem profiles :
    (first X,second X) = (1,13) ∧ (first Y,second Y) = (4,0) := by decide

/-- Exact dual bound at (13/16,3/16), and the two prior-specific minima.
Both inequalities for the minima are tight. -/
theorem dual (i : Plan) :
    52 ≤ 13 * first i + 3 * second i ∧ 1 ≤ first i ∧ 4 ≤ first i + second i := by
  obtain ⟨x,l,h⟩ := i
  cases x <;> cases l <;> cases h <;> decide

theorem deterministic (i : Plan) : 4 ≤ first i ∨ 8 ≤ first i + second i := by
  obtain ⟨x,l,h⟩ := i
  cases x <;> cases l <;> cases h <;> decide

def total (f : Plan → Nat) (q : List Plan) := (q.map f).sum

/-- Duplicating tickets permits arbitrary finite rational lotteries. -/
theorem dual_total (q : List Plan) :
    52 * q.length ≤ 13 * total first q + 3 * total second q := by
  induction q with
  | nil => decide
  | cons i q ih =>
    have h := (dual i).1
    simp only [total, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

def Safe (q : List Plan) (u v : Nat) : Prop :=
  ∀ a b : Nat, b ≤ a → 0 < a + b →
    v * (a * total first q + b * total second q) ≤ 4 * u * q.length * (a+b)

theorem lower (q : List Plan) (hne : 0 < q.length) (u v : Nat) (h : Safe q u v) :
    13 * v ≤ 16 * u := by
  have t := Nat.le_trans (Nat.mul_le_mul_left v (dual_total q)) (h 13 3 (by decide) (by decide))
  rw [Nat.mul_comm v, Nat.mul_assoc 52, Nat.mul_comm q.length v,
    Nat.mul_comm (4 * u * q.length), Nat.mul_assoc 4 u] at t
  apply Nat.le_of_mul_le_mul_right _ hne
  rw [Nat.mul_assoc, Nat.mul_assoc]
  omega

theorem optimal : Safe [X,Y,Y,Y] 13 16 := by
  intro a b _ _
  change 16 * (a * 13 + b * 13) ≤ 4 * 13 * 4 * (a+b)
  omega

/-- Regret is tested against every pure rival under the same ordered weights. -/
def Regret (q : List Plan) (u v : Nat) : Prop :=
  ∀ (i : Plan) (a b : Nat), b ≤ a → 0 < a + b →
    v * (a * total first q + b * total second q) ≤
      4 * u * q.length * (a+b) + v * q.length * (a * first i + b * second i)

theorem regret_lower (q : List Plan) (hne : 0 < q.length) (u v : Nat) (h : Regret q u v) :
    15 * v ≤ 32 * u := by
  have hx := h X 1 0 (by decide) (by decide)
  have hy := h Y 1 1 (by decide) (by decide)
  have ht := Nat.mul_le_mul_left v (dual_total q)
  rw [show first X = 1 from rfl, show second X = 13 from rfl] at hx
  rw [show first Y = 4 from rfl, show second Y = 0 from rfl] at hy
  simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero, Nat.mul_one, Nat.mul_add,
    Nat.mul_assoc, Nat.mul_left_comm v 13, Nat.mul_left_comm v 3,
    Nat.mul_left_comm v 52] at hx hy ht
  rw [← Nat.mul_assoc v q.length 4] at hy
  apply Nat.le_of_mul_le_mul_right _ hne
  rw [Nat.mul_assoc, Nat.mul_assoc]
  omega

theorem regret_optimal : Regret [X,X,X,Y,Y,Y,Y,Y] 15 32 := by
  intro i a b hab _
  have h := dual i
  have hm := Nat.mul_le_mul_right (first i) hab
  have h₁ := Nat.mul_le_mul_left (a-b) h.2.1
  have h₂ := Nat.mul_le_mul_left b h.2.2
  rw [Nat.mul_one, Nat.sub_mul] at h₁
  rw [Nat.mul_add] at h₂
  change 32 * (a * 23 + b * 39) ≤ 4 * 15 * 8 * (a+b) + 32 * 8 * (a * first i + b * second i)
  omega

end TwoSensors
