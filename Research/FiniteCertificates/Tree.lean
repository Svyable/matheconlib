import Init

/-! Finite-horizon history-dependent deviations with a terminal continuation.
An action encodes a unilateral response against a fixed opponent, possibly
mixed. The transition is a list of equiprobable draws with repetition. -/
namespace StrategicTree

variable {S A : Type}

structure Model (S A : Type) where
  reward : S → A → Nat
  draws : S → A → List S
  count : Nat
  card : ∀ s a, (draws s a).length = count
  positive : 0 < count
  p : Nat
  q : Nat
  discount : p < q

def sum (f : S → Nat) : List S → Nat
  | [] => 0
  | s :: ss => f s + sum f ss

def Policy (S A : Type) := List S → S → A

variable (M : Model S A) (V : S → Nat)

def scale := M.q * M.count

def update (s : S) (a : A) :=
  scale M * M.reward s a + M.p * sum V (M.draws s a)

def payoff (π : Policy S A) (w : S → Nat) : Nat → List S → S → Nat
  | 0, _, s => w s
  | n+1, hist, s =>
    let a := π hist s
    scale M ^ n * (scale M * M.reward s a) +
      M.p * sum (payoff π w n (s::hist)) (M.draws s a)

private theorem boundSum (f g : S → Nat) (t e : Nat)
    (h : ∀ s, f s ≤ t*g s + e) (xs : List S) :
    sum f xs ≤ t * sum g xs + xs.length * e := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih =>
    have := h x
    simp only [sum,List.length_cons,Nat.mul_add,Nat.add_mul,Nat.one_mul]
    omega

/-- Every history policy against a fixed minimizing opponent has excess
at most (p/q)^n E above the barrier when terminal excess is bounded by E. -/
theorem ceiling (localTest : ∀ s a, update M V s a ≤ scale M * V s)
    (π : Policy S A) (w : S → Nat) (E : Nat) (last : ∀ s, w s ≤ V s + E)
    (n : Nat) (hist : List S) (s : S) :
    payoff M π w n hist s ≤ scale M ^ n * V s + (M.p*M.count)^n * E := by
  induction n generalizing hist s with
  | zero => simpa [payoff] using last s
  | succ n ih =>
    let a := π hist s
    have h := boundSum _ V _ _ (ih (s::hist)) (M.draws s a)
    rw [M.card] at h
    have t := Nat.mul_le_mul_left M.p h
    rw [Nat.mul_add,← Nat.mul_assoc M.p M.count,
        Nat.mul_left_comm M.p (scale M ^ n)] at t
    have u := Nat.mul_le_mul_left (scale M ^ n) (localTest s a)
    unfold update at u
    rw [Nat.mul_add] at u
    change scale M ^ n * (scale M * M.reward s a) +
      M.p * sum (payoff M π w n (s::hist)) (M.draws s a) ≤ _
    rw [Nat.pow_succ, Nat.mul_assoc, Nat.pow_succ', Nat.mul_assoc]
    omega

private theorem lowerSum (f g : S → Nat) (t e : Nat)
    (h : ∀ s, t*g s ≤ f s + e) (xs : List S) :
    t * sum g xs ≤ sum f xs + xs.length * e := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih =>
    have := h x
    simp only [sum,List.length_cons,Nat.mul_add,Nat.add_mul,Nat.one_mul]
    omega

theorem floorBound (localTest : ∀ s a, scale M * V s ≤ update M V s a)
    (π : Policy S A) (w : S → Nat) (E : Nat) (last : ∀ s, V s ≤ w s + E)
    (n : Nat) (hist : List S) (s : S) :
    scale M ^ n * V s ≤ payoff M π w n hist s + (M.p*M.count)^n * E := by
  induction n generalizing hist s with
  | zero => simpa [payoff] using last s
  | succ n ih =>
    let a := π hist s
    have h := lowerSum _ V _ _ (ih (s::hist)) (M.draws s a)
    rw [M.card] at h
    have t := Nat.mul_le_mul_left M.p h
    rw [Nat.mul_add,← Nat.mul_assoc M.p M.count,
        Nat.mul_left_comm M.p (scale M ^ n)] at t
    have u := Nat.mul_le_mul_left (scale M ^ n) (localTest s a)
    unfold update at u
    rw [Nat.mul_add] at u
    change _ ≤ scale M ^ n * (scale M * M.reward s a) +
      M.p * sum (payoff M π w n (s::hist)) (M.draws s a) + _
    rw [Nat.pow_succ, Nat.mul_assoc, Nat.pow_succ', Nat.mul_assoc]
    omega

end StrategicTree
#print axioms StrategicTree.ceiling
#print axioms StrategicTree.floorBound
