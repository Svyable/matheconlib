import Init

/-! Sharp bound on optimized value loss on a rational binary posterior grid.
A list is an empirical distribution. Repetition permits rational weights. -/
namespace BinaryExperiment

structure Report where
  fine : Nat
  coarse : Nat

def distance (r : Report) := (r.fine - r.coarse) + (r.coarse - r.fine)

def total (f : Report → Nat) : List Report → Nat
  | [] => 0
  | x :: xs => f x + total f xs

def energy := total fun x => distance x * distance x

private theorem twice (x y : Nat) : x*y + x*y ≤ x*x + y*y := by
  have aux (a b : Nat) (h : a ≤ b) : a*b+a*b ≤ a*a+b*b := by
    have t := Nat.mul_le_mul_right (b-a) h
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm b a] at t
    have u := Nat.mul_le_mul_left a h
    have v := Nat.mul_le_mul_right b h
    omega
  rcases Nat.le_total x y with h|h
  · exact aux _ _ h
  · rw [Nat.mul_comm x, Nat.add_comm (x*x)]
    exact aux _ _ h

private theorem row (x : Nat) (xs : List Report) :
    x*total distance xs + x*total distance xs ≤
      xs.length*(x*x) + energy xs := by
  induction xs with
  | nil => simp [energy,total]
  | cons y ys ih =>
    have h := twice x (distance y)
    unfold energy at *
    simp only [total,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.mul_add]
    omega

theorem square (xs : List Report) :
    total distance xs * total distance xs ≤ xs.length * energy xs := by
  induction xs with
  | nil => simp [energy,total]
  | cons x xs ih =>
    have h := row (distance x) xs
    unfold energy at *
    simp only [total,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.mul_add]
    rw [Nat.mul_comm (total distance xs) (distance x)]
    omega

variable {A : Type} (D K : Nat) (reward : A → Bool → Nat)

def value (a : A) (p : Nat) := p * reward a true + (D-p)*reward a false

private theorem lip (bound : ∀ a b, reward a b ≤ K)
    (a : A) (r : Report) :
    value D reward a r.fine ≤ value D reward a r.coarse + K * distance r := by
  unfold value distance
  rw [Nat.mul_add]
  by_cases h : r.coarse ≤ r.fine
  · have h₁ := Nat.mul_le_mul_right (reward a false)
      (show D-r.fine ≤ D-r.coarse by omega)
    have h₂ := Nat.mul_le_mul_left (r.fine-r.coarse) (bound a true)
    rw [Nat.sub_mul, Nat.mul_comm _ K] at h₂
    omega
  · have h₁ := Nat.mul_le_mul_right (reward a true) (show r.fine ≤ r.coarse by omega)
    have h₂ := Nat.mul_le_mul (show (D-r.fine)-(D-r.coarse) ≤ r.coarse-r.fine by omega)
      (bound a false)
    rw [Nat.sub_mul, Nat.mul_comm _ K] at h₂
    omega

/-- V is the optimal payoff envelope. No bound on the size of the menu. -/
theorem optimized (bound : ∀ a b, reward a b ≤ K)
    (V : Nat → Nat) (best : ∀ p, ∃ a, V p = value D reward a p)
    (dom : ∀ a p, value D reward a p ≤ V p) (xs : List Report) :
    let loss := total (fun r => V r.fine) xs - total (fun r => V r.coarse) xs
    loss * loss ≤ K*K*(xs.length * energy xs) := by
  have h : total (fun r => V r.fine) xs ≤ total (fun r => V r.coarse) xs + K*total distance xs := by
    induction xs with
    | nil => simp [total]
    | cons r rs ih =>
      obtain ⟨a,ha⟩ := best r.fine
      have b := lip D K reward bound a r
      have c := dom a r.coarse
      simp only [total,Nat.mul_add]
      omega
  have t : total (fun r => V r.fine) xs - total (fun r => V r.coarse) xs ≤
      K*total distance xs := by omega
  have u := Nat.mul_le_mul t t
  rw [Nat.mul_mul_mul_comm] at u
  exact Nat.le_trans u (Nat.mul_le_mul_left _ (square xs))

/-- Guess the state after seeing either posterior 1/2 ± t/(2d).
Erasing the report attains the coefficient for every positive grid step. -/
theorem sharp (d t : Nat) (ht : t ≤ d) :
    let xs : List Report := [⟨d+t,d⟩, ⟨d-t,d⟩]
    let V := fun p => max p (2*d-p)
    let loss := total (fun r => V r.fine) xs - total (fun r => V r.coarse) xs
    loss = 2*t ∧ loss*loss = xs.length * energy xs := by
  dsimp only
  have a : max (d+t) (2*d-(d+t)) = d+t := by omega
  have b : max (d-t) (2*d-(d-t)) = d+t := by omega
  have c : max d (2*d-d) = d := by omega
  have e : distance ⟨d+t,d⟩ = t := by simp only [distance]; omega
  have f : distance ⟨d-t,d⟩ = t := by simp only [distance]; omega
  simp only [total, energy, a,b,c,e,f,List.length_cons,List.length_nil,Nat.add_zero]
  rw [show d+t+(d+t)-(d+d) = 2*t by omega, Nat.mul_mul_mul_comm]
  omega

end BinaryExperiment
#print axioms BinaryExperiment.sharp
#print axioms BinaryExperiment.optimized
