import Init

/-! Exact minimax loss for a lottery of integer posted prices.
Values and costs range from 0 to k+1. A ticket trades exactly when
cost ≤ price ≤ value. Cumulative masses encode arbitrary finite lotteries
with rational probabilities, including atoms at both endpoints. -/
namespace PriceLottery

structure Law (k : Nat) where
  tickets : Nat
  pos : 0 < tickets
  below : Nat → Nat
  start : below 0 = 0
  stop : below (k+2) = tickets
  mono : ∀ x y, x ≤ y → below x ≤ below y

variable {k : Nat}

def loss (p : Law k) (s b : Nat) : Nat :=
  (b-s) * (p.below s + (p.tickets - p.below (b+1)))

def interior (k : Nat) (hk : 0 < k) : Law k where
  tickets := k
  pos := hk
  below x := min k (x-1)
  start := by omega
  stop := by omega
  mono := by intros; omega

private theorem balance (x y a b : Nat) (sum : x+y ≤ a+b)
    (near : a ≤ b) (gap : b ≤ a+1) : x*y ≤ a*b := by
  have side (r s : Nat) (h : r ≤ s) (hs : r+s ≤ a+b) : r*s ≤ a*b := by
    have hr : r ≤ a := by omega
    have h1 := Nat.mul_le_mul_left r (show s ≤ b+(a-r) by omega)
    rw [Nat.mul_add] at h1
    have h2 := Nat.mul_le_mul_right (a-r) (show r ≤ b by omega)
    rw [Nat.mul_comm b, Nat.sub_mul] at h2
    have h3 := Nat.mul_le_mul_right b hr
    omega
  rcases Nat.le_total x y with h|h
  · exact side _ _ h sum
  · rw [Nat.mul_comm]
    exact side _ _ h (by omega)

theorem upper (hk : 0 < k) (s b : Nat) (hb : b ≤ k+1) :
    loss (interior k hk) s b ≤ (k/2)*((k+1)/2) := by
  unfold loss
  simp only [interior]
  by_cases h : s ≤ b
  · by_cases big : b-s > k
    · have e : min k (s-1) + (k - min k (b+1-1)) = 0 := by omega
      rw [e,Nat.mul_zero]
      exact Nat.zero_le _
    · exact balance _ _ _ _ (by omega) (by omega) (by omega)
  · rw [show b-s = 0 by omega,Nat.zero_mul]
    exact Nat.zero_le _

private theorem two (a b t u : Nat) (le : u ≤ t) :
    a*b*t ≤ (a+b)*(a*(t-u)) ∨ a*b*t ≤ (a+b)*(b*u) := by
  have e : a*b*t = a*b*(t-u) + a*b*u := by
    rw [← Nat.mul_add,Nat.sub_add_cancel le]
  rcases Nat.le_total (b*u) (a*(t-u)) with h|h
  · left
    have h1 := Nat.mul_le_mul_left a h
    rw [← Nat.mul_assoc a b u] at h1
    rw [Nat.add_mul, ← Nat.mul_assoc b a, Nat.mul_comm b a]
    omega
  · right
    have h1 := Nat.mul_le_mul_left b h
    rw [← Nat.mul_assoc b a, Nat.mul_comm b a] at h1
    rw [Nat.add_mul, ← Nat.mul_assoc a b u]
    omega

theorem lower (p : Law k) :
    ∃ s b, s ≤ b ∧ b ≤ k+1 ∧
    (k/2)*((k+1)/2)*p.tickets ≤ k * loss p s b := by
  let a := k/2
  let b := (k+1)/2
  have eq : a+b = k := by unfold a b; omega
  have h := p.mono (a+1) (k+2) (by omega)
  rw [p.stop] at h
  have t := two a b p.tickets (p.below (a+1)) h
  rw [eq] at t
  rcases t with t|t
  · refine ⟨0,a,by omega,by omega,?_⟩
    simpa only [loss,p.start,Nat.zero_add,Nat.sub_zero] using t
  · refine ⟨a+1,k+1,by omega,by omega,?_⟩
    unfold loss
    rw [show k+1-(a+1) = b by omega, p.stop,Nat.sub_self,Nat.add_zero]
    exact t

end PriceLottery
#print axioms PriceLottery.upper
#print axioms PriceLottery.lower
