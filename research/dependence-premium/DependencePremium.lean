import Lean

/-!
# Buying a second signal under dependence uncertainty

Four entries are prior-weighted gains from taking action 1 instead of action 0.
Both reports are binary. Fixing the two signed marginals and the total leaves
one unknown coordinate: the gain attached to the joint report (0,0).
-/
namespace DependencePremium

structure Rule where
  r00 : Bool
  r01 : Bool
  r10 : Bool
  r11 : Bool

def take (q : Bool) (x : Int) : Int := if q then x else 0

def gain (q : Rule) (t a b x : Int) : Int :=
  take q.r00 x + take q.r01 (a-x) + take q.r10 (b-x) + take q.r11 (t-a-b+x)

def best (t a b x : Int) : Int :=
  max 0 x + max 0 (a-x) + max 0 (b-x) + max 0 (t-a-b+x)

def single (t a b : Int) : Int :=
  max (max 0 t) (max (max a (t-a)) (max b (t-b)))

def chooseJoint (t a b x : Int) : Rule :=
  ⟨decide (0 ≤ x), decide (0 ≤ a-x), decide (0 ≤ b-x), decide (0 ≤ t-a-b+x)⟩

private theorem take_le (q : Bool) (x : Int) : take q x ≤ max 0 x := by
  cases q <;> simp [take] <;> omega

private theorem take_decide (x : Int) : take (decide (0 ≤ x)) x = max 0 x := by
  by_cases h : 0 ≤ x
  · simp [take, h, Int.max_eq_right h]
  · have hx : x ≤ 0 := by omega
    simp [take, h, Int.max_eq_left hx]

theorem best_dominates (q : Rule) (t a b x : Int) : gain q t a b x ≤ best t a b x := by
  unfold gain best
  have h₁ := take_le q.r00 x
  have h₂ := take_le q.r01 (a-x)
  have h₃ := take_le q.r10 (b-x)
  have h₄ := take_le q.r11 (t-a-b+x)
  omega

theorem chooseJoint_exact (t a b x : Int) : gain (chooseJoint t a b x) t a b x = best t a b x := by
  simp only [gain, chooseJoint, best, take_decide]

private theorem constants (t a b : Int) : ∃ q : Rule, ∀ x, gain q t a b x = single t a b := by
  have h (x y : Int) : max x y = x ∨ max x y = y := by omega
  rcases h (max 0 t) (max (max a (t-a)) (max b (t-b))) with H|H
  · rcases h 0 t with I|I
    · exact ⟨⟨false,false,false,false⟩, fun x => by unfold single; rw [H,I]; rfl⟩
    · exact ⟨⟨true,true,true,true⟩, fun x => by unfold single; rw [H,I]; simp [gain,take]; omega⟩
  · rcases h (max a (t-a)) (max b (t-b)) with I|I
    · rcases h a (t-a) with J|J
      · exact ⟨⟨true,true,false,false⟩, fun x => by unfold single; rw [H,I,J]; simp [gain,take]; omega⟩
      · exact ⟨⟨false,false,true,true⟩, fun x => by unfold single; rw [H,I,J]; simp [gain,take]; omega⟩
    · rcases h b (t-b) with J|J
      · exact ⟨⟨true,false,true,false⟩, fun x => by unfold single; rw [H,I,J]; simp [gain,take]; omega⟩
      · exact ⟨⟨false,true,false,true⟩, fun x => by unfold single; rw [H,I,J]; simp [gain,take]; omega⟩

theorem single_le_best (t a b x : Int) : single t a b ≤ best t a b x := by
  obtain ⟨q,h⟩ := constants t a b
  rw [← h x]
  exact best_dominates q t a b x

private theorem endpointLeft (q : Rule) (t a b x z y : Int)
    (hx : x < z) (hy : y ≤ x) (h : gain q t a b z ≤ gain q t a b x) :
    gain q t a b x ≤ gain q t a b y := by
  rcases q with ⟨r,s,u,v⟩
  cases r <;> cases s <;> cases u <;> cases v <;>
    simp [gain,take] at h ⊢ <;> omega

private theorem endpointRight (q : Rule) (t a b x z y : Int)
    (hx : z < x) (hy : x ≤ y) (h : gain q t a b z ≤ gain q t a b x) :
    gain q t a b x ≤ gain q t a b y := by
  rcases q with ⟨r,s,u,v⟩
  cases r <;> cases s <;> cases u <;> cases v <;>
    simp [gain,take] at h ⊢ <;> omega

/-- An explicit signed table at which a second report has no decision value.
It is a reference point in gain space, not necessarily an admissible law. -/
def reference (t a b : Int) : Int :=
  if 0 ≤ a ∧ a ≤ t ∧ 0 ≤ b ∧ b ≤ t then max 0 (a+b-t)
  else if t ≤ a ∧ a ≤ 0 ∧ t ≤ b ∧ b ≤ 0 then min 0 (a+b-t)
  else if single t a b = a then max 0 b
  else if single t a b = t-a then b - max 0 b
  else if single t a b = b then max 0 a
  else a - max 0 a

theorem reference_exact (t a b : Int) : best t a b (reference t a b) = single t a b := by
  unfold reference
  have row (T A B : Int) (h₁ : 0 ≤ A) (h₂ : T ≤ A) (h₃ : B ≤ A)
      (h₄ : T-B ≤ A) : best T A B (max 0 B) = A := by
    unfold best
    omega
  by_cases allpos : 0 ≤ a ∧ a ≤ t ∧ 0 ≤ b ∧ b ≤ t
  · rw [ite_eq_left allpos]
    rcases allpos with ⟨h₁,h₂,h₃,h₄⟩
    unfold best single
    omega
  by_cases allneg : t ≤ a ∧ a ≤ 0 ∧ t ≤ b ∧ b ≤ 0
  · rw [ite_eq_right allpos, ite_eq_left allneg]
    rcases allneg with ⟨h₁,h₂,h₃,h₄⟩
    unfold best single
    omega
  rw [ite_eq_right allpos, ite_eq_right allneg]
  let c := single t a b
  have bounds : 0 ≤ c ∧ t ≤ c ∧ a ≤ c ∧ t-a ≤ c ∧ b ≤ c ∧ t-b ≤ c := by
    dsimp [c, single]
    omega
  rcases bounds with ⟨h₀,ht,ha,ha',hb,hb'⟩
  have hc : c = a ∨ c = t-a ∨ c = b ∨ c = t-b := by
    dsimp [c, single] at *
    omega
  change best t a b
    (if c = a then max 0 b else if c = t-a then b - max 0 b
      else if c = b then max 0 a else a - max 0 a) = c
  split
  · rename_i h
    rw [h]
    exact row t a b (by omega) (by omega) (by omega) (by omega)
  · split
    · rename_i h
      have H := row t (t-a) b (by omega) (by omega) (by omega) (by omega)
      unfold best at H ⊢
      omega
    · split
      · rename_i h
        have H := row t b a (by omega) (by omega) (by omega) (by omega)
        unfold best at H ⊢
        omega
      · have H := row t (t-b) a (by omega) (by omega) (by omega) (by omega)
        unfold best at H ⊢
        omega

def clamp (lo hi z : Int) : Int := max lo (min hi z)

/-- A least-favorable table and a single policy form a saddle point.
The decision maker commits to the rule before the unknown dependence is set. -/
theorem interval_saddle (t a b lo hi z : Int) (hI : lo ≤ hi)
    (hz : best t a b z = single t a b) :
    let x := clamp lo hi z
    lo ≤ x ∧ x ≤ hi ∧
    (∀ q : Rule, gain q t a b x ≤ best t a b x) ∧
    (∃ q : Rule, ∀ y, lo ≤ y → y ≤ hi → best t a b x ≤ gain q t a b y) := by
  dsimp only
  refine ⟨by unfold clamp; omega, by unfold clamp; omega, fun q => best_dominates q t a b (clamp lo hi z), ?_⟩
  by_cases hl : z < lo
  · have hx : clamp lo hi z = lo := by unfold clamp; omega
    rw [hx]
    refine ⟨chooseJoint t a b lo, fun y hy _ => ?_⟩
    have hh := best_dominates (chooseJoint t a b lo) t a b z
    have hs := single_le_best t a b lo
    rw [← chooseJoint_exact]
    apply endpointRight _ _ _ _ _ z _ hl hy
    rw [chooseJoint_exact]
    omega
  by_cases hr : hi < z
  · have hx : clamp lo hi z = hi := by unfold clamp; omega
    rw [hx]
    refine ⟨chooseJoint t a b hi, fun y _ hy => ?_⟩
    have hh := best_dominates (chooseJoint t a b hi) t a b z
    have hs := single_le_best t a b hi
    rw [← chooseJoint_exact]
    apply endpointLeft _ _ _ _ _ z _ hr hy
    rw [chooseJoint_exact]
    omega
  · have hx : clamp lo hi z = z := by unfold clamp; omega
    obtain ⟨q,hq⟩ := constants t a b
    exact ⟨q, fun y _ _ => by rw [hx,hz,hq]; omega⟩

/-- Exact strict purchase test at a fixed information fee; equality is indifference. -/
theorem buy_iff (t a b lo hi z fee : Int) (hI : lo ≤ hi)
    (hz : best t a b z = single t a b) :
    (∃ q : Rule, ∀ y, lo ≤ y → y ≤ hi → single t a b + fee < gain q t a b y) ↔
      single t a b + fee < best t a b (clamp lo hi z) := by
  obtain ⟨hl,hr,upper,lower⟩ := interval_saddle t a b lo hi z hI hz
  constructor
  · rintro ⟨q,hq⟩
    have h := hq _ hl hr
    exact Int.lt_of_lt_of_le h (upper q)
  · intro h
    obtain ⟨q,hq⟩ := lower
    exact ⟨q, fun y hy h'y => Int.lt_of_lt_of_le h (hq y hy h'y)⟩

/-- Evaluate the exact worst-case incremental value using only the marginals and
the interval for the signed joint coordinate. -/
def premium (t a b lo hi : Int) : Int :=
  best t a b (clamp lo hi (reference t a b)) - single t a b

theorem fee_test (t a b lo hi fee : Int) (hI : lo ≤ hi) :
    (∃ q : Rule, ∀ y, lo ≤ y → y ≤ hi → single t a b + fee < gain q t a b y) ↔
      fee < premium t a b lo hi := by
  rw [buy_iff t a b lo hi (reference t a b) fee hI (reference_exact t a b)]
  unfold premium
  omega

/-- Randomization numerators for a positive common denominator; the factor is
kept on both sides of the inequality so that no division rounds the payoff. -/
def mixedScaled (w00 w01 w10 w11 t a b x : Int) : Int :=
  w00*x + w01*(a-x) + w10*(b-x) + w11*(t-a-b+x)

private theorem scale_cell (w d x : Int) (h₁ : 0 ≤ w) (h₂ : w ≤ d) :
    w*x ≤ d * max 0 x := by
  by_cases h : 0 ≤ x
  · rw [Int.max_eq_right h]
    exact Int.mul_le_mul_of_nonneg_right h₂ h
  · have hx : x ≤ 0 := by omega
    rw [Int.max_eq_left hx, Int.mul_zero, ← Int.mul_zero w]
    exact Int.mul_le_mul_of_nonneg_left hx h₁

/-- No rational randomized policy can beat the pure policy's robust guarantee.
The single feasible clamped table witnesses the upper bound for all mixtures. -/
theorem mixed_upper (t a b lo hi d w00 w01 w10 w11 : Int)
    (h₀ : 0 ≤ w00 ∧ w00 ≤ d) (h₁ : 0 ≤ w01 ∧ w01 ≤ d)
    (h₂ : 0 ≤ w10 ∧ w10 ≤ d) (h₃ : 0 ≤ w11 ∧ w11 ≤ d) :
    let x := clamp lo hi (reference t a b)
    mixedScaled w00 w01 w10 w11 t a b x ≤ d * (single t a b + premium t a b lo hi) := by
  dsimp only
  let x := clamp lo hi (reference t a b)
  have hs : single t a b + premium t a b lo hi = best t a b x := by
    unfold premium
    dsimp [x]
    omega
  rw [hs]
  change mixedScaled w00 w01 w10 w11 t a b x ≤ d * best t a b x
  unfold mixedScaled best
  simp only [Int.mul_add]
  have H₀ := scale_cell w00 d x h₀.1 h₀.2
  have H₁ := scale_cell w01 d (a-x) h₁.1 h₁.2
  have H₂ := scale_cell w10 d (b-x) h₂.1 h₂.2
  have H₃ := scale_cell w11 d (t-a-b+x) h₃.1 h₃.2
  rw [Int.mul_add] at H₃
  exact Int.add_le_add (Int.add_le_add (Int.add_le_add H₀ H₁) H₂) H₃

/-- Feasible values of the top-left cell of a nonnegative table with specified
total, two marginals, and additional externally supplied bounds. -/
theorem cell_feasible_iff (total row col lo hi u : Int) :
    (lo ≤ u ∧ u ≤ hi ∧ 0 ≤ u ∧ 0 ≤ row-u ∧ 0 ≤ col-u ∧
      0 ≤ total-row-col+u) ↔
    max lo (max 0 (row+col-total)) ≤ u ∧ u ≤ min hi (min row col) := by
  omega

/-- Exact projection of independent statewise intervals onto the signed difference. -/
theorem difference_image (lp hp ln hn x : Int) (hp' : lp ≤ hp) (hn' : ln ≤ hn) :
    (∃ u v : Int, lp ≤ u ∧ u ≤ hp ∧ ln ≤ v ∧ v ≤ hn ∧ u-v = x) ↔
      lp-hn ≤ x ∧ x ≤ hp-ln := by
  constructor
  · rintro ⟨u,v,hu,hu',hv,hv',rfl⟩
    omega
  · intro h
    let u := max lp (x+ln)
    exact ⟨u,u-x,by dsimp [u]; omega,by dsimp [u]; omega,
      by dsimp [u]; omega,by dsimp [u]; omega,by omega⟩

/-- Economic input form. Use mass in payoff units on the gain and loss states
respectively. Supply their compatible cell intervals after feasibility clipping. -/
theorem statewise_fee_test (tp ap bp tn an bn lp hp ln hn fee : Int)
    (hp' : lp ≤ hp) (hn' : ln ≤ hn) :
    (∃ q : Rule, ∀ u v, lp ≤ u → u ≤ hp → ln ≤ v → v ≤ hn →
      single (tp-tn) (ap-an) (bp-bn) + fee <
        gain q (tp-tn) (ap-an) (bp-bn) (u-v)) ↔
    fee < premium (tp-tn) (ap-an) (bp-bn) (lp-hn) (hp-ln) := by
  rw [← fee_test _ _ _ _ _ _ (by omega)]
  constructor
  · rintro ⟨q,hq⟩
    refine ⟨q,fun x hl hh => ?_⟩
    obtain ⟨u,v,hu,hu',hv,hv',rfl⟩ := (difference_image lp hp ln hn x hp' hn').mpr ⟨hl,hh⟩
    exact hq u v hu hu' hv hv'
  · rintro ⟨q,hq⟩
    exact ⟨q,fun u v hu hu' hv hv' => hq (u-v) (by omega) (by omega)⟩

/-- Control: neither report alone helps, but one guaranteed dependence bound
makes joint purchase worthwhile at fee 5 and exactly breaks even at fee 6. -/
example : premium (12-12) (6-6) (6-6) (4-1) (5-0) = 6 := by decide
example : premium (12-12) (6-6) (6-6) (0-5) (5-0) = 0 := by decide

example : best 0 0 0 (clamp 3 5 0) = 6 := by decide
example : best 0 0 0 (clamp (-5) 5 0) = 0 := by decide

end DependencePremium

#print axioms DependencePremium.reference_exact
#print axioms DependencePremium.interval_saddle
#print axioms DependencePremium.buy_iff

#print axioms DependencePremium.fee_test
#print axioms DependencePremium.mixed_upper

#print axioms DependencePremium.statewise_fee_test
