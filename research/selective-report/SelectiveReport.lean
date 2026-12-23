import Lean

/-! A common-law maximin certificate for contingent purchase of a binary report.
All quantities are exact integer payoff units. -/
namespace SelectiveReport

inductive Choice where
  | stop | left | right
  deriving DecidableEq, Repr

def payoff (p : Choice) (L U x : Int) : Int :=
  match p with
  | .stop => 0
  | .left => L - x
  | .right => x - U

def distance (x L U : Int) : Int := max 0 (max (L - x) (x - U))
def clip (lo hi x : Int) : Int := max lo (min hi x)
def miss (lo hi L U : Int) : Int := distance 0 (L - hi) (U - lo)
def gap (l0 u0 l1 u1 : Int) : Int := max 0 (max (l0-u1) (l1-u0))

def premium (lo hi L0 U0 L1 U1 : Int) : Int :=
  miss lo hi L0 U0 + miss lo hi L1 U1 +
    gap (clip lo hi L0) (clip lo hi U0) (clip lo hi L1) (clip lo hi U1)

theorem payoff_le_distance (p : Choice) (x L U : Int) :
    payoff p L U x ≤ distance x L U := by
  cases p <;> simp only [payoff, distance] <;> omega

theorem clip_bounds {lo hi : Int} (h : lo ≤ hi) (x : Int) :
    lo ≤ clip lo hi x ∧ clip lo hi x ≤ hi := by
  unfold clip
  omega

theorem clip_mono {lo hi x y : Int} (h : x ≤ y) :
    clip lo hi x ≤ clip lo hi y := by
  unfold clip
  omega

set_option maxHeartbeats 2000000 in
theorem distance_clip {lo hi x L U : Int} (hx : lo ≤ x) (hy : x ≤ hi) (h : L ≤ U) :
    distance x L U = miss lo hi L U + distance x (clip lo hi L) (clip lo hi U) := by
  unfold miss distance clip
  omega

theorem distance_sum_at_seam (l0 u0 l1 u1 : Int) (h0 : l0 ≤ u0) (h1 : l1 ≤ u1) :
    distance (max l0 l1) l0 u0 + distance (max l0 l1) l1 u1 = gap l0 u0 l1 u1 := by
  unfold distance gap
  omega

theorem own_guarantee (lo hi L U : Int) (h : lo ≤ hi) (hI : L ≤ U) :
    ∃ p, ∀ x, lo ≤ x → x ≤ hi → miss lo hi L U ≤ payoff p L U x := by
  if hL : hi < L then
    refine ⟨.left, ?_⟩
    intro x hx hy
    simp only [miss, distance, payoff]
    omega
  else if hU : U < lo then
    refine ⟨.right, ?_⟩
    intro x hx hy
    simp only [miss, distance, payoff]
    omega
  else
    refine ⟨.stop, ?_⟩
    intro x hx hy
    simp only [miss, distance, payoff]
    omega

theorem own_upper (lo hi L U : Int) (h : lo ≤ hi) (hI : L ≤ U) :
    ∃ x, lo ≤ x ∧ x ≤ hi ∧ ∀ p, payoff p L U x ≤ miss lo hi L U := by
  have hb := clip_bounds h L
  refine ⟨clip lo hi L, hb.1, hb.2, ?_⟩
  intro p
  calc
    payoff p L U (clip lo hi L) ≤ distance (clip lo hi L) L U := payoff_le_distance .. 
    _ = miss lo hi L U := by
      rw [distance_clip hb.1 hb.2 hI]
      have hc := clip_mono (lo := lo) (hi := hi) hI
      unfold distance
      omega

set_option maxHeartbeats 3500000 in
theorem separated_value {lo hi L0 U0 L1 U1 : Int}
    (h : lo ≤ hi) (h0 : L0 ≤ U0) (h1 : L1 ≤ U1)
    (hs : clip lo hi U0 < clip lo hi L1) :
    premium lo hi L0 U0 L1 U1 = L1 - U0 := by
  have hm0 := clip_mono (lo := lo) (hi := hi) h0
  have hm1 := clip_mono (lo := lo) (hi := hi) h1
  have hA := (clip_bounds h U0).1
  have hB := (clip_bounds h L1).2
  have ha : U0 < hi := by
    simp only [clip] at hs
    omega
  have hb : lo < L1 := by
    simp only [clip] at hs
    omega
  have hg : gap (clip lo hi L0) (clip lo hi U0) (clip lo hi L1) (clip lo hi U1) =
      clip lo hi L1 - clip lo hi U0 := by
    unfold gap
    omega
  unfold premium
  rw [hg]
  unfold miss distance clip
  omega

theorem premium_swap (lo hi L0 U0 L1 U1 : Int) :
    premium lo hi L0 U0 L1 U1 = premium lo hi L1 U1 L0 U0 := by
  unfold premium gap
  omega

/-- One pure contingent plan and one common feasible law attain the exact saddle. -/
theorem selective_saddle (lo hi L0 U0 L1 U1 : Int)
    (h : lo ≤ hi) (h0 : L0 ≤ U0) (h1 : L1 ≤ U1) :
    (∃ p q : Choice, ∀ x, lo ≤ x → x ≤ hi →
      premium lo hi L0 U0 L1 U1 ≤ payoff p L0 U0 x + payoff q L1 U1 x) ∧
    (∃ x, lo ≤ x ∧ x ≤ hi ∧ ∀ p q : Choice,
      payoff p L0 U0 x + payoff q L1 U1 x ≤ premium lo hi L0 U0 L1 U1) := by
  constructor
  · if hs : clip lo hi U0 < clip lo hi L1 then
      refine ⟨.right, .left, ?_⟩
      intro x _ _
      rw [separated_value h h0 h1 hs]
      simp only [payoff]
      omega
    else if hs' : clip lo hi U1 < clip lo hi L0 then
      refine ⟨.left, .right, ?_⟩
      intro x _ _
      rw [premium_swap, separated_value h h1 h0 hs']
      simp only [payoff]
      omega
    else
      obtain ⟨p, hp⟩ := own_guarantee lo hi L0 U0 h h0
      obtain ⟨q, hq⟩ := own_guarantee lo hi L1 U1 h h1
      refine ⟨p, q, ?_⟩
      intro x hx hy
      have a := hp x hx hy
      have b := hq x hx hy
      unfold premium gap
      omega
  · let x := max (clip lo hi L0) (clip lo hi L1)
    have a := clip_bounds h L0
    have b := clip_bounds h L1
    have hx : lo ≤ x := by dsimp [x]; omega
    have hy : x ≤ hi := by dsimp [x]; omega
    refine ⟨x, hx, hy, ?_⟩
    intro p q
    calc
      _ ≤ distance x L0 U0 + distance x L1 U1 :=
        Int.add_le_add (payoff_le_distance p x L0 U0) (payoff_le_distance q x L1 U1)
      _ = premium lo hi L0 U0 L1 U1 := by
        rw [distance_clip hx hy h0, distance_clip hx hy h1]
        have e := distance_sum_at_seam (clip lo hi L0) (clip lo hi U0)
          (clip lo hi L1) (clip lo hi U1) (clip_mono h0) (clip_mono h1)
        change distance x (clip lo hi L0) (clip lo hi U0) +
          distance x (clip lo hi L1) (clip lo hi U1) = _ at e
        unfold premium
        omega

/-- The sign convention follows the signed table (x,a-x,b-x,t-a-b+x). -/
def rowLeft (a cost : Int) : Int := min 0 a - cost
def rowRight (a cost : Int) : Int := max 0 a + cost

theorem no_dominated_gain (s c z : Int) (hc : 0 ≤ c) :
    max 0 (max (max 0 s - c - max 0 s) (max z (s-z) - c - max 0 s)) =
      distance z (rowLeft s c) (rowRight s c) := by
  unfold distance rowLeft rowRight
  omega

inductive ActualChoice where
  | stopSkip | stopAct | buySkip | buyFirst | buyOther | buyBoth

def actual (p : ActualChoice) (s c z : Int) : Int :=
  match p with
  | .stopSkip => 0
  | .stopAct => s
  | .buySkip => -c
  | .buyFirst => z-c
  | .buyOther => s-z-c
  | .buyBoth => s-c

def implement (p : Choice) (s : Int) : ActualChoice :=
  match p with
  | .stop => if 0 ≤ s then .stopAct else .stopSkip
  | .left => .buyOther
  | .right => .buyFirst

theorem implement_eq (p : Choice) (s c z : Int) :
    actual (implement p s) s c z =
      max 0 s + payoff p (rowLeft s c) (rowRight s c) z := by
  cases p with
  | stop =>
    by_cases hs : 0 ≤ s
    · simp only [implement, ite_eq_left hs, actual, payoff, Int.add_zero]; omega
    · have hs' : s ≤ 0 := by omega
      simp only [implement, ite_eq_right hs, actual, payoff, Int.add_zero]; omega
  | left =>
    change s-z-c = max 0 s + (min 0 s-c-z)
    omega
  | right =>
    change z-c = max 0 s + (z-(max 0 s+c))
    omega

theorem actual_le (p : ActualChoice) (s c z : Int) (hc : 0 ≤ c) :
    ∃ q : Choice, actual p s c z ≤
      max 0 s + payoff q (rowLeft s c) (rowRight s c) z := by
  cases p
  · exact ⟨.stop, by simp only [actual, payoff]; omega⟩
  · exact ⟨.stop, by simp only [actual, payoff]; omega⟩
  · exact ⟨.stop, by simp only [actual, payoff]; omega⟩
  · exact ⟨.right, by simp only [actual, payoff, rowRight]; omega⟩
  · exact ⟨.left, by simp only [actual, payoff, rowLeft]; omega⟩
  · exact ⟨.stop, by simp only [actual, payoff]; omega⟩

def netValue (p q : ActualChoice) (a b t c0 c1 x : Int) : Int :=
  actual p a c0 x + actual q (t-a) c1 (b-x)

def netOptimum (lo hi a b t c0 c1 : Int) : Int :=
  max 0 a + max 0 (t-a) +
    premium lo hi (rowLeft a c0) (rowRight a c0)
      (b-rowRight (t-a) c1) (b-rowLeft (t-a) c1)

def flip : Choice → Choice
  | .stop => .stop
  | .left => .right
  | .right => .left

theorem flip_payoff (p : Choice) (L U x b : Int) :
    payoff (flip p) (b-U) (b-L) x = payoff p L U (b-x) := by
  cases p <;> simp only [flip, payoff] <;> omega

theorem flip_flip (p : Choice) : flip (flip p) = p := by cases p <;> rfl

/-- Exact saddle for the six actual actions per row, not just the reduced lines. -/
theorem signed_table_saddle (lo hi a b t c0 c1 : Int)
    (h : lo ≤ hi) (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) :
    (∃ p q : ActualChoice, ∀ x, lo ≤ x → x ≤ hi →
        netOptimum lo hi a b t c0 c1 ≤ netValue p q a b t c0 c1 x) ∧
    (∃ x, lo ≤ x ∧ x ≤ hi ∧ ∀ p q : ActualChoice,
        netValue p q a b t c0 c1 x ≤ netOptimum lo hi a b t c0 c1) := by
  have h0 : rowLeft a c0 ≤ rowRight a c0 := by unfold rowLeft rowRight; omega
  have h1 : b-rowRight (t-a) c1 ≤ b-rowLeft (t-a) c1 := by unfold rowLeft rowRight; omega
  obtain ⟨⟨p,q,hp⟩,⟨x,hx,hy,hq⟩⟩ := selective_saddle lo hi _ _ _ _ h h0 h1
  constructor
  · refine ⟨implement p a, implement (flip q) (t-a), ?_⟩
    intro y hl hr
    have u := hp y hl hr
    have f := flip_payoff (flip q) (rowLeft (t-a) c1) (rowRight (t-a) c1) y b
    rw [flip_flip] at f
    unfold netValue netOptimum
    rw [implement_eq, implement_eq, ← f]
    omega
  · refine ⟨x,hx,hy,?_⟩
    intro r s
    obtain ⟨p', e⟩ := actual_le r a c0 x hc0
    obtain ⟨q', f⟩ := actual_le s (t-a) c1 (b-x) hc1
    rw [← flip_payoff q' (rowLeft (t-a) c1) (rowRight (t-a) c1) x b] at f
    have u := hq p' (flip q')
    unfold netValue netOptimum
    omega

def weightedNet (plans : List (Nat × ActualChoice × ActualChoice)) (a b t c0 c1 x : Int) : Int :=
  match plans with
  | [] => 0
  | (n,p,q) :: tail =>
    (n : Int) * netValue p q a b t c0 c1 x + weightedNet tail a b t c0 c1 x

def mass (plans : List (Nat × ActualChoice × ActualChoice)) : Nat :=
  match plans with
  | [] => 0
  | (n,_,_) :: tail => n + mass tail

theorem weighted_bound (plans : List (Nat × ActualChoice × ActualChoice))
    (a b t c0 c1 x cap : Int) (h : ∀ p q, netValue p q a b t c0 c1 x ≤ cap) :
    weightedNet plans a b t c0 c1 x ≤ (mass plans : Int) * cap := by
  induction plans with
  | nil => simp [weightedNet, mass]
  | cons cell tail ih =>
    obtain ⟨n,p,q⟩ := cell
    have hpos : 0 ≤ (n : Int) := by omega
    have hb := Int.mul_le_mul_of_nonneg_left (h p q) hpos
    simp only [weightedNet, mass, Int.natCast_add, Int.add_mul]
    omega

theorem randomized_upper (lo hi a b t c0 c1 : Int)
    (h : lo ≤ hi) (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) :
    ∃ x, lo ≤ x ∧ x ≤ hi ∧ ∀ plans,
      weightedNet plans a b t c0 c1 x ≤ (mass plans : Int) * netOptimum lo hi a b t c0 c1 := by
  obtain ⟨x,hx,hy,hq⟩ := (signed_table_saddle lo hi a b t c0 c1 h hc0 hc1).2
  exact ⟨x,hx,hy,fun plans => weighted_bound plans _ _ _ _ _ _ _ hq⟩

/-- The extra value of selecting inspections ex ante is exactly the clipped gap. -/
theorem commitment_gap (lo hi L0 U0 L1 U1 : Int) :
    premium lo hi L0 U0 L1 U1 - (miss lo hi L0 U0 + miss lo hi L1 U1) =
      gap (clip lo hi L0) (clip lo hi U0) (clip lo hi L1) (clip lo hi U1) := by
  unfold premium
  omega

/-- Same fee 5, same feasible interval [2,4]: buying up front loses 1,
    while paying only after branch zero guarantees 1. -/
theorem purchase_reversal :
    (2 : Int) * 2 - 5 = -1 ∧ netOptimum 2 4 0 0 0 1 4 = 1 := by decide

/-- Each branch strictly prefers to skip under separate maximin, yet the
    committed policy guarantees 2 under one law. -/
theorem strict_commitment :
    (∀ p : Choice, p ≠ .stop → payoff p (-2) 2 1 < 0) ∧
    (∀ p : Choice, p ≠ .stop → payoff p 4 10 5 < 0) ∧
    netOptimum 1 5 0 7 0 2 3 = 2 := by
  refine ⟨?_, ?_, by decide⟩
  · intro p hp
    cases p <;> simp_all [payoff]
  · intro p hp
    cases p <;> simp_all [payoff]

/-- Nonnegative 2×2 payoff masses with fixed total and first marginals. -/
def feasible (total row col u : Int) : Prop :=
  0 ≤ u ∧ 0 ≤ row-u ∧ 0 ≤ col-u ∧ 0 ≤ total-row-col+u

theorem reversal_fixture (x : Int) :
    (∃ g l : Int, 3 ≤ g ∧ g ≤ 4 ∧ 0 ≤ l ∧ l ≤ 1 ∧
      feasible 20 4 10 g ∧ feasible 20 4 10 l ∧ x = g-l) ↔ 2 ≤ x ∧ x ≤ 4 := by
  constructor
  · rintro ⟨g,l,hg,hg',hl,hl',_,_,he⟩
    omega
  · intro hx
    refine ⟨max 3 x, max 3 x-x, ?_⟩
    unfold feasible
    omega

theorem commitment_fixture (x : Int) :
    (∃ g l : Int, 5 ≤ g ∧ g ≤ 6 ∧ 1 ≤ l ∧ l ≤ 4 ∧
      feasible 20 8 13 g ∧ feasible 20 8 6 l ∧ x = g-l) ↔ 1 ≤ x ∧ x ≤ 5 := by
  constructor
  · rintro ⟨g,l,hg,hg',hl,hl',_,_,he⟩
    omega
  · intro hx
    refine ⟨max 5 (x+1), max 5 (x+1)-x, ?_⟩
    unfold feasible
    omega

#print axioms selective_saddle
#print axioms signed_table_saddle
#print axioms own_upper
#print axioms randomized_upper
#print axioms no_dominated_gain
#print axioms commitment_gap
#print axioms purchase_reversal
#print axioms strict_commitment
#print axioms reversal_fixture
#print axioms commitment_fixture

end SelectiveReport
