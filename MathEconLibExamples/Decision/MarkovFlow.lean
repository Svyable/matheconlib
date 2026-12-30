/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.Decision.BinaryMarkov
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Feasible transition tables

A balanced directed integer flow of given mass and endpoints is a path table exactly
when every active row can reach the terminal vertex. We state reachability by
closure under positive edges, so the test uses only the proposed table.
-/

@[expose] public noncomputable section
namespace MathEconLib.Examples.MarkovFlow
open MathEconLib.Probability
variable {S : Type} [Fintype S] [DecidableEq S] {n : ℕ}

abbrev Table (S : Type) := S → S → ℕ

def out (M : Table S) (i : S) := ∑ j, M i j
def incoming (M : Table S) (j : S) := ∑ i, M i j
def mass (M : Table S) := ∑ i, out M i
def unitEdge (s v : S) : Table S := fun i j => if i = s then if j = v then 1 else 0 else 0

def Balanced (M : Table S) (s t : S) :=
  ∀ i, out M i + (if i = t then 1 else 0) = incoming M i + (if i = s then 1 else 0)

def Closed (M : Table S) (A : S → Prop) :=
  ∀ i j, A i → 0 < M i j → A j

def Linked (M : Table S) (t : S) :=
  ∀ A, Closed M A → ∀ i, A i → 0 < out M i → A t

/-- Total mass, endpoint balance and reachability of the terminal from each active row. -/
def Feasible (s : S) (n : ℕ) (M : Table S) :=
  mass M = n ∧ ∃ t, Balanced M s t ∧ Linked M t

variable {M : Table S} {s t v : S}

omit [DecidableEq S] in
theorem posrow (h : 0 < M s v) : 0 < out M s :=
  h.trans_le (Finset.single_le_sum (f := M s) (by intros; omega) (Finset.mem_univ v))

omit [DecidableEq S] in
theorem poscol (h : 0 < M s v) : 0 < incoming M v :=
  h.trans_le (Finset.single_le_sum (f := fun i => M i v) (by intros; omega) (Finset.mem_univ s))

omit [DecidableEq S] in
theorem someEdge (h : 0 < out M s) : ∃ v, 0 < M s v := by
  by_contra! e
  have z : out M s = 0 := Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (e i)
  omega

@[simp] theorem row_add (M : Table S) (s v i : S) :
    out (unitEdge s v + M) i = (if i = s then 1 else 0) + out M i := by
  by_cases h : i = s <;> simp [out,unitEdge,h,Finset.sum_add_distrib]

@[simp] theorem col_add (M : Table S) (s v i : S) :
    incoming (unitEdge s v + M) i = (if i = v then 1 else 0) + incoming M i := by
  simp [incoming,unitEdge,Finset.sum_add_distrib]

@[simp] theorem mass_add (M : Table S) (s v : S) :
    mass (unitEdge s v + M) = 1 + mass M := by
  simp [mass,Finset.sum_add_distrib]

theorem transfer : Balanced (unitEdge s v + M) s t ↔ Balanced M v t := by
  unfold Balanced
  simp only [row_add,col_add]
  constructor <;> intro h i <;> specialize h i <;> omega

omit [Fintype S] in
theorem splitEdge (h : 0 < M s v) :
    ∃ N : Table S, M = unitEdge s v + N := by
  refine ⟨M - unitEdge s v, ?_⟩
  funext i j
  by_cases e : i = s
  · subst i
    by_cases f : j = v
    · subst j; simp [unitEdge]; omega
    · simp [unitEdge,f]
  · simp [unitEdge,e]

theorem start_pos (b : Balanced M s t) (l : Linked M t) (m : 0 < mass M) : 0 < out M s := by
  by_contra! h
  have e := b s
  by_cases st : s = t
  · subst t
    simp at e
    have c : Closed M (fun i => i ≠ s) := by
      intro i j _ hij hj
      subst j
      have := poscol hij
      omega
    have z : mass M = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases u : i = s
      · subst i; omega
      · by_contra! a
        exact l _ c i u (Nat.pos_of_ne_zero a) rfl
    omega
  · simp [st] at e
    omega

/-- A failed first step isolates a closed set that still has an exit from
the start in the residual table. -/
theorem bad (b : Balanced (unitEdge s v + M) s t)
    (l : Linked (unitEdge s v + M) t) (h : ¬ Linked M t) :
    ∃ A, Closed M A ∧ A s ∧ ¬ A t ∧ 0 < out M s := by
  unfold Linked at h
  push Not at h
  obtain ⟨A,c,i,ai,p,nt⟩ := h
  have ep : 0 < out (unitEdge s v + M) i := by rw [row_add]; omega
  have as' : A s := by
    by_contra ns
    apply nt
    refine l A ?_ i ai ep
    intro x y ax xy
    have ne : x ≠ s := fun e => ns (e ▸ ax)
    exact c x y ax (by simpa [unitEdge,ne] using xy)
  refine ⟨A,c,as',nt,?_⟩
  by_contra! z
  have st : s ≠ t := fun e => nt (e ▸ as')
  have e := (transfer.mp b) s
  rw [ite_eq_right st] at e
  apply nt
  have ne : i ≠ s := by rintro rfl; omega
  refine (l (fun x => A x ∧ x ≠ s) ?_ i ⟨ai,ne⟩ ep).1
  intro x y ax xy
  have hy : 0 < M x y := by simpa [unitEdge,ax.2] using xy
  refine ⟨c x y ax.1 hy, ?_⟩
  rintro rfl
  have := poscol hy
  omega

/-- If one first step strands a closed component, use an edge inside that
component. Two failures would yield a closed union contradicting connectivity. -/
theorem safe (b : Balanced M s t) (l : Linked M t) (m : 0 < mass M) :
    ∃ v N, M = unitEdge s v + N ∧ Linked N t := by
  obtain ⟨v,hv⟩ := someEdge (start_pos b l m)
  obtain ⟨N,rfl⟩ := splitEdge hv
  by_cases ok : Linked N t
  · exact ⟨v,N,rfl,ok⟩
  obtain ⟨A,c,a,nt,p⟩ := bad b l ok
  obtain ⟨w,hw⟩ := someEdge p
  obtain ⟨R,rfl⟩ := splitEdge hw
  have aw := c s w a hw
  have eq : unitEdge s v + (unitEdge s w + R) = unitEdge s w + (unitEdge s v + R) :=
    add_left_comm _ _ _
  refine ⟨w,_,eq,?_⟩
  by_contra no
  rw [eq] at b l
  obtain ⟨B,d,bs,bt,_⟩ := bad b l no
  have cl : Closed (unitEdge s w + (unitEdge s v + R)) (fun i => A i ∨ B i) := by
    intro i j h e
    by_cases o : i = s
    · subst i
      by_cases u : j = w
      · subst j; exact Or.inl aw
      · exact Or.inr (d s j bs (by simpa [unitEdge,u] using e))
    · rcases h with h|h
      · exact Or.inl (c i j h (by simpa [unitEdge,o] using e))
      · exact Or.inr (d i j h (by simpa [unitEdge,o] using e))
  exact (l _ cl s (Or.inl a) (by simp)).elim nt bt

def Path (S : Type) : ℕ → Type
  | 0 => Unit
  | n+1 => S × Path S n

instance paths (S : Type) [Fintype S] : (n : ℕ) → Fintype (Path S n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => @instFintypeProd S (Path S n) _ (paths S n)

def table (s : S) : {n : ℕ} → Path S n → Table S
  | 0, _ => 0
  | n+1, (v,x) => unitEdge s v + table v (n := n) x

theorem valid (s : S) (x : Path S n) : Feasible s n (table s x) := by
  induction n generalizing s with
  | zero =>
    refine ⟨by simp [table,mass,out],s,by simp [table,Balanced,out,incoming],?_⟩
    simp [table,Linked,out]
  | succ n ih =>
    obtain ⟨v,x⟩ := x
    obtain ⟨hm,t,b,l⟩ := ih v x
    rw [table]
    refine ⟨by rw [mass_add,hm,add_comm],t,transfer.mpr b,?_⟩
    intro A cl i ai p
    rw [row_add] at p
    have c : Closed (table v x) A := by
      intro u w au e
      exact cl u w au (by simp only [Pi.add_apply]; omega)
    by_cases u : i = s
    · subst i
      have av := cl s v ai (by simp [unitEdge])
      by_cases vt : v = t
      · exact vt ▸ av
      have e := b v
      simp only [ite_eq_right vt,ite_true] at e
      exact l A c v av (by omega)
    · rw [ite_eq_right u] at p
      exact l A c i ai (by omega)

theorem realize (h : Feasible s n M) : ∃ x : Path S n, table s x = M := by
  obtain ⟨m,t,b,l⟩ := h
  induction n generalizing s M with
  | zero =>
    refine ⟨(),?_⟩
    change (0 : Table S) = M
    funext i j
    have r : out M i ≤ mass M :=
      Finset.single_le_sum (f := out M) (by intros; omega) (Finset.mem_univ i)
    have e : M i j ≤ out M i :=
      Finset.single_le_sum (f := M i) (by intros; omega) (Finset.mem_univ j)
    exact (show M i j = 0 by omega).symm
  | succ n ih =>
    obtain ⟨v,N,rfl,l'⟩ := safe b l (by omega)
    rw [mass_add] at m
    obtain ⟨x,hx⟩ := ih (s := v) (M := N) (by omega) (transfer.mp b) l'
    exact ⟨(v,x),by rw [table,hx]⟩

theorem feasible_iff : Feasible s n M ↔ ∃ x : Path S n, table s x = M :=
  ⟨realize,by rintro ⟨x,rfl⟩; exact valid s x⟩

abbrev Report (s : S) (n : ℕ) := {M : Table S // Feasible s n M}
def report (s : S) (x : Path S n) : Report s n := ⟨table s x,valid s x⟩

theorem onto (s : S) (n : ℕ) : Function.Surjective (report (n := n) s) := by
  intro r
  obtain ⟨x,hx⟩ := realize r.property
  exact ⟨x,Subtype.ext hx⟩

instance reports (s : S) (n : ℕ) : Fintype (Report s n) := by
  classical
  exact Fintype.ofSurjective _ (onto s n)

-- Likelihood factorization
abbrev Model (S : Type) [Fintype S] := S → FinDist S

def weight (P : S → S → ℝ) (M : Table S) := ∏ i, ∏ j, P i j ^ M i j

theorem weight_add (P : S → S → ℝ) (s v : S) (M : Table S) :
    weight P (unitEdge s v + M) = P s v * weight P M := by
  simp only [weight,Pi.add_apply,pow_add,Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single s]
  · simp [unitEdge]
  · intro i _ ne
    simp [unitEdge,ne]
  · simp

def likelihood (P : Model S) := weight (fun i => (P i).pmf)

theorem total (P : Model S) (s : S) : ∑ x : Path S n, likelihood P (table s x) = 1 := by
  induction n generalizing s with
  | zero =>
    change ∑ _ : Unit, likelihood P 0 = 1
    simp [likelihood,weight]
  | succ n ih =>
    change ∑ x : S × Path S n, likelihood P (table s (n := n+1) x) = 1
    rw [Fintype.sum_prod_type]
    unfold likelihood at *
    simp only [table,weight_add,← Finset.mul_sum,ih,mul_one,FinDist.sum_one]

def law (s : S) (n : ℕ) (P : Model S) : FinDist (Path S n) :=
  ⟨fun x => likelihood P (table s x), fun _ =>
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ =>
      pow_nonneg ((P i).nonneg j) _, total P s⟩

/-- Multiply one cell by a fixed positive factor. -/
def bump (i j : S) (a : ℝ) (r c : S) := if r = i then if c = j then a else 1 else 1

theorem bump_weight (i j : S) (a : ℝ) (M : Table S) :
    weight (bump i j a) M = a ^ M i j := by
  unfold weight
  rw [Finset.prod_eq_single i]
  · rw [Finset.prod_eq_single j]
    · simp [bump]
    · intro c _ ne; simp [bump,ne]
    · simp
  · intro r _ ne; simp [bump,ne]
  · simp

omit [DecidableEq S] in
theorem weight_mul (P Q : S → S → ℝ) (M : Table S) :
    weight (fun r c => P r c * Q r c) M = weight P M * weight Q M := by
  simp [weight,mul_pow,Finset.prod_mul_distrib]

section
variable [Nonempty S]

def fair : Model S := fun _ => FinDist.uniform

omit [DecidableEq S] in
theorem fair_weight (M : Table S) :
    likelihood fair M = ((Fintype.card S : ℝ)⁻¹)^mass M := by
  simp only [likelihood,fair,FinDist.uniform_pmf,weight,mass,out,Finset.prod_pow_eq_pow_sum]

/-- Perturb a single uniform row. The factor 3 detects the count in cell (i,j). -/
def probe (i j k : S) (ne : j ≠ k) : Model S := fun r =>
  ⟨fun c => (fair r).pmf c * (bump i j (3/2) r c * bump i k (1/2) r c), by
    intro c
    simp only [fair,FinDist.uniform_pmf,bump]
    split_ifs <;> positivity, by
    have eq (c : S) : (fair r).pmf c * (bump i j (3/2) r c * bump i k (1/2) r c) =
        (fair r).pmf c + (if c = j then (if r = i then (fair r).pmf j / 2 else 0) else 0)
        - (if c = k then (if r = i then (fair r).pmf k / 2 else 0) else 0) := by
      simp only [fair,FinDist.uniform_pmf,bump]
      split_ifs <;> grind
    simp only [eq,Finset.sum_sub_distrib,Finset.sum_add_distrib,FinDist.sum_one]
    simp [fair]⟩

theorem probe_weight (M : Table S) (i j k : S) (ne : j ≠ k) :
    likelihood (probe i j k ne) M =
      likelihood fair M * ((3/2:ℝ)^M i j * (1/2:ℝ)^M i k) := by
  change weight (fun r c => (fair r).pmf c *
    (bump i j (3/2) r c * bump i k (1/2) r c)) M = _
  rw [weight_mul,weight_mul,bump_weight,bump_weight]
  rfl

theorem distinguish {a b c d : ℕ}
    (h : (3 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ b = (3 / 2 : ℝ) ^ c * (1 / 2 : ℝ) ^ d) : a = c := by
  simp only [div_pow,one_pow,div_mul_div_comm,mul_one,← pow_add] at h
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  have hn : 3^a * 2^(c+d) = (3:ℕ)^c * 2^(a+b) := by exact_mod_cast h
  have e := congrArg (fun x : ℕ => x.factorization 3) hn
  simp (disch := positivity) only [Nat.factorization_mul,Nat.factorization_pow,
    (by decide : Nat.Prime 3).factorization,(by decide : Nat.Prime 2).factorization,
    Finsupp.add_apply,Finsupp.smul_apply,Finsupp.single_apply,smul_eq_mul] at e
  simpa using e

omit [Nonempty S] [DecidableEq S] in
theorem separate {N : Table S} (m : mass M = mass N)
    (h : ∀ P : Model S, likelihood P M = likelihood P N) : M = N := by
  funext i j
  classical
  let : Nonempty S := ⟨i⟩
  by_cases ex : ∃ k, j ≠ k
  · obtain ⟨k,ne⟩ := ex
    have eq := h (probe i j k ne)
    rw [probe_weight,probe_weight,fair_weight,fair_weight,m] at eq
    have hp : 0 < (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos (α := S)
    exact distinguish (mul_left_cancel₀ (by positivity) eq)
  · push Not at ex
    have : Subsingleton S := ⟨fun x y => (ex x).symm.trans (ex y)⟩
    let : Unique S := ⟨⟨j⟩, fun x => (ex x).symm⟩
    rw [← ex i]
    simp only [mass,out,Fintype.sum_unique] at m
    rw [← ex default] at m
    exact m
end

open FinDist
variable {B : Type} [Fintype B]

def encode (s : S) (x : Path S n) : FinDist (Report s n) := pure (report s x)

def fiber (r : Report s n) := Finset.univ.filter (fun x : Path S n => report s x = r)

theorem positive (r : Report s n) : 0 < ((fiber r).card : ℝ) := by
  obtain ⟨x,h⟩ := onto s n r
  exact_mod_cast Finset.card_pos.mpr (show (fiber r).Nonempty from ⟨x,by simp [fiber,h]⟩)

def decode (r : Report s n) : FinDist (Path S n) :=
  ⟨fun y => if report s y = r then 1 / ((fiber r).card : ℝ) else 0,
   fun y => by dsimp only; split <;> positivity, by
    rw [← Finset.sum_filter]
    change ∑ _ ∈ fiber r, (1:ℝ) / (fiber r).card = 1
    rw [Finset.sum_const,nsmul_eq_mul,mul_one_div,div_self (positive r).ne']⟩

def Recovers (s : S) (E : Path S n → FinDist B) (D : B → FinDist (Path S n))
    (P : Model S) : Prop :=
  finMixture (finMixture (law s n P) E) D = law s n P

theorem lossless (s : S) (P : Model S) : Recovers (n := n) s (encode s) decode P := by
  unfold Recovers
  rw [finMixture_assoc]
  apply FinDist.ext
  intro y
  simp only [encode,finMixture_pure_left,finMixture_pmf]
  change ∑ x : Path S n, likelihood P (table s x) *
    (if report s y = report s x then 1 / ((fiber (report s x)).card : ℝ) else 0) =
      likelihood P (table s y)
  simp only [mul_ite,mul_zero,eq_comm (a := report s y)]
  rw [← Finset.sum_filter]
  change ∑ x ∈ fiber (report s y), _ = _
  calc
    _ = ∑ _ ∈ fiber (report s y),
        likelihood P (table s y) * (1 / ((fiber (report s y)).card : ℝ)) := by
      apply Finset.sum_congr rfl
      intro x hx
      have h := (Finset.mem_filter.mp hx).2
      have he : table s x = table s y := congrArg Subtype.val h
      rw [he,h]
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      have := positive (report s y)
      field_simp

theorem minimal (s : S) (E : Path S n → FinDist B) (D : B → FinDist (Path S n))
    (h : ∀ P, Recovers s E D P) : Fintype.card (Report s n) ≤ Fintype.card B := by
  let : Nonempty S := ⟨s⟩
  let K (x : Path S n) := finMixture (E x) D
  have fixK (P : Model S) : finMixture (law s n P) K = law s n P := by
    rw [← finMixture_assoc]
    exact h P
  have uniformMass (x : Path S n) :
      (law s n fair).pmf x = ((Fintype.card S : ℝ)⁻¹)^n := by
    change likelihood fair (table s x) = _
    rw [fair_weight,(valid s x).1]
  have col (y : Path S n) : ∑ x, (K x).pmf y = 1 := by
    have e := congrArg (fun d : FinDist (Path S n) => d.pmf y) (fixK fair)
    change ∑ x, (law s n fair).pmf x * (K x).pmf y = (law s n fair).pmf y at e
    simp only [uniformMass,← Finset.mul_sum] at e
    have hp : 0 < (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos (α := S)
    exact mul_left_cancel₀ (by positivity : ((Fintype.card S : ℝ)⁻¹)^n ≠ 0)
      (e.trans (mul_one _).symm)
  have same (x : Path S n) (b : B) (y : Path S n) (u : 0 < (E x).pmf b)
      (v : 0 < (D b).pmf y) : report s x = report s y := by
    have edge : 0 < (K x).pmf y := by
      apply Finset.sum_pos' (fun i _ => mul_nonneg ((E x).nonneg i) ((D i).nonneg y))
      exact ⟨b,Finset.mem_univ _,mul_pos u v⟩
    apply Subtype.ext
    exact separate ((valid s x).1.trans (valid s y).1.symm)
      (fun P => BinaryMarkov.rigid K _ col (fixK P) x y edge)
  choose rep hr using onto s n
  choose send hs using fun r => (E (rep r)).exists_pmf_pos
  apply Fintype.card_le_of_injective send
  intro r q e
  obtain ⟨y,hy⟩ := (D (send q)).exists_pmf_pos
  exact (hr r).symm.trans ((same _ _ y (hs r) (e.symm ▸ hy)).trans
    ((same _ _ y (hs q) hy).symm.trans (hr q)))

/-- The number of feasible integer flows is the sharp alphabet for all
homogeneous chains on the given state space with this known initial state. -/
theorem sharp (s : S) (n : ℕ) :
    (∀ P, Recovers (n := n) s (encode s) decode P) ∧
    ∀ (Y : Type) [Fintype Y] (E : Path S n → FinDist Y) (D : Y → FinDist (Path S n)),
      (∀ P, Recovers s E D P) → Fintype.card (Report s n) ≤ Fintype.card Y :=
  ⟨lossless s,fun _ _ E D => minimal s E D⟩

/-- A finite cut test. No quantification over histories or channels. -/
def test (s : S) (n : ℕ) (M : Table S) : Prop :=
  mass M = n ∧ ∃ t, Balanced M s t ∧
    ∀ A : Finset S, Closed M (· ∈ A) → ∀ i, i ∈ A → 0 < out M i → t ∈ A

instance testDecidable (s : S) (n : ℕ) (M : Table S) : Decidable (test s n M) := by
  unfold test Balanced Closed
  infer_instance

theorem test_iff : test s n M ↔ Feasible s n M := by
  classical
  constructor
  · rintro ⟨m,t,b,l⟩
    refine ⟨m,t,b,?_⟩
    intro A c i ai p
    have u (x : S) : x ∈ Finset.univ.filter A ↔ A x := by simp
    exact (u t).mp (l (Finset.univ.filter A) (by simpa only [Closed,u] using c)
      i ((u i).mpr ai) p)
  · rintro ⟨m,t,b,l⟩
    exact ⟨m,t,b,fun A => l (· ∈ A)⟩

def forget (F : S → S → Fin (n + 1)) : Table S := fun i j => (F i j).val

/-- Enumeration formula over bounded integer matrices. Cost can be large. -/
def alphabet (s : S) (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun F : S → S → Fin (n + 1) => test s n (forget F))).card

theorem alphabet_eq (s : S) (n : ℕ) : alphabet s n = Fintype.card (Report s n) := by
  unfold alphabet Fintype.card
  refine Finset.card_bij (fun F h => ⟨forget F,test_iff.mp (Finset.mem_filter.mp h).2⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro F _ G _ h
    have e : forget F = forget G := congrArg Subtype.val h
    funext i j
    exact Fin.ext (congrFun (congrFun e i) j)
  · intro R _
    have bound (i j : S) : R.val i j < n+1 := by
      have r : out R.val i ≤ mass R.val :=
        Finset.single_le_sum (f := out R.val) (by intros; omega) (Finset.mem_univ i)
      have e : R.val i j ≤ out R.val i :=
        Finset.single_le_sum (f := R.val i) (by intros; omega) (Finset.mem_univ j)
      have := R.property.1
      omega
    exact ⟨fun i j => ⟨R.val i j,bound i j⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,test_iff.mpr R.property⟩,rfl⟩

/-- Balance alone accepts an inaccessible self-loop. -/
theorem disconnected : Balanced (unitEdge true true) false false ∧
    ¬ Feasible false 1 (unitEdge true true) := by
  constructor
  · intro i; cases i <;> simp [out,incoming,unitEdge]
  · rintro ⟨_,t,b,l⟩
    have e := b false
    cases t
    · have c : Closed (unitEdge true true) (fun i => i = true) := by
        intro i j _ h
        cases j <;> simp_all [unitEdge]
      exact Bool.false_ne_true (l _ c true rfl (posrow (v := true) (by simp [unitEdge])))
    · simp [out,incoming,unitEdge] at e

/-- Exact least alphabet size, computed using only finite flow constraints. -/
theorem sharpAlphabet (s : S) (n : ℕ) :
    IsLeast {k : ℕ | ∃ (Y : Type) (_inst : Fintype Y) (E : Path S n → FinDist Y)
      (D : Y → FinDist (Path S n)), Fintype.card Y = k ∧ ∀ P, Recovers s E D P}
      (alphabet s n) := by
  rw [alphabet_eq]
  constructor
  · exact ⟨Report s n,inferInstance,encode s,decode,rfl,lossless s⟩
  · rintro k ⟨Y,inst,E,D,rfl,h⟩
    exact minimal s E D h
end MathEconLib.Examples.MarkovFlow
