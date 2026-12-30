/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.Decision.MarkovGrowth
import Mathlib.Tactic

/-!
# Exact ternary Markov reports

Close the path by its terminal-to-start edge, even for a closed path.
The resulting circulation consists of loops, opposite pairs and at most
one orientation of triangle. The final edge is distinguished by its source.
-/

@[expose] public noncomputable section
namespace MathEconLib.Examples.MarkovFlow.Ternary
open Finset
abbrev V := Fin 3

theorem reaches {M : Table V} {t : V} (b : Balanced M 0 t)
    (A : V → Prop) (c : Closed M A) (h : A 0) : A t := by
  classical
  by_contra nt
  let U := univ.filter A
  have z : ∑ i ∈ U, out M i ≤ ∑ i ∈ U, incoming M i := by
    have eq (i : V) (hi : i ∈ U) : out M i = ∑ j ∈ U, M i j := by
      symm
      apply sum_subset (filter_subset _ _)
      intro j hj e
      by_contra! ne
      exact e (mem_filter.mpr ⟨hj,c i j (mem_filter.mp hi).2 (Nat.pos_of_ne_zero ne)⟩)
    rw [sum_congr rfl eq, sum_comm]
    exact sum_le_sum fun j _ => sum_le_sum_of_subset (filter_subset _ _)
  have e := sum_congr (s₁ := U) rfl (fun i _ => b i)
  simp only [sum_add_distrib,sum_ite_eq'] at e
  have z0 : (0 : V) ∈ U := mem_filter.mpr ⟨mem_univ _,h⟩
  have zt : t ∉ U := fun he => nt (mem_filter.mp he).2
  rw [ite_eq_left z0,ite_eq_right zt] at e
  omega

theorem link_iff {M : Table V} {t : V} (b : Balanced M 0 t) :
    Linked (unitEdge t 0 + M) 0 ↔ Linked M t := by
  constructor
  · intro l A c i ai p
    by_contra nt
    apply nt
    apply reaches b A c
    refine l A ?_ i ai (by rw [row_add]; omega)
    intro u v au e
    have ne : u ≠ t := fun h => nt (h ▸ au)
    exact c u v au (by simpa [unitEdge,ne] using e)
  · intro l A c i ai p
    apply c t 0 _ (by simp [unitEdge])
    by_cases e : i = t
    · exact e ▸ ai
    rw [row_add,ite_eq_right e] at p
    refine l A ?_ i ai (by omega)
    intro u v au e'
    exact c u v au (by simp only [Pi.add_apply]; omega)

structure Code where
  a : ℕ
  b : ℕ
  c : ℕ
  p : ℕ
  q : ℕ
  r : ℕ
  x : ℕ
  y : ℕ

namespace Code
variable (u : Code)

def mat : Table V :=
  ![![u.a,u.p+u.x,u.q+u.y],![u.p+u.y,u.b,u.r+u.x],![u.q+u.x,u.r+u.y,u.c]]

def wt := u.a + u.b + u.c + 2*(u.p+u.q+u.r) + 3*(u.x+u.y)
def normal := u.x = 0 ∨ u.y = 0
def connected := 0 < u.x+u.y ∨
  ((u.p+u.q = 0 → u.r+u.b+u.c = 0) ∧ (u.p+u.r = 0 → u.b = 0) ∧
    (u.q+u.r = 0 → u.c = 0))

theorem mass_eq : mass u.mat = u.wt := by
  simp [mass,out,mat,wt,Fin.sum_univ_succ]
  omega

theorem bal (i : V) : out u.mat i = incoming u.mat i := by
  fin_cases i <;> simp [out,incoming,mat,Fin.sum_univ_succ] <;> omega

theorem link : Linked u.mat 0 ↔ u.connected := by
  constructor
  · intro l
    have h1 := l (fun i => i = 1)
    have h2 := l (fun i => i = 2)
    have h3 := l (fun i => i ≠ 0)
    simp [Closed,Fin.forall_fin_succ,out,mat,Fin.sum_univ_succ] at h1 h2 h3
    unfold connected
    omega
  · intro h A cl i hi p
    by_contra no
    have e01 := cl 1 0
    have e02 := cl 2 0
    have e12 := cl 1 2
    have e21 := cl 2 1
    simp [mat] at e01 e02 e12 e21
    unfold connected at h
    fin_cases i <;> simp [out,mat,Fin.sum_univ_succ] at p hi <;> grind

theorem unique {v : Code} (h : u.normal) (g : v.normal) (e : u.mat = v.mat) : u = v := by
  have f (i j : V) := congrFun (congrFun e i) j
  have a := f 0 0
  have b := f 1 1
  have c := f 2 2
  have p := f 0 1
  have p' := f 1 0
  have q := f 0 2
  have r := f 1 2
  cases u; cases v
  simp [mat,normal] at a b c p p' q r h g
  simp only [Code.mk.injEq]
  omega

theorem exists_code (M : Table V) (h : ∀ i, out M i = incoming M i) :
    ∃ u : Code, u.normal ∧ u.mat = M := by
  let p := min (M 0 1) (M 1 0)
  let x := M 0 1 - p
  let y := M 1 0 - p
  refine ⟨⟨M 0 0,M 1 1,M 2 2,p,M 0 2-y,M 1 2-x,x,y⟩,?_,?_⟩
  · simp only [normal,x,y,p]; omega
  · have a := h 0
    have b := h 1
    simp [out,incoming,Fin.sum_univ_succ] at a b
    funext i j
    fin_cases i <;> fin_cases j <;> simp [mat,x,y,p] <;> omega

def Good (t : V) (n : ℕ) (v : Code) :=
  v.wt = n+1 ∧ v.normal ∧ v.connected ∧ 0 < v.mat t 0

end Code

abbrev GoodPair (n : ℕ) := {p : V × Code // Code.Good p.1 n p.2}

theorem report_equiv (n : ℕ) : Nonempty (GoodPair n ≃ Report (0 : V) n) := by
  have find (P : GoodPair n) : ∃ R : Report (0 : V) n,
      P.val.2.mat = unitEdge P.val.1 0 + R.val := by
    rcases P with ⟨⟨t,u⟩,hw,_,hc,hp⟩
    change 0 < u.mat t 0 at hp
    obtain ⟨M,e⟩ := splitEdge hp
    have b : Balanced M 0 t := by
      intro i
      have h := u.bal i
      rw [e,row_add,col_add] at h
      omega
    have hm := u.mass_eq
    rw [e,mass_add] at hm
    change u.wt = n+1 at hw
    refine ⟨⟨M,by omega,t,b,(link_iff b).mp ?_⟩,e⟩
    rw [← e]
    exact u.link.mpr hc
  choose f hf using find
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
  · intro P Q e
    have b (R : GoodPair n) (i : V) : out (f R).val i +
        (if i = R.val.1 then 1 else 0) = incoming (f R).val i + (if i = 0 then 1 else 0) := by
      have h := R.val.2.bal i
      rw [hf,row_add,col_add] at h
      omega
    have x := b P P.val.1
    have y := b Q P.val.1
    rw [e] at x
    have he : P.val.1 = Q.val.1 := by
      by_contra h
      simp only [ite_true,ite_eq_right h] at x y
      omega
    apply Subtype.ext
    refine Prod.ext he (Code.unique _ P.property.2.1 Q.property.2.1 ?_)
    rw [hf,hf,e,he]
  · intro R
    obtain ⟨m,t,b,l⟩ := R.property
    obtain ⟨u,h,e⟩ := Code.exists_code (unitEdge t 0 + R.val) (by
      intro i
      rw [row_add,col_add]
      have := b i
      omega)
    have ok : Code.Good t n u := by
      refine ⟨?_,h,u.link.mp ?_,?_⟩
      · rw [← u.mass_eq,e,mass_add,m,add_comm]
      · rw [e]; exact (link_iff b).mpr l
      · rw [e]; simp [unitEdge]
    let P : GoodPair n := ⟨(t,u),ok⟩
    refine ⟨P,Subtype.ext ?_⟩
    exact add_left_cancel ((hf P).symm.trans e)


variable {X : Type}

/-- Split a finite count without introducing a probability carrier. -/
theorem cardSplit (P Q : X → Prop) [Finite {x // P x}] :
    Nat.card {x // P x} = Nat.card {x // P x ∧ Q x} +
      Nat.card {x // P x ∧ ¬ Q x} := by
  classical
  let f : {x // P x ∧ Q x} ⊕ {x // P x ∧ ¬ Q x} → {x // P x}
    | .inl a => ⟨a.val,a.property.1⟩
    | .inr a => ⟨a.val,a.property.1⟩
  have h : Function.Bijective f := by
    constructor
    · rintro (⟨a,ha⟩|⟨a,ha⟩) (⟨b,hb⟩|⟨b,hb⟩) e <;>
        simp only [f,Subtype.mk.injEq] at e <;> subst b <;> grind
    · rintro ⟨a,ha⟩
      by_cases q : Q a
      · exact ⟨.inl ⟨a,ha,q⟩,rfl⟩
      · exact ⟨.inr ⟨a,ha,q⟩,rfl⟩
  have : Finite {x // P x ∧ Q x} := Finite.of_injective
    (fun a : {x // P x ∧ Q x} => (⟨a.val,a.property.1⟩ : {x // P x}))
    (by intro a b e; apply Subtype.ext; have w := congrArg Subtype.val e; exact w)
  have : Finite {x // P x ∧ ¬ Q x} := Finite.of_injective
    (fun a : {x // P x ∧ ¬ Q x} => (⟨a.val,a.property.1⟩ : {x // P x}))
    (by intro a b e; apply Subtype.ext; have w := congrArg Subtype.val e; exact w)
  rw [← Nat.card_congr (Equiv.ofBijective f h),Nat.card_sum]

def count (n : ℕ) (t : V) (P : Code → Prop) :=
  Nat.card {u : Code // Code.Good t n u ∧ P u}

theorem countSplit (n : ℕ) (t : V) (P Q : Code → Prop) :
    count n t P = count n t (fun u => P u ∧ Q u) +
      count n t (fun u => P u ∧ ¬ Q u) := by
  obtain ⟨e⟩ := report_equiv n
  have : Finite (GoodPair n) := Finite.of_injective e e.injective
  let f : {u : Code // Code.Good t n u ∧ P u} → GoodPair n :=
    fun u => ⟨(t,u.val),u.property.1⟩
  have : Finite {u : Code // Code.Good t n u ∧ P u} :=
    Finite.of_injective f (by
      intro a b h
      exact Subtype.ext (congrArg (fun q : GoodPair n => q.val.2) h))
  unfold count
  rw [cardSplit _ Q]
  simp only [and_assoc]

def allCodes (_ : Code) : Prop := True

theorem byTerminal (n : ℕ) : alphabet (0 : V) n =
    count n 0 allCodes + count n 1 allCodes + count n 2 allCodes := by
  obtain ⟨e⟩ := report_equiv n
  have : Finite (GoodPair n) := Finite.of_injective e e.injective
  let F (t : V) := {u : Code // Code.Good t n u ∧ allCodes u}
  have ff (t : V) : Finite (F t) :=
    Finite.of_injective (fun u : F t => (⟨(t,u.val),u.property.1⟩ : GoodPair n))
      (by intro a b h; exact Subtype.ext (congrArg (fun q : GoodPair n => q.val.2) h))
  let f : (F 0 ⊕ F 1) ⊕ F 2 → GoodPair n
    | .inl (.inl u) => ⟨(0,u.val),u.property.1⟩
    | .inl (.inr u) => ⟨(1,u.val),u.property.1⟩
    | .inr u => ⟨(2,u.val),u.property.1⟩
  have h : Function.Bijective f := by
    constructor
    · rintro ((⟨a,ha⟩|⟨a,ha⟩)|⟨a,ha⟩) ((⟨b,hb⟩|⟨b,hb⟩)|⟨b,hb⟩) e' <;>
        simp [f] at e' ⊢ <;> subst b <;> rfl
    · rintro ⟨⟨t,u⟩,h⟩
      fin_cases t
      · exact ⟨.inl (.inl ⟨u,h,trivial⟩),rfl⟩
      · exact ⟨.inl (.inr ⟨u,h,trivial⟩),rfl⟩
      · exact ⟨.inr ⟨u,h,trivial⟩,rfl⟩
  have : Finite (F 0) := ff 0
  have : Finite (F 1) := ff 1
  have : Finite (F 2) := ff 2
  rw [alphabet_eq,← Nat.card_eq_fintype_card,← Nat.card_congr e,
    ← Nat.card_congr (Equiv.ofBijective f h),Nat.card_sum,Nat.card_sum]
  rfl

def ways (f : X → ℕ) (s n : ℕ) := Nat.card {x : X // f x + s = n}
def extend (w : ℕ) (f : X → ℕ) (x : ℕ × X) := w * x.1 + f x.2

theorem waysShift (f : X → ℕ) (s n : ℕ) : ways f s (n+s) = ways f 0 n := by
  simp [ways]

theorem waysSmall (f : X → ℕ) (s n : ℕ) (h : n < s) : ways f s n = 0 := by
  have : IsEmpty {x : X // f x + s = n} := ⟨fun x => by have := x.property; omega⟩
  unfold ways
  simp

def Proper (f : X → ℕ) := ∀ n : ℕ, Finite {x : X // f x ≤ n}
theorem properExtend {f : X → ℕ} (hf : Proper f) {w : ℕ} (hw : 0 < w) :
    Proper (extend w f) := by
  intro n
  have : Finite {x : X // f x ≤ n} := hf n
  let g : {x : ℕ × X // extend w f x ≤ n} → Fin (n+1) × {x : X // f x ≤ n} :=
    fun x => by
      have h := x.property
      unfold extend at h
      have := Nat.mul_le_mul_right x.val.1 (show 1 ≤ w from hw)
      exact (⟨x.val.1,by simp only [one_mul] at this; omega⟩,⟨x.val.2,by omega⟩)
  apply Finite.of_injective g
  intro a b h
  exact Subtype.ext (Prod.ext (congrArg (fun x => x.1.val) h) (congrArg (fun x => x.2.val) h))

theorem waysRec {f : X → ℕ} (hf : Proper f) {w : ℕ} (hw : 0 < w) (n : ℕ) :
    ways (extend w f) 0 n = ways f 0 n + ways (extend w f) w n := by
  have : Finite {x // extend w f x ≤ n} := properExtend hf hw n
  have : Finite {x // extend w f x + 0 = n} := Finite.of_injective
    (fun x : {x // extend w f x + 0 = n} => (⟨x.val,le_of_eq x.property⟩ :
      {x // extend w f x ≤ n}))
      (by intro a b h; apply Subtype.ext; have w := congrArg Subtype.val h; exact w)
  unfold ways
  rw [cardSplit _ (fun x => x.1 = 0)]
  congr 1
  · symm
    apply Nat.card_congr
    refine Equiv.ofBijective (fun x => ⟨(0,x.val),by simpa [extend] using x.property,rfl⟩) ?_
    constructor
    · intro a b h
      exact Subtype.ext (congrArg (fun x => x.val.2) h)
    · rintro ⟨⟨i,x⟩,h,hi⟩
      change i = 0 at hi
      subst i
      exact ⟨⟨x,by simpa [extend] using h⟩,rfl⟩
  · symm
    apply Nat.card_congr
    refine Equiv.ofBijective (fun x => ⟨(x.val.1+1,x.val.2),?_,Nat.succ_ne_zero _⟩) ?_
    · have h := x.property
      simp only [extend,mul_add,mul_one,add_zero] at h ⊢
      omega
    · constructor
      · rintro ⟨⟨i,x⟩,h⟩ ⟨⟨j,y⟩,g⟩ e
        simpa using e
      · rintro ⟨⟨_|i,x⟩,h,hi⟩
        · exact (hi rfl).elim
        · refine ⟨⟨(i,x),?_⟩,rfl⟩
          simp only [extend,Nat.mul_succ,add_zero] at h ⊢
          omega

def w1 (a : ℕ) := a
def w2 := extend 1 w1
def w3 := extend 2 w2
def w4 := extend 1 w3
def w5 := extend 2 w4
def w6 := extend 2 w5
def w7 := extend 3 w6

theorem proper1 : Proper w1 := by
  intro n
  exact Finite.of_injective (fun x : {i // w1 i ≤ n} => (⟨x.val,Nat.lt_succ_of_le x.property⟩ :
    Fin (n+1))) (by intro a b h; exact Subtype.ext (congrArg Fin.val h))
theorem proper2 : Proper w2 := properExtend proper1 (by decide : 0 < 1)
theorem proper3 : Proper w3 := properExtend proper2 (by decide : 0 < 2)
theorem proper4 : Proper w4 := properExtend proper3 (by decide : 0 < 1)
theorem proper5 : Proper w5 := properExtend proper4 (by decide : 0 < 2)
theorem proper6 : Proper w6 := properExtend proper5 (by decide : 0 < 2)
theorem proper7 : Proper w7 := properExtend proper6 (by decide : 0 < 3)

private theorem piece1 (n : ℕ) : count n 0 (fun u : Code => allCodes u ∧
        (0 < u.x)) = ways w7 3 n := by
  unfold count ways
  symm
  apply Nat.card_congr
  let f : {d // w7 d + 3 = n} → {u // Code.Good 0 n u ∧ (fun u : Code => allCodes u ∧
        (0 < u.x)) u} := by
    rintro ⟨⟨d0,d1,d2,d3,d4,d5,d6⟩,h⟩
    refine ⟨⟨d6+1,d5,d3,d1,d2,d4,d0+1,0⟩,?_⟩
    simp [Code.Good,Code.wt,Code.normal,Code.connected,Code.mat,allCodes,
          w7,w6,w5,w4,w3,w2,w1,extend] at h ⊢; omega
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨⟨d0,d1,d2,d3,d4,d5,d6⟩,_⟩ ⟨⟨d0',d1',d2',d3',d4',d5',d6'⟩,_⟩ e
    simp [f] at e ⊢; omega
  · rintro ⟨⟨a,b,c,p,q,r,x,y⟩,h⟩
    refine ⟨⟨(x-1,p,q,c,r,b,a-1),?_⟩,?_⟩
    · simp [Code.Good,Code.wt,Code.normal,Code.connected,Code.mat,allCodes,
          w7,w6,w5,w4,w3,w2,w1,extend] at h ⊢; omega
    · apply Subtype.ext
      simp [f,Code.Good,Code.normal,Code.connected,Code.mat,allCodes] at h ⊢; omega

private theorem piece2 (n : ℕ) : count n 0 (fun u : Code => (allCodes u ∧ ¬ (0 < u.x)) ∧
        (0 < u.y)) = ways w7 3 n := by
  unfold count ways
  symm
  apply Nat.card_congr
  let f : {d // w7 d + 3 = n} → {u // Code.Good 0 n u ∧ (fun u : Code => (allCodes u ∧ ¬
        (0 < u.x)) ∧ (0 < u.y)) u} := by
    rintro ⟨⟨d0,d1,d2,d3,d4,d5,d6⟩,h⟩
    refine ⟨⟨d6+1,d5,d3,d1,d2,d4,0,d0+1⟩,?_⟩
    simp [Code.Good,Code.wt,Code.normal,Code.connected,Code.mat,allCodes,
          w7,w6,w5,w4,w3,w2,w1,extend] at h ⊢; omega
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨⟨d0,d1,d2,d3,d4,d5,d6⟩,_⟩ ⟨⟨d0',d1',d2',d3',d4',d5',d6'⟩,_⟩ e
    simp [f] at e ⊢; omega
  · rintro ⟨⟨a,b,c,p,q,r,x,y⟩,h⟩
    refine ⟨⟨(y-1,p,q,c,r,b,a-1),?_⟩,?_⟩
    · simp [Code.Good,Code.wt,Code.normal,Code.connected,Code.mat,allCodes,
          w7,w6,w5,w4,w3,w2,w1,extend] at h ⊢; omega
    · apply Subtype.ext
      simp [f,Code.Good,Code.normal,Code.connected,Code.mat,allCodes] at h ⊢; omega

private theorem piece3 (n : ℕ) : count n 0 (fun u : Code => (fun u : Code =>
        (fun u : Code => (allCodes u ∧ ¬ (0 < u.x)) ∧ ¬ (0 < u.y)) u ∧ (0 < u.p)) u ∧
        (0 < u.q)) = ways w6 4 n := by
  unfold count ways
  symm
  apply Nat.card_congr
  let f : {d // w6 d + 4 = n} → {u // Code.Good 0 n u ∧ (fun u : Code => (fun u : Code
        => (fun u : Code => (allCodes u ∧ ¬ (0 < u.x)) ∧ ¬ (0 < u.y)) u ∧ (0 < u.p)) u ∧
        (0 < u.q)) u} := by
    rintro ⟨⟨d0,d1,d2,d3,d4,d5⟩,h⟩
    refine ⟨⟨d5+1,d4,d2,d0+1,d1+1,d3,0,0⟩,?_⟩
    simp [Code.Good,Code.wt,Code.normal,Code.connected,Code.mat,allCodes,
          w6,w5,w4,w3,w2,w1,extend] at h ⊢; omega
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨⟨d0,d1,d2,d3,d4,d5⟩,_⟩ ⟨⟨d0',d1',d2',d3',d4',d5'⟩,_⟩ e
    simp [f] at e ⊢; omega
  · rintro ⟨⟨a,b,c,p,q,r,x,y⟩,h⟩
    refine ⟨⟨(p-1,q-1,c,r,b,a-1),?_⟩,?_⟩
    · simp [Code.Good,Code.wt,Code.normal,Code.connected,Code.mat,allCodes,
          w6,w5,w4,w3,w2,w1,extend] at h ⊢; omega
    · apply Subtype.ext
      simp [f,Code.Good,Code.normal,Code.connected,Code.mat,allCodes] at h ⊢; omega

private theorem piece4 (n : ℕ) : count n 0 (fun u : Code => (fun u : Code =>
        (fun u : Code => (fun u : Code => (allCodes u ∧ ¬ (0 < u.x)) ∧ ¬ (0 < u.y)) u ∧
        (0 < u.p)) u ∧ ¬ (0 < u.q)) u ∧ (0 < u.r)) = ways w5 4 n := by
  unfold count ways
  symm
  apply Nat.card_congr
  let f : {d // w5 d + 4 = n} → {u // Code.Good 0 n u ∧ (fun u : Code => (fun u : Code
        => (fun u : Code => (fun u : Code => (allCodes u ∧ ¬ (0 < u.x)) ∧ ¬ (0 < u.y)) u
        ∧ (0 < u.p)) u ∧ ¬ (0 < u.q)) u ∧ (0 < u.r)) u} := by
    rintro ⟨⟨d0,d1,d2,d3,d4⟩,h⟩
    refine ⟨⟨d4+1,d3,d1,d0+1,0,d2+1,0,0⟩,?_⟩
    simp [Code.Good,Code.wt,Code.normal,Code.connected,Code.mat,allCodes,
          w5,w4,w3,w2,w1,extend] at h ⊢; omega
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨⟨d0,d1,d2,d3,d4⟩,_⟩ ⟨⟨d0',d1',d2',d3',d4'⟩,_⟩ e
    simp [f] at e ⊢; omega
  · rintro ⟨⟨a,b,c,p,q,r,x,y⟩,h⟩
    refine ⟨⟨(p-1,c,r-1,b,a-1),?_⟩,?_⟩
    · simp [Code.Good,Code.wt,Code.normal,Code.connected,Code.mat,allCodes,
          w5,w4,w3,w2,w1,extend] at h ⊢; omega
    · apply Subtype.ext
      simp [f,Code.Good,Code.normal,Code.connected,Code.mat,allCodes] at h ⊢; omega

private theorem piece5 (n : ℕ) : count n 0 (fun u : Code => (fun u : Code =>
        (fun u : Code => (fun u : Code => (allCodes u ∧ ¬ (0 < u.x)) ∧ ¬ (0 < u.y)) u ∧
        (0 < u.p)) u ∧ ¬ (0 < u.q)) u ∧ ¬ (0 < u.r)) = ways w3 2 n := by
  unfold count ways
  symm
  apply Nat.card_congr
  let f : {d // w3 d + 2 = n} → {u // Code.Good 0 n u ∧ (fun u : Code => (fun u : Code
        => (fun u : Code => (fun u : Code => (allCodes u ∧ ¬ (0 < u.x)) ∧ ¬ (0 < u.y)) u
        ∧ (0 < u.p)) u ∧ ¬ (0 < u.q)) u ∧ ¬ (0 < u.r)) u} := by
    rintro ⟨⟨d0,d1,d2⟩,h⟩
    refine ⟨⟨d2+1,d1,0,d0+1,0,0,0,0⟩,?_⟩
    simp [Code.Good,Code.wt,Code.normal,Code.connected,Code.mat,allCodes,
          w3,w2,w1,extend] at h ⊢; omega
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨⟨d0,d1,d2⟩,_⟩ ⟨⟨d0',d1',d2'⟩,_⟩ e
    simp [f] at e ⊢; omega
  · rintro ⟨⟨a,b,c,p,q,r,x,y⟩,h⟩
    refine ⟨⟨(p-1,b,a-1),?_⟩,?_⟩
    · simp [Code.Good,Code.wt,Code.normal,Code.connected,Code.mat,allCodes,
          w3,w2,w1,extend] at h ⊢; omega
    · apply Subtype.ext
      simp [f,Code.Good,Code.normal,Code.connected,Code.mat,allCodes] at h ⊢; omega

private theorem part6 (n : ℕ) : count n 0 (fun u : Code => (fun u : Code =>
        (fun u : Code => (allCodes u ∧ ¬ (0 < u.x)) ∧ ¬ (0 < u.y)) u ∧ (0 < u.p)) u ∧ ¬
        (0 < u.q)) =
    (ways w5 4 n + ways w3 2 n) := by
  rw [countSplit n 0 (fun u : Code => (fun u : Code => (fun u : Code => (allCodes u ∧ ¬
        (0 < u.x)) ∧ ¬ (0 < u.y)) u ∧ (0 < u.p)) u ∧ ¬ (0 < u.q)) (fun u : Code
        => 0 < u.r), piece4, piece5]

private theorem part7 (n : ℕ) : count n 0 (fun u : Code => (fun u : Code => (allCodes u
        ∧ ¬ (0 < u.x)) ∧ ¬ (0 < u.y)) u ∧ (0 < u.p)) =
    (ways w6 4 n + (ways w5 4 n + ways w3 2 n)) := by
  rw [countSplit n 0 (fun u : Code => (fun u : Code => (allCodes u ∧ ¬ (0 < u.x)) ∧ ¬
        (0 < u.y)) u ∧ (0 < u.p)) (fun u : Code => 0 < u.q), piece3, part6]

private theorem piece8 (n : ℕ) : count n 0 (fun u : Code => (fun u : Code =>
        (fun u : Code => (fun u : Code => (allCodes u ∧ ¬ (0 < u.x)) ∧ ¬ (0 < u.y)) u
        ∧ ¬ (0 < u.p)) u ∧ (0 < u.q)) u ∧ (0 < u.r)) = ways w5 4 n := by
  unfold count ways
  symm
  apply Nat.card_congr
  let f : {d // w5 d + 4 = n} → {u // Code.Good 0 n u ∧ (fun u : Code => (fun u : Code
        => (fun u : Code => (fun u : Code => (allCodes u ∧ ¬ (0 < u.x)) ∧ ¬ (0 < u.y)) u
        ∧ ¬ (0 < u.p)) u ∧ (0 < u.q)) u ∧ (0 < u.r)) u} := by
    rintro ⟨⟨d0,d1,d2,d3,d4⟩,h⟩
    refine ⟨⟨d4+1,d3,d1,0,d0+1,d2+1,0,0⟩,?_⟩
    simp [Code.Good,Code.wt,Code.normal,Code.connected,Code.mat,allCodes,
          w5,w4,w3,w2,w1,extend] at h ⊢; omega
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨⟨d0,d1,d2,d3,d4⟩,_⟩ ⟨⟨d0',d1',d2',d3',d4'⟩,_⟩ e
    simp [f] at e ⊢; omega
  · rintro ⟨⟨a,b,c,p,q,r,x,y⟩,h⟩
    refine ⟨⟨(q-1,c,r-1,b,a-1),?_⟩,?_⟩
    · simp [Code.Good,Code.wt,Code.normal,Code.connected,Code.mat,allCodes,
          w5,w4,w3,w2,w1,extend] at h ⊢; omega
    · apply Subtype.ext
      simp [f,Code.Good,Code.normal,Code.connected,Code.mat,allCodes] at h ⊢; omega

private theorem piece9 (n : ℕ) : count n 0 (fun u : Code => (fun u : Code =>
        (fun u : Code => (fun u : Code => (allCodes u ∧ ¬ (0 < u.x)) ∧ ¬ (0 < u.y)) u
        ∧ ¬ (0 < u.p)) u ∧ (0 < u.q)) u ∧ ¬ (0 < u.r)) = ways w3 2 n := by
  unfold count ways
  symm
  apply Nat.card_congr
  let f : {d // w3 d + 2 = n} → {u // Code.Good 0 n u ∧ (fun u : Code => (fun u : Code
        => (fun u : Code => (fun u : Code => (allCodes u ∧ ¬ (0 < u.x)) ∧ ¬ (0 < u.y)) u
        ∧ ¬ (0 < u.p)) u ∧ (0 < u.q)) u ∧ ¬ (0 < u.r)) u} := by
    rintro ⟨⟨d0,d1,d2⟩,h⟩
    refine ⟨⟨d2+1,0,d1,0,d0+1,0,0,0⟩,?_⟩
    simp [Code.Good,Code.wt,Code.normal,Code.connected,Code.mat,allCodes,
          w3,w2,w1,extend] at h ⊢; omega
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨⟨d0,d1,d2⟩,_⟩ ⟨⟨d0',d1',d2'⟩,_⟩ e
    simp [f] at e ⊢; omega
  · rintro ⟨⟨a,b,c,p,q,r,x,y⟩,h⟩
    refine ⟨⟨(q-1,c,a-1),?_⟩,?_⟩
    · simp [Code.Good,Code.wt,Code.normal,Code.connected,Code.mat,allCodes,
          w3,w2,w1,extend] at h ⊢; omega
    · apply Subtype.ext
      simp [f,Code.Good,Code.normal,Code.connected,Code.mat,allCodes] at h ⊢; omega

private theorem part10 (n : ℕ) : count n 0 (fun u : Code => (fun u : Code =>
        (fun u : Code => (allCodes u ∧ ¬ (0 < u.x)) ∧ ¬ (0 < u.y)) u ∧ ¬ (0 < u.p)) u ∧
        (0 < u.q)) =
    (ways w5 4 n + ways w3 2 n) := by
  rw [countSplit n 0 (fun u : Code => (fun u : Code => (fun u : Code => (allCodes u ∧ ¬
        (0 < u.x)) ∧ ¬ (0 < u.y)) u ∧ ¬ (0 < u.p)) u ∧ (0 < u.q)) (fun u : Code
        => 0 < u.r), piece8, piece9]

private theorem piece11 (n : ℕ) : count n 0 (fun u : Code => (fun u : Code =>
        (fun u : Code => (allCodes u ∧ ¬ (0 < u.x)) ∧ ¬ (0 < u.y)) u ∧ ¬ (0 < u.p)) u
        ∧ ¬ (0 < u.q)) = ways w1 0 n := by
  unfold count ways
  symm
  apply Nat.card_congr
  let f : {d // w1 d + 0 = n} → {u // Code.Good 0 n u ∧ (fun u : Code => (fun u : Code
        => (fun u : Code => (allCodes u ∧ ¬ (0 < u.x)) ∧ ¬ (0 < u.y)) u ∧ ¬ (0 < u.p)) u
        ∧ ¬ (0 < u.q)) u} := by
    rintro ⟨d0,h⟩
    refine ⟨⟨d0+1,0,0,0,0,0,0,0⟩,?_⟩
    simp [Code.Good,Code.wt,Code.normal,Code.connected,Code.mat,allCodes,w1] at h ⊢; omega
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨d0,_⟩ ⟨d0',_⟩ e
    simp [f] at e ⊢; omega
  · rintro ⟨⟨a,b,c,p,q,r,x,y⟩,h⟩
    refine ⟨⟨a-1,?_⟩,?_⟩
    · simp [Code.Good,Code.wt,Code.normal,Code.connected,Code.mat,allCodes,w1] at h ⊢; omega
    · apply Subtype.ext
      simp [f,Code.Good,Code.normal,Code.connected,Code.mat,allCodes] at h ⊢; omega

private theorem part12 (n : ℕ) : count n 0 (fun u : Code => (fun u : Code => (allCodes u
        ∧ ¬ (0 < u.x)) ∧ ¬ (0 < u.y)) u ∧ ¬ (0 < u.p)) =
    ((ways w5 4 n + ways w3 2 n) + ways w1 0 n) := by
  rw [countSplit n 0 (fun u : Code => (fun u : Code => (allCodes u ∧ ¬ (0 < u.x)) ∧ ¬
        (0 < u.y)) u ∧ ¬ (0 < u.p)) (fun u : Code => 0 < u.q), part10, piece11]

private theorem part13 (n : ℕ) : count n 0 (fun u : Code => (allCodes u ∧ ¬ (0 < u.x))
        ∧ ¬ (0 < u.y)) =
    ((ways w6 4 n + (ways w5 4 n + ways w3 2 n)) + ((ways w5 4 n + ways w3 2 n)
        + ways w1 0 n)) := by
  rw [countSplit n 0 (fun u : Code => (allCodes u ∧ ¬ (0 < u.x)) ∧ ¬ (0 < u.y))
        (fun u : Code => 0 < u.p), part7, part12]

private theorem part14 (n : ℕ) : count n 0 (fun u : Code => allCodes u ∧ ¬ (0 < u.x)) =
    (ways w7 3 n + ((ways w6 4 n + (ways w5 4 n + ways w3 2 n)) + ((ways w5 4 n
        + ways w3 2 n) + ways w1 0 n))) := by
  rw [countSplit n 0 (fun u : Code => allCodes u ∧ ¬ (0 < u.x)) (fun u : Code
        => 0 < u.y), piece2, part13]

theorem terminal0 (n : ℕ) : count n 0 (allCodes) =
    (ways w7 3 n + (ways w7 3 n + ((ways w6 4 n + (ways w5 4 n + ways w3 2 n))
        + ((ways w5 4 n + ways w3 2 n) + ways w1 0 n)))) := by
  rw [countSplit n 0 (allCodes) (fun u : Code => 0 < u.x), piece1, part14]

private theorem piece16 (n : ℕ) : count n 1 (fun u : Code => allCodes u ∧
        (0 < u.x)) = ways w7 4 n := by
  unfold count ways
  symm
  apply Nat.card_congr
  let f : {d // w7 d + 4 = n} → {u // Code.Good 1 n u ∧ (fun u : Code => allCodes u ∧
        (0 < u.x)) u} := by
    rintro ⟨⟨d0,d1,d2,d3,d4,d5,d6⟩,h⟩
    refine ⟨⟨d6,d5,d3,d1+1,d2,d4,d0+1,0⟩,?_⟩
    simp [Code.Good,Code.wt,Code.normal,Code.connected,Code.mat,allCodes,
          w7,w6,w5,w4,w3,w2,w1,extend] at h ⊢; omega
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨⟨d0,d1,d2,d3,d4,d5,d6⟩,_⟩ ⟨⟨d0',d1',d2',d3',d4',d5',d6'⟩,_⟩ e
    simp [f] at e ⊢; omega
  · rintro ⟨⟨a,b,c,p,q,r,x,y⟩,h⟩
    refine ⟨⟨(x-1,p-1,q,c,r,b,a),?_⟩,?_⟩
    · simp [Code.Good,Code.wt,Code.normal,Code.connected,Code.mat,allCodes,
          w7,w6,w5,w4,w3,w2,w1,extend] at h ⊢; omega
    · apply Subtype.ext
      simp [f,Code.Good,Code.normal,Code.connected,Code.mat,allCodes] at h ⊢; omega

private theorem piece17 (n : ℕ) : count n 1 (fun u : Code => (allCodes u ∧ ¬ (0 < u.x))
        ∧ (0 < u.y)) = ways w7 2 n := by
  unfold count ways
  symm
  apply Nat.card_congr
  let f : {d // w7 d + 2 = n} → {u // Code.Good 1 n u ∧ (fun u : Code => (allCodes u ∧ ¬
        (0 < u.x)) ∧ (0 < u.y)) u} := by
    rintro ⟨⟨d0,d1,d2,d3,d4,d5,d6⟩,h⟩
    refine ⟨⟨d6,d5,d3,d1,d2,d4,0,d0+1⟩,?_⟩
    simp [Code.Good,Code.wt,Code.normal,Code.connected,Code.mat,allCodes,
          w7,w6,w5,w4,w3,w2,w1,extend] at h ⊢; omega
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨⟨d0,d1,d2,d3,d4,d5,d6⟩,_⟩ ⟨⟨d0',d1',d2',d3',d4',d5',d6'⟩,_⟩ e
    simp [f] at e ⊢; omega
  · rintro ⟨⟨a,b,c,p,q,r,x,y⟩,h⟩
    refine ⟨⟨(y-1,p,q,c,r,b,a),?_⟩,?_⟩
    · simp [Code.Good,Code.wt,Code.normal,Code.connected,Code.mat,allCodes,
          w7,w6,w5,w4,w3,w2,w1,extend] at h ⊢; omega
    · apply Subtype.ext
      simp [f,Code.Good,Code.normal,Code.connected,Code.mat,allCodes] at h ⊢; omega

private theorem piece18 (n : ℕ) : count n 1 (fun u : Code => (fun u : Code =>
        (allCodes u ∧ ¬ (0 < u.x)) ∧ ¬ (0 < u.y)) u ∧ (0 < u.q)) = ways w6 3 n := by
  unfold count ways
  symm
  apply Nat.card_congr
  let f : {d // w6 d + 3 = n} → {u // Code.Good 1 n u ∧ (fun u : Code => (fun u : Code
        => (allCodes u ∧ ¬ (0 < u.x)) ∧ ¬ (0 < u.y)) u ∧ (0 < u.q)) u} := by
    rintro ⟨⟨d0,d1,d2,d3,d4,d5⟩,h⟩
    refine ⟨⟨d5,d4,d2,d0+1,d1+1,d3,0,0⟩,?_⟩
    simp [Code.Good,Code.wt,Code.normal,Code.connected,Code.mat,allCodes,
          w6,w5,w4,w3,w2,w1,extend] at h ⊢; omega
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨⟨d0,d1,d2,d3,d4,d5⟩,_⟩ ⟨⟨d0',d1',d2',d3',d4',d5'⟩,_⟩ e
    simp [f] at e ⊢; omega
  · rintro ⟨⟨a,b,c,p,q,r,x,y⟩,h⟩
    refine ⟨⟨(p-1,q-1,c,r,b,a),?_⟩,?_⟩
    · simp [Code.Good,Code.wt,Code.normal,Code.connected,Code.mat,allCodes,
          w6,w5,w4,w3,w2,w1,extend] at h ⊢; omega
    · apply Subtype.ext
      simp [f,Code.Good,Code.normal,Code.connected,Code.mat,allCodes] at h ⊢; omega

private theorem piece19 (n : ℕ) : count n 1 (fun u : Code => (fun u : Code =>
        (fun u : Code => (allCodes u ∧ ¬ (0 < u.x)) ∧ ¬ (0 < u.y)) u ∧ ¬ (0 < u.q)) u ∧
        (0 < u.r)) = ways w5 3 n := by
  unfold count ways
  symm
  apply Nat.card_congr
  let f : {d // w5 d + 3 = n} → {u // Code.Good 1 n u ∧ (fun u : Code => (fun u : Code
        => (fun u : Code => (allCodes u ∧ ¬ (0 < u.x)) ∧ ¬ (0 < u.y)) u ∧ ¬ (0 < u.q)) u
        ∧ (0 < u.r)) u} := by
    rintro ⟨⟨d0,d1,d2,d3,d4⟩,h⟩
    refine ⟨⟨d4,d3,d1,d0+1,0,d2+1,0,0⟩,?_⟩
    simp [Code.Good,Code.wt,Code.normal,Code.connected,Code.mat,allCodes,
          w5,w4,w3,w2,w1,extend] at h ⊢; omega
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨⟨d0,d1,d2,d3,d4⟩,_⟩ ⟨⟨d0',d1',d2',d3',d4'⟩,_⟩ e
    simp [f] at e ⊢; omega
  · rintro ⟨⟨a,b,c,p,q,r,x,y⟩,h⟩
    refine ⟨⟨(p-1,c,r-1,b,a),?_⟩,?_⟩
    · simp [Code.Good,Code.wt,Code.normal,Code.connected,Code.mat,allCodes,
          w5,w4,w3,w2,w1,extend] at h ⊢; omega
    · apply Subtype.ext
      simp [f,Code.Good,Code.normal,Code.connected,Code.mat,allCodes] at h ⊢; omega

private theorem piece20 (n : ℕ) : count n 1 (fun u : Code => (fun u : Code =>
        (fun u : Code => (allCodes u ∧ ¬ (0 < u.x)) ∧ ¬ (0 < u.y)) u ∧ ¬ (0 < u.q)) u
        ∧ ¬ (0 < u.r)) = ways w3 1 n := by
  unfold count ways
  symm
  apply Nat.card_congr
  let f : {d // w3 d + 1 = n} → {u // Code.Good 1 n u ∧ (fun u : Code => (fun u : Code
        => (fun u : Code => (allCodes u ∧ ¬ (0 < u.x)) ∧ ¬ (0 < u.y)) u ∧ ¬ (0 < u.q)) u
        ∧ ¬ (0 < u.r)) u} := by
    rintro ⟨⟨d0,d1,d2⟩,h⟩
    refine ⟨⟨d2,d1,0,d0+1,0,0,0,0⟩,?_⟩
    simp [Code.Good,Code.wt,Code.normal,Code.connected,Code.mat,allCodes,
          w3,w2,w1,extend] at h ⊢; omega
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨⟨d0,d1,d2⟩,_⟩ ⟨⟨d0',d1',d2'⟩,_⟩ e
    simp [f] at e ⊢; omega
  · rintro ⟨⟨a,b,c,p,q,r,x,y⟩,h⟩
    refine ⟨⟨(p-1,b,a),?_⟩,?_⟩
    · simp [Code.Good,Code.wt,Code.normal,Code.connected,Code.mat,allCodes,
          w3,w2,w1,extend] at h ⊢; omega
    · apply Subtype.ext
      simp [f,Code.Good,Code.normal,Code.connected,Code.mat,allCodes] at h ⊢; omega

private theorem part21 (n : ℕ) : count n 1 (fun u : Code => (fun u : Code => (allCodes u
        ∧ ¬ (0 < u.x)) ∧ ¬ (0 < u.y)) u ∧ ¬ (0 < u.q)) =
    (ways w5 3 n + ways w3 1 n) := by
  rw [countSplit n 1 (fun u : Code => (fun u : Code => (allCodes u ∧ ¬ (0 < u.x)) ∧ ¬
        (0 < u.y)) u ∧ ¬ (0 < u.q)) (fun u : Code => 0 < u.r), piece19, piece20]

private theorem part22 (n : ℕ) : count n 1 (fun u : Code => (allCodes u ∧ ¬ (0 < u.x))
        ∧ ¬ (0 < u.y)) =
    (ways w6 3 n + (ways w5 3 n + ways w3 1 n)) := by
  rw [countSplit n 1 (fun u : Code => (allCodes u ∧ ¬ (0 < u.x)) ∧ ¬ (0 < u.y))
        (fun u : Code => 0 < u.q), piece18, part21]

private theorem part23 (n : ℕ) : count n 1 (fun u : Code => allCodes u ∧ ¬ (0 < u.x)) =
    (ways w7 2 n + (ways w6 3 n + (ways w5 3 n + ways w3 1 n))) := by
  rw [countSplit n 1 (fun u : Code => allCodes u ∧ ¬ (0 < u.x)) (fun u : Code
        => 0 < u.y), piece17, part22]

theorem terminal1 (n : ℕ) : count n 1 (allCodes) =
    (ways w7 4 n + (ways w7 2 n + (ways w6 3 n + (ways w5 3 n + ways w3 1 n)))) := by
  rw [countSplit n 1 (allCodes) (fun u : Code => 0 < u.x), piece16, part23]

private theorem piece25 (n : ℕ) : count n 2 (fun u : Code => allCodes u ∧
        (0 < u.x)) = ways w7 2 n := by
  unfold count ways
  symm
  apply Nat.card_congr
  let f : {d // w7 d + 2 = n} → {u // Code.Good 2 n u ∧ (fun u : Code => allCodes u ∧
        (0 < u.x)) u} := by
    rintro ⟨⟨d0,d1,d2,d3,d4,d5,d6⟩,h⟩
    refine ⟨⟨d6,d5,d3,d1,d2,d4,d0+1,0⟩,?_⟩
    simp [Code.Good,Code.wt,Code.normal,Code.connected,Code.mat,allCodes,
          w7,w6,w5,w4,w3,w2,w1,extend] at h ⊢; omega
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨⟨d0,d1,d2,d3,d4,d5,d6⟩,_⟩ ⟨⟨d0',d1',d2',d3',d4',d5',d6'⟩,_⟩ e
    simp [f] at e ⊢; omega
  · rintro ⟨⟨a,b,c,p,q,r,x,y⟩,h⟩
    refine ⟨⟨(x-1,p,q,c,r,b,a),?_⟩,?_⟩
    · simp [Code.Good,Code.wt,Code.normal,Code.connected,Code.mat,allCodes,
          w7,w6,w5,w4,w3,w2,w1,extend] at h ⊢; omega
    · apply Subtype.ext
      simp [f,Code.Good,Code.normal,Code.connected,Code.mat,allCodes] at h ⊢; omega

private theorem piece26 (n : ℕ) : count n 2 (fun u : Code => (allCodes u ∧ ¬ (0 < u.x))
        ∧ (0 < u.y)) = ways w7 4 n := by
  unfold count ways
  symm
  apply Nat.card_congr
  let f : {d // w7 d + 4 = n} → {u // Code.Good 2 n u ∧ (fun u : Code => (allCodes u ∧ ¬
        (0 < u.x)) ∧ (0 < u.y)) u} := by
    rintro ⟨⟨d0,d1,d2,d3,d4,d5,d6⟩,h⟩
    refine ⟨⟨d6,d5,d3,d1,d2+1,d4,0,d0+1⟩,?_⟩
    simp [Code.Good,Code.wt,Code.normal,Code.connected,Code.mat,allCodes,
          w7,w6,w5,w4,w3,w2,w1,extend] at h ⊢; omega
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨⟨d0,d1,d2,d3,d4,d5,d6⟩,_⟩ ⟨⟨d0',d1',d2',d3',d4',d5',d6'⟩,_⟩ e
    simp [f] at e ⊢; omega
  · rintro ⟨⟨a,b,c,p,q,r,x,y⟩,h⟩
    refine ⟨⟨(y-1,p,q-1,c,r,b,a),?_⟩,?_⟩
    · simp [Code.Good,Code.wt,Code.normal,Code.connected,Code.mat,allCodes,
          w7,w6,w5,w4,w3,w2,w1,extend] at h ⊢; omega
    · apply Subtype.ext
      simp [f,Code.Good,Code.normal,Code.connected,Code.mat,allCodes] at h ⊢; omega

private theorem piece27 (n : ℕ) : count n 2 (fun u : Code => (fun u : Code =>
        (allCodes u ∧ ¬ (0 < u.x)) ∧ ¬ (0 < u.y)) u ∧ (0 < u.p)) = ways w6 3 n := by
  unfold count ways
  symm
  apply Nat.card_congr
  let f : {d // w6 d + 3 = n} → {u // Code.Good 2 n u ∧ (fun u : Code => (fun u : Code
        => (allCodes u ∧ ¬ (0 < u.x)) ∧ ¬ (0 < u.y)) u ∧ (0 < u.p)) u} := by
    rintro ⟨⟨d0,d1,d2,d3,d4,d5⟩,h⟩
    refine ⟨⟨d5,d4,d2,d0+1,d1+1,d3,0,0⟩,?_⟩
    simp [Code.Good,Code.wt,Code.normal,Code.connected,Code.mat,allCodes,
          w6,w5,w4,w3,w2,w1,extend] at h ⊢; omega
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨⟨d0,d1,d2,d3,d4,d5⟩,_⟩ ⟨⟨d0',d1',d2',d3',d4',d5'⟩,_⟩ e
    simp [f] at e ⊢; omega
  · rintro ⟨⟨a,b,c,p,q,r,x,y⟩,h⟩
    refine ⟨⟨(p-1,q-1,c,r,b,a),?_⟩,?_⟩
    · simp [Code.Good,Code.wt,Code.normal,Code.connected,Code.mat,allCodes,
          w6,w5,w4,w3,w2,w1,extend] at h ⊢; omega
    · apply Subtype.ext
      simp [f,Code.Good,Code.normal,Code.connected,Code.mat,allCodes] at h ⊢; omega

private theorem piece28 (n : ℕ) : count n 2 (fun u : Code => (fun u : Code =>
        (fun u : Code => (allCodes u ∧ ¬ (0 < u.x)) ∧ ¬ (0 < u.y)) u ∧ ¬ (0 < u.p)) u ∧
        (0 < u.r)) = ways w5 3 n := by
  unfold count ways
  symm
  apply Nat.card_congr
  let f : {d // w5 d + 3 = n} → {u // Code.Good 2 n u ∧ (fun u : Code => (fun u : Code
        => (fun u : Code => (allCodes u ∧ ¬ (0 < u.x)) ∧ ¬ (0 < u.y)) u ∧ ¬ (0 < u.p)) u
        ∧ (0 < u.r)) u} := by
    rintro ⟨⟨d0,d1,d2,d3,d4⟩,h⟩
    refine ⟨⟨d4,d3,d1,0,d0+1,d2+1,0,0⟩,?_⟩
    simp [Code.Good,Code.wt,Code.normal,Code.connected,Code.mat,allCodes,
          w5,w4,w3,w2,w1,extend] at h ⊢; omega
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨⟨d0,d1,d2,d3,d4⟩,_⟩ ⟨⟨d0',d1',d2',d3',d4'⟩,_⟩ e
    simp [f] at e ⊢; omega
  · rintro ⟨⟨a,b,c,p,q,r,x,y⟩,h⟩
    refine ⟨⟨(q-1,c,r-1,b,a),?_⟩,?_⟩
    · simp [Code.Good,Code.wt,Code.normal,Code.connected,Code.mat,allCodes,
          w5,w4,w3,w2,w1,extend] at h ⊢; omega
    · apply Subtype.ext
      simp [f,Code.Good,Code.normal,Code.connected,Code.mat,allCodes] at h ⊢; omega

private theorem piece29 (n : ℕ) : count n 2 (fun u : Code => (fun u : Code =>
        (fun u : Code => (allCodes u ∧ ¬ (0 < u.x)) ∧ ¬ (0 < u.y)) u ∧ ¬ (0 < u.p)) u
        ∧ ¬ (0 < u.r)) = ways w3 1 n := by
  unfold count ways
  symm
  apply Nat.card_congr
  let f : {d // w3 d + 1 = n} → {u // Code.Good 2 n u ∧ (fun u : Code => (fun u : Code
        => (fun u : Code => (allCodes u ∧ ¬ (0 < u.x)) ∧ ¬ (0 < u.y)) u ∧ ¬ (0 < u.p)) u
        ∧ ¬ (0 < u.r)) u} := by
    rintro ⟨⟨d0,d1,d2⟩,h⟩
    refine ⟨⟨d2,0,d1,0,d0+1,0,0,0⟩,?_⟩
    simp [Code.Good,Code.wt,Code.normal,Code.connected,Code.mat,allCodes,
          w3,w2,w1,extend] at h ⊢; omega
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨⟨d0,d1,d2⟩,_⟩ ⟨⟨d0',d1',d2'⟩,_⟩ e
    simp [f] at e ⊢; omega
  · rintro ⟨⟨a,b,c,p,q,r,x,y⟩,h⟩
    refine ⟨⟨(q-1,c,a),?_⟩,?_⟩
    · simp [Code.Good,Code.wt,Code.normal,Code.connected,Code.mat,allCodes,
          w3,w2,w1,extend] at h ⊢; omega
    · apply Subtype.ext
      simp [f,Code.Good,Code.normal,Code.connected,Code.mat,allCodes] at h ⊢; omega

private theorem part30 (n : ℕ) : count n 2 (fun u : Code => (fun u : Code => (allCodes u
        ∧ ¬ (0 < u.x)) ∧ ¬ (0 < u.y)) u ∧ ¬ (0 < u.p)) =
    (ways w5 3 n + ways w3 1 n) := by
  rw [countSplit n 2 (fun u : Code => (fun u : Code => (allCodes u ∧ ¬ (0 < u.x)) ∧ ¬
        (0 < u.y)) u ∧ ¬ (0 < u.p)) (fun u : Code => 0 < u.r), piece28, piece29]

private theorem part31 (n : ℕ) : count n 2 (fun u : Code => (allCodes u ∧ ¬ (0 < u.x))
        ∧ ¬ (0 < u.y)) =
    (ways w6 3 n + (ways w5 3 n + ways w3 1 n)) := by
  rw [countSplit n 2 (fun u : Code => (allCodes u ∧ ¬ (0 < u.x)) ∧ ¬ (0 < u.y))
        (fun u : Code => 0 < u.p), piece27, part30]

private theorem part32 (n : ℕ) : count n 2 (fun u : Code => allCodes u ∧ ¬ (0 < u.x)) =
    (ways w7 4 n + (ways w6 3 n + (ways w5 3 n + ways w3 1 n))) := by
  rw [countSplit n 2 (fun u : Code => allCodes u ∧ ¬ (0 < u.x)) (fun u : Code
        => 0 < u.y), piece26, part31]

theorem terminal2 (n : ℕ) : count n 2 (allCodes) =
    (ways w7 2 n + (ways w7 4 n + (ways w6 3 n + (ways w5 3 n + ways w3 1 n)))) := by
  rw [countSplit n 2 (allCodes) (fun u : Code => 0 < u.x), piece25, part32]

/-! The common scale 17280 clears denominators in every intermediate sum.
The final expression has a factor of three and only depends on parity. -/

private theorem residues (n : ℕ) :
    n%6 = 0 ∨ n%6 = 1 ∨ n%6 = 2 ∨ n%6 = 3 ∨ n%6 = 4 ∨ n%6 = 5 := by omega

private theorem extendFormula {f : X → ℕ} {w : ℕ} (hf : Proper f) (hw : 0 < w)
    (P Q : ℕ → ℕ) (prev : ∀ n, 17280 * ways f 0 n = P n)
    (base : ∀ n, n < w → Q n = P n)
    (step : ∀ n, Q (n+w) = P (n+w) + Q n) (n : ℕ) :
    17280 * ways (extend w f) 0 n = Q n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [waysRec hf hw,mul_add,prev]
    by_cases h : n < w
    · rw [waysSmall _ _ _ h,mul_zero,add_zero,base n h]
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
      rw [add_comm w m,waysShift,ih m (by omega),step]

private def p1 (_n : ℕ) : ℕ :=
  17280

private theorem eval1 (n : ℕ) : 17280 * ways w1 0 n = p1 n := by
  have h : ways w1 0 n = 1 := by
    apply Nat.card_eq_one_iff_unique.mpr
    refine ⟨⟨?_⟩,⟨⟨n,rfl⟩⟩⟩
    rintro ⟨x,hx⟩ ⟨y,hy⟩
    exact Subtype.ext (hx.trans hy.symm)
  rw [h]
  rfl

private def p2 (n : ℕ) : ℕ :=
  17280 * n +
  17280

private theorem eval2 (n : ℕ) : 17280 * ways w2 0 n = p2 n := by
  refine extendFormula proper1 (by decide : 0 < 1) p1 p2 eval1 ?_ ?_ n
  · intro i h
    interval_cases i; decide
  · intro i
    unfold p2 p1
    ring

private def p3 (n : ℕ) : ℕ :=
  4320 * n ^ 2 +
  17280 * n +
  (if n % 2 = 0 then 17280 else 12960)

private theorem eval3 (n : ℕ) : 17280 * ways w3 0 n = p3 n := by
  refine extendFormula proper2 (by decide : 0 < 2) p2 p3 eval2 ?_ ?_ n
  · intro i h
    interval_cases i <;> decide
  · intro i
    have h : i % 2 = 0 ∨ i % 2 = 1 := by omega
    rcases h with e|e
    · have q : (i+2)%2 = 0 := by omega
      norm_num [p3,p2,e,q]; ring
    · have q : (i+2)%2 = 1 := by omega
      norm_num [p3,p2,e,q]; ring

private def p4 (n : ℕ) : ℕ :=
  1440 * n ^ 3 +
  10800 * n ^ 2 +
  24480 * n +
  (if n % 2 = 0 then 17280 else 15120)

private theorem eval4 (n : ℕ) : 17280 * ways w4 0 n = p4 n := by
  refine extendFormula proper3 (by decide : 0 < 1) p3 p4 eval3 ?_ ?_ n
  · intro i h
    interval_cases i; decide
  · intro i
    have h : i % 2 = 0 ∨ i % 2 = 1 := by omega
    rcases h with e|e
    · have q : (i+1)%2 = 1 := by omega
      norm_num [p4,p3,e,q]; ring
    · have q : (i+1)%2 = 0 := by omega
      norm_num [p4,p3,e,q]; ring

private def p5 (n : ℕ) : ℕ :=
  180 * n ^ 4 +
  2520 * n ^ 3 +
  12240 * n ^ 2 +
  (if n % 2 = 0 then 24480 else 23400) * n +
  (if n % 2 = 0 then 17280 else 13500)

private theorem eval5 (n : ℕ) : 17280 * ways w5 0 n = p5 n := by
  refine extendFormula proper4 (by decide : 0 < 2) p4 p5 eval4 ?_ ?_ n
  · intro i h
    interval_cases i <;> decide
  · intro i
    have h : i % 2 = 0 ∨ i % 2 = 1 := by omega
    rcases h with e|e
    · have q : (i+2)%2 = 0 := by omega
      norm_num [p5,p4,e,q]; ring
    · have q : (i+2)%2 = 1 := by omega
      norm_num [p5,p4,e,q]; ring

private def p6 (n : ℕ) : ℕ :=
  18 * n ^ 5 +
  405 * n ^ 4 +
  3420 * n ^ 3 +
  (if n % 2 = 0 then 13500 else 13230) * n ^ 2 +
  (if n % 2 = 0 then 24912 else 22482) * n +
  (if n % 2 = 0 then 17280 else 12285)

private theorem eval6 (n : ℕ) : 17280 * ways w6 0 n = p6 n := by
  refine extendFormula proper5 (by decide : 0 < 2) p5 p6 eval5 ?_ ?_ n
  · intro i h
    interval_cases i <;> decide
  · intro i
    have h : i % 2 = 0 ∨ i % 2 = 1 := by omega
    rcases h with e|e
    · have q : (i+2)%2 = 0 := by omega
      norm_num [p6,p5,e,q]; ring
    · have q : (i+2)%2 = 1 := by omega
      norm_num [p6,p5,e,q]; ring

private def p7 (n : ℕ) : ℕ :=
  1 * n ^ 6 +
  36 * n ^ 5 +
  510 * n ^ 4 +
  3600 * n ^ 3 +
  (if n % 6 = 0 then 13224 else if n % 6 = 1 then 13089 else if n % 6 = 2 then 13224 else
    if n % 6 = 3 then 13089 else if n % 6 = 4 then 13224 else 13089) * n ^ 2 +
  (if n % 6 = 0 then 23904 else if n % 6 = 1 then 22284 else if n % 6 = 2 then 23904 else
    if n % 6 = 3 then 22284 else if n % 6 = 4 then 23904 else 22284) * n +
  (if n % 6 = 0 then 17280 else if n % 6 = 1 then 12320 else if n % 6 = 2 then 16640 else
    if n % 6 = 3 then 12960 else if n % 6 = 4 then 16640 else 12320)

private theorem eval7 (n : ℕ) : 17280 * ways w7 0 n = p7 n := by
  refine extendFormula proper6 (by decide : 0 < 3) p6 p7 eval6 ?_ ?_ n
  · intro i h
    interval_cases i <;> decide
  · intro i
    rcases residues i with e|e|e|e|e|e
    · have q : (i+3)%6 = 3 := by omega
      have u : (i+3)%2 = 1 := by omega
      norm_num [p7,p6,e,q,u]; ring
    · have q : (i+3)%6 = 4 := by omega
      have u : (i+3)%2 = 0 := by omega
      norm_num [p7,p6,e,q,u]; ring
    · have q : (i+3)%6 = 5 := by omega
      have u : (i+3)%2 = 1 := by omega
      norm_num [p7,p6,e,q,u]; ring
    · have q : (i+3)%6 = 0 := by omega
      have u : (i+3)%2 = 0 := by omega
      norm_num [p7,p6,e,q,u]; ring
    · have q : (i+3)%6 = 1 := by omega
      have u : (i+3)%2 = 1 := by omega
      norm_num [p7,p6,e,q,u]; ring
    · have q : (i+3)%6 = 2 := by omega
      have u : (i+3)%2 = 0 := by omega
      norm_num [p7,p6,e,q,u]; ring

/-- The numerator of the exact parity formula over the denominator 5760. -/
def numerator (n : ℕ) : ℕ :=
  2 * n ^ 6 +
  54 * n ^ 5 +
  575 * n ^ 4 +
  660 * n ^ 3 +
  4868 * n ^ 2 +
  (if n % 2 = 0 then 5136 else 5046) * n +
  (if n % 2 = 0 then 5760 else 6075)


private theorem scaleShift {f : X → ℕ} {P : ℕ → ℕ}
    (h : ∀ n, 17280 * ways f 0 n = P n) (s n : ℕ) :
    17280 * ways f s n = if s ≤ n then P (n-s) else 0 := by
  split
  · rename_i le
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [add_comm s a,waysShift,h,Nat.add_sub_cancel]
  · rename_i gt
    rw [waysSmall _ _ _ (by omega),mul_zero]

private def total (n : ℕ) : ℕ :=
  1 * (if 0 ≤ n then p1 (n-0) else 0) +
  2 * (if 1 ≤ n then p3 (n-1) else 0) +
  2 * (if 2 ≤ n then p3 (n-2) else 0) +
  2 * (if 4 ≤ n then p5 (n-4) else 0) +
  2 * (if 3 ≤ n then p5 (n-3) else 0) +
  1 * (if 4 ≤ n then p6 (n-4) else 0) +
  2 * (if 3 ≤ n then p6 (n-3) else 0) +
  2 * (if 2 ≤ n then p7 (n-2) else 0) +
  2 * (if 3 ≤ n then p7 (n-3) else 0) +
  2 * (if 4 ≤ n then p7 (n-4) else 0)

private theorem scaled (n : ℕ) : 17280 * alphabet (0 : V) n = total n := by
  rw [byTerminal,terminal0,terminal1,terminal2]
  simp only [mul_add,scaleShift eval1,scaleShift eval3,scaleShift eval5,
    scaleShift eval6,scaleShift eval7]
  unfold total
  ring

private theorem combine (n : ℕ) : total n = 3 * numerator n := by
  by_cases hn : n < 4
  · interval_cases n <;> decide
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ n by omega)
  rw [add_comm 4 m]
  have e1 : m+4-1 = m+3 := by omega
  have e2 : m+4-2 = m+2 := by omega
  have e3 : m+4-3 = m+1 := by omega
  have e4 : m+4-4 = m := by omega
  have l1 : 1 ≤ m+4 := by omega
  have l2 : 2 ≤ m+4 := by omega
  have l3 : 3 ≤ m+4 := by omega
  have l4 : 4 ≤ m+4 := by omega
  simp only [total,zero_le,l1,l2,l3,l4,ite_true,e1,e2,e3,e4]
  rcases residues m with e|e|e|e|e|e
  · have a0 : (m+1) % 6 = 1 := by omega
    have a1 : (m+2) % 6 = 2 := by omega
    have a2 : (m) % 2 = 0 := by omega
    have a3 : (m+1) % 2 = 1 := by omega
    have a4 : (m+2) % 2 = 0 := by omega
    have a5 : (m+3) % 2 = 1 := by omega
    have a6 : (m+4) % 2 = 0 := by omega
    norm_num [numerator,p1,p3,p5,p6,p7,e,a0,a1,a2,a3,a4,a5,a6]; ring
  · have a0 : (m+1) % 6 = 2 := by omega
    have a1 : (m+2) % 6 = 3 := by omega
    have a2 : (m) % 2 = 1 := by omega
    have a3 : (m+1) % 2 = 0 := by omega
    have a4 : (m+2) % 2 = 1 := by omega
    have a5 : (m+3) % 2 = 0 := by omega
    have a6 : (m+4) % 2 = 1 := by omega
    norm_num [numerator,p1,p3,p5,p6,p7,e,a0,a1,a2,a3,a4,a5,a6]; ring
  · have a0 : (m+1) % 6 = 3 := by omega
    have a1 : (m+2) % 6 = 4 := by omega
    have a2 : (m) % 2 = 0 := by omega
    have a3 : (m+1) % 2 = 1 := by omega
    have a4 : (m+2) % 2 = 0 := by omega
    have a5 : (m+3) % 2 = 1 := by omega
    have a6 : (m+4) % 2 = 0 := by omega
    norm_num [numerator,p1,p3,p5,p6,p7,e,a0,a1,a2,a3,a4,a5,a6]; ring
  · have a0 : (m+1) % 6 = 4 := by omega
    have a1 : (m+2) % 6 = 5 := by omega
    have a2 : (m) % 2 = 1 := by omega
    have a3 : (m+1) % 2 = 0 := by omega
    have a4 : (m+2) % 2 = 1 := by omega
    have a5 : (m+3) % 2 = 0 := by omega
    have a6 : (m+4) % 2 = 1 := by omega
    norm_num [numerator,p1,p3,p5,p6,p7,e,a0,a1,a2,a3,a4,a5,a6]; ring
  · have a0 : (m+1) % 6 = 5 := by omega
    have a1 : (m+2) % 6 = 0 := by omega
    have a2 : (m) % 2 = 0 := by omega
    have a3 : (m+1) % 2 = 1 := by omega
    have a4 : (m+2) % 2 = 0 := by omega
    have a5 : (m+3) % 2 = 1 := by omega
    have a6 : (m+4) % 2 = 0 := by omega
    norm_num [numerator,p1,p3,p5,p6,p7,e,a0,a1,a2,a3,a4,a5,a6]; ring
  · have a0 : (m+1) % 6 = 0 := by omega
    have a1 : (m+2) % 6 = 1 := by omega
    have a2 : (m) % 2 = 1 := by omega
    have a3 : (m+1) % 2 = 0 := by omega
    have a4 : (m+2) % 2 = 1 := by omega
    have a5 : (m+3) % 2 = 0 := by omega
    have a6 : (m+4) % 2 = 1 := by omega
    norm_num [numerator,p1,p3,p5,p6,p7,e,a0,a1,a2,a3,a4,a5,a6]; ring

/-- Exact least alphabet for a ternary chain starting in state zero. -/
theorem exact_ternary (n : ℕ) :
    5760 * alphabet (0 : V) n = numerator n := by
  have h := (scaled n).trans (combine n)
  omega

theorem parity (n : ℕ) :
    alphabet (0 : V) n =
      (2*n^6 + 54*n^5 + 575*n^4 + 660*n^3 + 4868*n^2 +
        (if n % 2 = 0 then 5136*n + 5760 else 5046*n + 6075)) / 5760 := by
  have h := exact_ternary n
  rw [← Nat.mul_div_cancel_left (alphabet (0 : V) n) (by decide : 0 < 5760),h]
  unfold numerator
  split <;> ring_nf

example : alphabet (0 : V) 20 = 69468 := by rw [parity]; decide

open Filter Topology

/-- Identify the lattice volume by comparing the general limit with the
even subsequence of the exact formula. -/
theorem ternary_volume : volume V = (1 : ℝ) / 8640 := by
  let f := fun n : ℕ => 2 * (n+1)
  have hf : Tendsto f atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => n) _ tendsto_id
    intro n
    unfold f
    omega
  have h := (leading (0 : V)).comp hf
  have dim3 : dim V = 6 := by simp [dim,V]
  have k3 : Fintype.card V = 3 := Fintype.card_fin 3
  simp only [Function.comp_def,dim3,k3,Nat.cast_ofNat] at h
  let P : ℝ → ℝ := fun z =>
    (2 + 54*z + 575*z^2 + 660*z^3 + 4868*z^4 + 5136*z^5 + 5760*z^6) / 5760
  have lim : Tendsto (fun n => P (f n : ℝ)⁻¹) atTop (𝓝 (P 0)) :=
    (show Continuous P by unfold P; fun_prop).continuousAt.tendsto.comp
      (tendsto_natCast_atTop_atTop.comp hf).inv_tendsto_atTop
  have eq : (fun n : ℕ => (alphabet (0 : V) (f n) : ℝ) / (f n : ℝ)^6) =
      (fun n => P (f n : ℝ)⁻¹) := by
    funext n
    have pos : 0 < (f n : ℝ) := by unfold f; positivity
    have even : f n % 2 = 0 := by unfold f; omega
    have z := exact_ternary (f n)
    simp only [numerator,even,ite_true] at z
    have e : (5760:ℝ) * alphabet (0 : V) (f n) =
        2*(f n:ℝ)^6 + 54*(f n:ℝ)^5 + 575*(f n:ℝ)^4 + 660*(f n:ℝ)^3 +
        4868*(f n:ℝ)^2 + 5136*(f n:ℝ) + 5760 := by exact_mod_cast z
    unfold P
    field_simp
    linarith
  rw [eq] at h
  have a := tendsto_nhds_unique h lim
  norm_num [P] at a
  linarith

theorem ternary_leading :
    Tendsto (fun n : ℕ => (alphabet (0 : V) n : ℝ) / (n : ℝ)^6) atTop
      (𝓝 ((1 : ℝ) / 2880)) := by
  have h := leading (0 : V)
  rw [ternary_volume,show dim V = 6 by simp [dim,V],
    show Fintype.card V = 3 from Fintype.card_fin 3] at h
  norm_num at h ⊢
  exact h

/-! ## Four-state calculation

These certificates check the finite cycle census and generating-function
algebra. The proof that this decomposition enumerates the four-state
alphabet is given in the PR, outside the kernel.
-/
namespace Four

/-- An edge i → j is represented by the bit at 4i+j. -/
def cycles4 : List (List ℕ) :=
  [[1,6,8],
   [1,6,11,12],
   [1,7,12],
   [1,7,14,8],
   [2,9,4],
   [2,9,7,12],
   [2,11,12],
   [2,11,13,4],
   [3,13,4],
   [3,13,6,8],
   [3,14,8],
   [3,14,9,4],
   [6,11,13],
   [7,14,9]]

def mask (edges : List ℕ) : ℕ := edges.foldl (fun a e => a ||| (1 <<< e)) 0
def reverseEdge (e : ℕ) := 4 * (e % 4) + e / 4

/-- Enumerate compatible supports. Each entry records the edge mask and
the numbers of triangles and quadrilaterals. -/
def supports : List (List ℕ) → List (ℕ × ℕ × ℕ)
  | [] => [(0,0,0)]
  | c :: cs =>
    let tail := supports cs
    tail ++ tail.filterMap fun (m,a,b) =>
      if m &&& mask (c.map reverseEdge) = 0 then
        some (m ||| mask c, a + (if c.length = 3 then 1 else 0),
          b + (if c.length = 4 then 1 else 0))
      else none

def census (a b : ℕ) : ℕ × ℕ :=
  let L := (supports cycles4).filter (fun p => p.2 == (a,b))
  (L.length,(L.filter (fun p => p.1 &&& 16 != 0)).length)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem support_counts :
    (supports cycles4).length = 75 ∧ census 0 0 = (1,0) ∧ census 1 0 = (8,2) ∧
    census 0 1 = (6,2) ∧ census 2 0 = (12,5) ∧ census 1 1 = (24,10) ∧
    census 2 1 = (24,12) := by decide +kernel

/-- Numerator with the three pair/triangle/quadrilateral denominators
cleared, after restricting to the component of the start. -/
def expanded (z : ℚ) : ℚ :=
  let l := 1-z
  let p := 1-z^2
  let q := 1-z^3
  let r := 1-z^4
  let c2 := 1+z-p
  let b3 := 1+z^3
  let c3 := (1+2*z)*b3 + 2*p*z^2 - (1+2*c2)*p^2*q
  let b4 := q^2*r + 8*z^3*q*r + 6*z^4*q^2 + 12*z^6*r + 24*z^7*q + 24*z^10
  let mark := 2*z^2*q*r + 2*z^3*q^2 + 5*z^5*r + 10*z^6*q + 12*z^9
  let c4 := (1+3*z)*b4 + 3*p*mark - b3*p^3*q*r -
    3*c2*p^4*q^2*r - 3*c3*p^3*q*r
  c4 + 3*c3*l*p^3*q*r + 3*c2*l^2*p^5*q^2*r + l^3*p^6*q^2*r

def reduced (z : ℚ) : ℚ :=
  z^19 - 4*z^18 + 9*z^17 - 13*z^16 + z^15 + 18*z^14 - 4*z^13 - 5*z^12 -
    30*z^11 + 25*z^10 + 17*z^9 - 12*z^8 - 9*z^6 + 9*z^5 - 5*z^4 - z^3 + 9*z^2 - 4*z + 1

set_option maxHeartbeats 3000000 in
theorem cancel (z : ℚ) : expanded z = reduced z * (1+z)^4 * (1+z^2) := by
  unfold expanded reduced
  ring

theorem denominator (z : ℚ) :
    (1-z)^4 * (1-z^2)^6 * (1-z^3)^2 * (1-z^4) =
      (1-z)^13 * (1+z)^3 * (1+z+z^2)^2 * ((1+z)^4 * (1+z^2)) := by
  rw [show 1-z^2 = (1-z)*(1+z) by ring,show 1-z^3 = (1-z)*(1+z+z^2) by ring,
      show 1-z^4 = (1-z)*(1+z)*(1+z^2) by ring]
  simp only [mul_pow]
  ring

theorem pole_data :
    reduced 1 / (2^3 * 3^2) / (Nat.factorial 12 : ℚ) = 1/11496038400 ∧
    reduced (-1) ≠ 0 := by
  norm_num [reduced,Nat.factorial]

end Four

end MathEconLib.Examples.MarkovFlow.Ternary
