/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Optimal support of interior posted-price lotteries on the grid 0,...,k+1.
F is the CDF multiplied by k. Its successive differences divided by k
are the price probabilities. Only indices 0,...,k are inspected. -/
namespace SparsePrice
open Finset
noncomputable section

def cap (k : ℕ) := k / 2 * (k - k / 2)

structure Optimal (k : ℕ) (F : ℕ → ℝ) : Prop where
  zero : F 0 = 0
  full : F k = k
  mono : ∀ a b : ℕ, a ≤ b → b ≤ k → F a ≤ F b
  left : ∀ b : ℕ, b ≤ k → b * ((k : ℝ) - F b) ≤ (cap k : ℝ)
  right : ∀ a : ℕ, a ≤ k → ((k : ℝ) - a) * F a ≤ (cap k : ℝ)
  middle : ∀ a b : ℕ, a < b → b ≤ k →
    ((b : ℝ) - a - 1) * (k - F b + F a) ≤ (cap k : ℝ)

def levels (k : ℕ) (F : ℕ → ℝ) := (range (k+1)).image F
def support (k : ℕ) (F : ℕ → ℝ) := (levels k F).card - 1

private theorem central {k a : ℕ} {F : ℕ → ℝ} (h : Optimal k F)
    (ha : a < k) (hc : cap k * (k+1) < k * (a+1) * (k-a)) :
    F a < F (a+1) := by
  have t : (cap k : ℝ) * (k+1) < (k : ℝ) * (a+1) * (k-a) := by
    rw [← Nat.cast_sub ha.le]
    exact_mod_cast hc
  have p : (0:ℝ) < k - (a:ℝ) := sub_pos.mpr (by exact_mod_cast ha)
  have u := h.left (a+1) ha
  push_cast at u ⊢
  by_contra! e
  have q : 0 ≤ (a:ℝ)+1 := by positivity
  nlinarith only [t, mul_le_mul_of_nonneg_left u p.le,
    mul_le_mul_of_nonneg_left (h.right a ha.le) q,
    mul_le_mul_of_nonneg_left e (mul_nonneg q p.le)]

private theorem cap_bounds (k : ℕ) :
    4 * cap k ≤ k*k ∧ k*k ≤ 4*cap k + 1 := by
  unfold cap
  have h : k = 2*(k/2) ∨ k = 2*(k/2)+1 := by omega
  rcases h with e|e
  · rw [show k-k/2 = k/2 by omega]
    constructor <;> nlinarith
  · rw [show k-k/2 = k/2+1 by omega]
    constructor <;> nlinarith

theorem lower {k : ℕ} {F : ℕ → ℝ} (hk : 1 ≤ k) (h : Optimal k F) :
    k.sqrt / 4 ≤ support k F := by
  let m := k.sqrt / 4
  have r := Nat.sqrt_le k
  have hr : 16*m*m ≤ k := by
    have e : 4*m ≤ k.sqrt := by unfold m; omega
    nlinarith [Nat.mul_self_le_mul_self e]
  have hm : m ≤ k/2 := by
    have : k.sqrt ≤ k := by nlinarith
    unfold m
    omega
  let f := fun i => F (k/2+i)
  have step : ∀ i < m, f i < f (i+1) := by
    intro i hi
    unfold f
    rw [← Nat.add_assoc]
    apply central h (by omega)
    have eq : (k/2+i+1) + (k-(k/2+i)) = k+1 := by omega
    have bd : (k/2+i+1) ≤ (k-(k/2+i)) + 2*m := by omega
    have lo : k-(k/2+i) ≤ k/2+i+1 := by omega
    have sq := Nat.mul_self_le_mul_self (show k/2+i+1-(k-(k/2+i)) ≤ 2*m by omega)
    have key : k*k + k < 4*((k/2+i+1)*(k-(k/2+i))) := by
      have t := congrArg (fun x : ℕ => x*x) eq
      have u := Nat.sub_add_cancel lo
      nlinarith [congrArg (fun x : ℕ => x*x) u]
    nlinarith [Nat.mul_le_mul_right (k+1) (cap_bounds k).1, Nat.mul_lt_mul_of_pos_left key hk]
  have hi : Set.InjOn f ↑(range (m+1)) := by
    have lt : ∀ i j, i < j → j ≤ m → f i < f j := by
      intro i j
      induction j with
      | zero => omega
      | succ j ih =>
        intro ij jm
        by_cases e : i = j
        · subst i; exact step j jm
        exact (ih (by omega) (by omega)).trans (step j jm)
    intro i ei j ej e
    simp only [mem_coe, mem_range] at ei ej
    rcases lt_trichotomy i j with l|l|l
    · exact (ne_of_lt (lt i j l (by omega)) e).elim
    · exact l
    · exact (ne_of_lt (lt j i l (by omega)) e.symm).elim
  have sub : (range (m+1)).image f ⊆ levels k F := by
    intro x hx
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨k/2+i,mem_range.mpr (by have := mem_range.mp hi'; omega),rfl⟩
  have z := card_le_card sub
  rw [card_image_of_injOn hi,card_range] at z
  exact Nat.le_sub_one_of_lt z

private def den (k b : ℕ) := k.sqrt + 1 + (k/2-b)
private def code (k b : ℕ) := 64*k / den k b
open scoped Classical in
private def first (k q : ℕ) : ℕ :=
  if h : ∃ a, code k a = q then Nat.find h else 0
private def low (k b : ℕ) := first k (code k b)

private theorem low_spec (k b : ℕ) : low k b ≤ b ∧ code k (low k b) = code k b := by
  have h : ∃ a, code k a = code k b := ⟨b,rfl⟩
  unfold low first
  rw [dite_eq_left h]
  exact ⟨Nat.find_min' h rfl,Nat.find_spec h⟩

private theorem low_mono {k a b : ℕ} (e : a ≤ b) : low k a ≤ low k b := by
  have mono : Monotone (code k) := by
    intro i j hij
    exact Nat.div_le_div_left (by unfold den; omega) (by unfold den; omega)
  by_cases h : a ≤ low k b
  · exact (low_spec k a).1.trans h
  have t : code k a = code k b :=
    le_antisymm (mono e) ((low_spec k b).2.symm.le.trans (mono (by omega)))
  unfold low
  rw [t]

private theorem error {k b : ℕ} (hk : 1 ≤ k) (hb : b ≤ k/2) :
    b * (b-low k b) ≤ (k/2-b)*(k/2-b) := by
  let u := den k b
  let t := b-low k b
  let d := k/2-b
  let q := code k b
  have p := (low_spec k b).1
  have v : den k (low k b) = u+t := by unfold u t den; omega
  have e : q*(u+t) ≤ 64*k := by
    rw [← v,show q = code k (low k b) from (low_spec k b).2.symm]
    exact Nat.div_mul_le_self _ _
  have l : 64*k < (q+1)*u := by
    exact (Nat.div_lt_iff_lt_mul (show 0 < u by unfold u den; omega)).mp (Nat.lt_succ_self q)
  have a : q*t < u := by nlinarith
  have r := Nat.sqrt_le k
  have s : k.sqrt ≤ k := by nlinarith
  have z : u ≤ 3*k := by unfold u den; omega
  have h : 61*k*t < u*u := by
    nlinarith only [Nat.mul_le_mul_right t l.le, Nat.mul_lt_mul_of_pos_right a
      (show 0 < u by unfold u den; omega), Nat.mul_le_mul_right t z]
  have w : u*u ≤ 8*k + 2*d*d := by
    change (k.sqrt+1+d)*(k.sqrt+1+d) ≤ _
    nlinarith [sq_nonneg ((k.sqrt:ℤ)+1-d)]
  by_cases ht : t = 0
  · change b*t ≤ d*d
    simp [ht]
  change b*t ≤ d*d
  nlinarith only [h,w,Nat.mul_le_mul_left k (show 1 ≤ t by omega),
    Nat.mul_le_mul_right t (show b ≤ k by omega)]

private def ticket (k b : ℕ) : ℕ :=
  if b ≤ k/2 then low k b else k-low k (k-b)

private theorem flip (k b : ℕ) (hb : b ≤ k) :
    ticket k (k-b) = k-ticket k b := by
  have p := (low_spec k b).1
  have q := (low_spec k (k-b)).1
  by_cases h : b = k-b
  · have e : low k b = b := by
      by_cases z : k = 0
      · omega
      have t := error (by omega : 1 ≤ k) (by omega : b ≤ k/2)
      rw [show k/2-b = 0 by omega] at t
      by_contra! hn
      have := Nat.mul_pos (by omega : 0 < b) (show 0 < b-low k b by omega)
      omega
    rw [← h]
    unfold ticket
    rw [ite_eq_left (by omega),e]
    omega
  unfold ticket
  rw [Nat.sub_sub_self hb]
  split_ifs <;> omega

private theorem monoticket {k a b : ℕ} (ha : a ≤ b) (hb : b ≤ k) :
    ticket k a ≤ ticket k b := by
  have p := (low_spec k a).1
  have q := (low_spec k (k-b)).1
  unfold ticket
  split_ifs
  · exact low_mono ha
  · omega
  · omega
  · exact Nat.sub_le_sub_left (low_mono (by omega : k-b ≤ k-a)) _

private theorem slack {k d : ℕ} (hd : d ≤ k/2) :
    d*(k-d) + (k/2-d)*(k/2-d) ≤ cap k := by
  unfold cap
  have e : k/2-d+d = k/2 := by omega
  have t : k-d+d = k := by omega
  have w : k-k/2+k/2 = k := by omega
  nlinarith only [congrArg (fun x : ℕ => x*x) e,congrArg (fun x : ℕ => d*x) e,
    congrArg (fun x : ℕ => d*x) t,congrArg (fun x : ℕ => k/2*x) w,
    Nat.mul_le_mul_right (k/2-d) (show 2*(k/2) ≤ k by omega),
    congrArg (fun x : ℕ => k*x) e, congrArg (fun x : ℕ => k/2*x) e]

private theorem peak {k d : ℕ} (hd : d ≤ k) : d*(k-d) ≤ cap k := by
  by_cases e : d ≤ k/2
  · exact le_trans (Nat.le_add_right _ _) (slack e)
  simpa [Nat.sub_sub_self hd,mul_comm] using
    le_trans (Nat.le_add_right _ _) (slack (by omega : k-d ≤ k/2))

private theorem leftTicket {k a b : ℕ} (hk : 1 ≤ k) (ha : a ≤ b) (hb : b ≤ k/2) :
    (b-a)*(k-ticket k b+ticket k a) ≤ cap k := by
  unfold ticket
  rw [ite_eq_left hb,ite_eq_left (show a ≤ k/2 by omega)]
  have e := (low_spec k b).1
  have f := (low_spec k a).1
  have t : k-low k b+low k a ≤ k-(b-a)+(b-low k b) := by omega
  apply le_trans (Nat.mul_le_mul_left _ t)
  rw [Nat.mul_add]
  refine le_trans (Nat.add_le_add_left ?_ _) (slack (by omega : b-a ≤ k/2))
  exact le_trans (Nat.mul_le_mul_right _ (Nat.sub_le b a))
    ((error hk hb).trans (Nat.mul_self_le_mul_self (by omega)))

private theorem bound {k a b : ℕ} (hk : 1 ≤ k) (ha : a ≤ b) (hb : b ≤ k) :
    (b-a)*(k-ticket k b+ticket k a) ≤ cap k := by
  by_cases l : b ≤ k/2
  · exact leftTicket hk ha l
  by_cases r : k-a ≤ k/2
  · have x := leftTicket hk (by omega : k-b ≤ k-a) r
    rw [flip k a (by omega),flip k b hb,show k-a-(k-b)=b-a by omega] at x
    have u : ticket k a ≤ k := by
      unfold ticket
      have := (low_spec k a).1
      split <;> omega
    rw [Nat.sub_sub_self u, Nat.add_comm] at x
    exact x
  apply le_trans _ (peak (by omega : b-a ≤ k))
  apply Nat.mul_le_mul_left
  unfold ticket
  rw [ite_eq_right l,ite_eq_left (by omega : a ≤ k/2)]
  have := (low_spec k a).1
  have := (low_spec k (k-b)).1
  omega

private def cdf (k b : ℕ) : ℝ := ticket k b

private theorem good {k : ℕ} (hk : 1 ≤ k) : Optimal k (cdf k) := by
  have z : ticket k 0 = 0 := by
    simp [ticket,Nat.eq_zero_of_le_zero (low_spec k 0).1]
  have e := flip k 0 (Nat.zero_le k)
  simp [z] at e
  have core : ∀ a b : ℕ, a ≤ b → b ≤ k →
      ((b:ℝ)-a)*(k-cdf k b+cdf k a) ≤ (cap k:ℝ) := by
    intro a b ha hb
    have m : ticket k b ≤ k := (monoticket hb le_rfl).trans e.le
    unfold cdf
    rw [← Nat.cast_sub ha,← Nat.cast_sub m]
    exact_mod_cast bound hk ha hb
  have zz : cdf k 0 = 0 := by simp [cdf,z]
  have ee : cdf k k = k := by simp [cdf,e]
  refine ⟨zz,ee,fun a b ha hb => Nat.cast_le.mpr (monoticket ha hb),?_,?_,?_⟩
  · intro b hb
    simpa [zz] using core 0 b (Nat.zero_le _) hb
  · intro a ha
    simpa [ee] using core a k ha le_rfl
  · intro a b ha hb
    have m : cdf k b ≤ k := Nat.cast_le.mpr ((monoticket hb le_rfl).trans e.le)
    have n : 0 ≤ cdf k a := Nat.cast_nonneg _
    exact le_trans (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one)
      (add_nonneg (sub_nonneg.mpr m) n)) (core a b ha.le hb)

theorem upper (k : ℕ) (hk : 1 ≤ k) :
    ∃ F, Optimal k F ∧ support k F ≤ 128*(k.sqrt+1)+1 := by
  refine ⟨cdf k,good hk,?_⟩
  let R := range (64*(k.sqrt+1)+1)
  have mem (a : ℕ) : code k a ∈ R := by
    have u : k < (k.sqrt+1)*(k.sqrt+1) := Nat.lt_succ_sqrt k
    have p : 0 < den k a := by unfold den; omega
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul p).mpr
    nlinarith only [u, p, Nat.mul_le_mul_left (64*(k.sqrt+1))
      (show k.sqrt+1 ≤ den k a by unfold den; omega)]
  let A := R.image (fun q => (first k q : ℝ))
  let B := R.image (fun q => ((k-first k q : ℕ) : ℝ))
  have sub : levels k (cdf k) ⊆ A ∪ B := by
    intro x hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hx
    unfold cdf ticket
    split
    · exact mem_union_left _ (mem_image.mpr ⟨_,mem b,rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨_,mem (k-b),rfl⟩)
  have ha : A.card ≤ R.card := card_image_le
  have hb : B.card ≤ R.card := card_image_le
  have ht := (card_le_card sub).trans (card_union_le A B)
  have er : R.card = 64*(k.sqrt+1)+1 := card_range _
  unfold support
  omega

set_option maxHeartbeats 4000000 in
theorem lower99 {F : ℕ → ℝ} (h : Optimal 99 F) : 19 ≤ support 99 F := by
  have x := h.zero
  have y := h.full
  have c : cap 99 = 2450 := rfl
  have s0 : F 0 < F 25 := by
    have u := h.left 25 (by decide)
    have v := h.right 0 (by decide)
    rw [c] at u v
    norm_num at u v y ⊢
    linarith only [u,v,x,y]
  have s1 : F 25 < F 38 := by
    have u := h.left 38 (by decide)
    have v := h.right 25 (by decide)
    rw [c] at u v
    norm_num at u v y ⊢
    linarith only [u,v,x,y]
  have s2 : F 38 < F 42 := by
    have u := h.left 42 (by decide)
    have v := h.right 38 (by decide)
    rw [c] at u v
    norm_num at u v y ⊢
    linarith only [u,v,x,y]
  have s3 : F 42 < F 44 := by
    have u := h.left 44 (by decide)
    have v := h.right 42 (by decide)
    rw [c] at u v
    norm_num at u v y ⊢
    linarith only [u,v,x,y]
  have s4 : F 44 < F 45 := by
    have u := h.left 45 (by decide)
    have v := h.right 44 (by decide)
    rw [c] at u v
    norm_num at u v y ⊢
    linarith only [u,v,x,y]
  have s5 : F 45 < F 46 := by
    have u := h.left 46 (by decide)
    have v := h.right 45 (by decide)
    rw [c] at u v
    norm_num at u v y ⊢
    linarith only [u,v,x,y]
  have s6 : F 46 < F 47 := by
    have u := h.left 47 (by decide)
    have v := h.right 46 (by decide)
    rw [c] at u v
    norm_num at u v y ⊢
    linarith only [u,v,x,y]
  have s7 : F 47 < F 48 := by
    have u := h.left 48 (by decide)
    have v := h.right 47 (by decide)
    rw [c] at u v
    norm_num at u v y ⊢
    linarith only [u,v,x,y]
  have s8 : F 48 < F 49 := by
    have u := h.left 49 (by decide)
    have v := h.right 48 (by decide)
    rw [c] at u v
    norm_num at u v y ⊢
    linarith only [u,v,x,y]
  have s9 : F 49 < F 50 := by
    have u := h.left 50 (by decide)
    have v := h.right 49 (by decide)
    rw [c] at u v
    norm_num at u v y ⊢
    linarith only [u,v,x,y]
  have s10 : F 50 < F 51 := by
    have u := h.left 51 (by decide)
    have v := h.right 50 (by decide)
    rw [c] at u v
    norm_num at u v y ⊢
    linarith only [u,v,x,y]
  have s11 : F 51 < F 52 := by
    have u := h.left 52 (by decide)
    have v := h.right 51 (by decide)
    rw [c] at u v
    norm_num at u v y ⊢
    linarith only [u,v,x,y]
  have s12 : F 52 < F 53 := by
    have u := h.left 53 (by decide)
    have v := h.right 52 (by decide)
    rw [c] at u v
    norm_num at u v y ⊢
    linarith only [u,v,x,y]
  have s13 : F 53 < F 54 := by
    have u := h.left 54 (by decide)
    have v := h.right 53 (by decide)
    rw [c] at u v
    norm_num at u v y ⊢
    linarith only [u,v,x,y]
  have s14 : F 54 < F 55 := by
    have u := h.left 55 (by decide)
    have v := h.right 54 (by decide)
    rw [c] at u v
    norm_num at u v y ⊢
    linarith only [u,v,x,y]
  have s15 : F 55 < F 57 := by
    have u := h.left 57 (by decide)
    have v := h.right 55 (by decide)
    rw [c] at u v
    norm_num at u v y ⊢
    linarith only [u,v,x,y]
  have s16 : F 57 < F 61 := by
    have u := h.left 61 (by decide)
    have v := h.right 57 (by decide)
    rw [c] at u v
    norm_num at u v y ⊢
    linarith only [u,v,x,y]
  have s17 : F 61 < F 71 := by
    have u := h.left 71 (by decide)
    have v := h.right 61 (by decide)
    rw [c] at u v
    norm_num at u v y ⊢
    linarith only [u,v,x,y]
  have s18 : F 71 < F 99 := by
    have u := h.left 99 (by decide)
    have v := h.right 71 (by decide)
    rw [c] at u v
    norm_num at u v y ⊢
    linarith only [u,v,x,y]
  let L : List ℝ := [F 0, F 25, F 38, F 42, F 44, F 45, F 46, F 47, F 48, F 49, F 50, F 51, F 52, F 53, F 54, F 55, F 57, F 61, F 71, F 99]
  have chain : L.Pairwise (· < ·) := by
    unfold L
    have step {a b : ℝ} {l : List ℝ} (e : a < b) (t : (b::l).Pairwise (· < ·)) :
        (a::b::l).Pairwise (· < ·) := by
      refine List.pairwise_cons.mpr ⟨?_,t⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hm
      · exact e
      · exact e.trans ((List.pairwise_cons.mp t).1 _ hm)
    exact step s0 <| step s1 <| step s2 <| step s3 <| step s4 <| step s5 <| step s6 <| step s7 <| step s8 <| step s9 <| step s10 <| step s11 <| step s12 <| step s13 <| step s14 <| step s15 <| step s16 <| step s17 <| step s18 <| by simp
  have sub : L.toFinset ⊆ levels 99 F := by
    intro v hv
    simp only [List.mem_toFinset,L,List.mem_cons,List.not_mem_nil,or_false] at hv
    unfold levels
    apply mem_image.mpr
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,by decide,rfl⟩
    · exact ⟨25,by decide,rfl⟩
    · exact ⟨38,by decide,rfl⟩
    · exact ⟨42,by decide,rfl⟩
    · exact ⟨44,by decide,rfl⟩
    · exact ⟨45,by decide,rfl⟩
    · exact ⟨46,by decide,rfl⟩
    · exact ⟨47,by decide,rfl⟩
    · exact ⟨48,by decide,rfl⟩
    · exact ⟨49,by decide,rfl⟩
    · exact ⟨50,by decide,rfl⟩
    · exact ⟨51,by decide,rfl⟩
    · exact ⟨52,by decide,rfl⟩
    · exact ⟨53,by decide,rfl⟩
    · exact ⟨54,by decide,rfl⟩
    · exact ⟨55,by decide,rfl⟩
    · exact ⟨57,by decide,rfl⟩
    · exact ⟨61,by decide,rfl⟩
    · exact ⟨71,by decide,rfl⟩
    · exact ⟨99,by decide,rfl⟩
  have hcard := card_le_card sub
  rw [List.toFinset_card_of_nodup chain.nodup,show L.length = 20 from rfl] at hcard
  unfold support
  omega

private def cum (a : ℕ) : ℕ :=
  if a < 25 then 0 else
  if a < 34 then 1313108771786136 else
  if a < 40 then 1918911707644536 else
  if a < 43 then 2156905718160336 else
  if a < 45 then 2297538542556036 else
  if a < 46 then 2363167193940696 else
  if a < 47 then 2425942425699936 else
  if a < 48 then 2486046371001336 else
  if a < 49 then 2543645985248511 else
  if a < 50 then 2598894594832536 else
  if a < 51 then 2651933260033200 else
  if a < 52 then 2702891977578936 else
  if a < 53 then 2751890744449836 else
  if a < 54 then 2799040501250136 else
  if a < 55 then 2844443970761536 else
  if a < 57 then 2930386252336686 else
  if a < 61 then 3085082359171956 else
  if a < 68 then 3394552974417072 else
  if a < 79 then 4147769103402672 else
  5250827854865736

private def scale : ℕ := 53038665200664
private def witness (a : ℕ) : ℝ := cum a / (scale:ℝ)
private def check (a b : ℕ) : Bool :=
  decide (cum a ≤ 99*scale ∧ a*(99*scale-cum a) ≤ 2450*scale ∧
    (99-a)*cum a ≤ 2450*scale ∧
    (a ≤ b → cum a ≤ cum b) ∧
    (a < b → (b-a-1)*(99*scale-cum b+cum a) ≤ 2450*scale))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem checked : ((List.range 100).all fun a =>
    (List.range 100).all fun b => check a b) = true := by decide +kernel

private theorem cert (a b : ℕ) (ha : a ≤ 99) (hb : b ≤ 99) :
    cum a ≤ 99*scale ∧ a*(99*scale-cum a) ≤ 2450*scale ∧
    (99-a)*cum a ≤ 2450*scale ∧
    (a ≤ b → cum a ≤ cum b) ∧
    (a < b → (b-a-1)*(99*scale-cum b+cum a) ≤ 2450*scale) := by
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp checked a (List.mem_range.mpr (by omega))) b (List.mem_range.mpr (by omega)))

private theorem attained : Optimal 99 witness := by
  have hp : (0:ℝ) < scale := by norm_num [scale]
  have hc : cap 99 = 2450 := rfl
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [witness,show cum 0 = 0 from rfl]
    simp
  · rw [witness,show cum 99 = 99*scale from rfl]
    push_cast
    field_simp
  · intro a b ha hb
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
      ((cert a b (ha.trans hb) hb).2.2.2.1 ha)) hp.le
  · intro b hb
    obtain ⟨m,h,_⟩ := cert b b hb hb
    have z := (Nat.cast_le (α := ℝ)).mpr h
    rw [Nat.cast_mul,Nat.cast_sub m] at z
    rw [witness,hc]
    push_cast at z ⊢
    field_simp <;> linarith only [z]
  · intro a ha
    have z := (Nat.cast_le (α := ℝ)).mpr (cert a a ha ha).2.2.1
    rw [Nat.cast_mul,Nat.cast_sub ha] at z
    rw [witness,hc]
    push_cast at z ⊢
    field_simp <;> linarith only [z]
  · intro a b ha hb
    have z := (Nat.cast_le (α := ℝ)).mpr ((cert a b (ha.le.trans hb) hb).2.2.2.2 ha)
    rw [Nat.cast_mul,Nat.cast_sub (show 1 ≤ b-a by omega),Nat.cast_sub ha.le,
        Nat.cast_add,Nat.cast_sub (cert b b hb hb).1] at z
    rw [witness,witness,hc]
    push_cast at z ⊢
    field_simp <;> linarith only [z]

private theorem small_support : support 99 witness ≤ 19 := by
  have e : levels 99 witness = ((range 100).image cum).image
      (fun x : ℕ => (x : ℝ) / scale) := by
    rw [image_image]
    rfl
  have z : ((range 100).image cum).card = 20 := by decide +kernel
  unfold support
  rw [e]
  have h := card_image_le (s := (range 100).image cum) (f := fun x : ℕ => (x : ℝ) / scale)
  omega

theorem exact99 : IsLeast {m : ℕ | ∃ F, Optimal 99 F ∧ support 99 F = m} 19 := by
  refine ⟨⟨witness,attained,le_antisymm small_support (lower99 attained)⟩,?_⟩
  rintro _ ⟨F,h,rfl⟩
  exact lower99 h

end
end SparsePrice

#print axioms SparsePrice.lower
#print axioms SparsePrice.upper
#print axioms SparsePrice.exact99
