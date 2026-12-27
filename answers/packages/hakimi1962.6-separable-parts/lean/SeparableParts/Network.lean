module

public import SeparableParts.Blocks
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

open Finset
open scoped Classical

namespace SeparableParts.Graph


/-- A multiplicity matrix restricted to a finite set of natural labels. -/
abbrev Adj := ℕ → ℕ → ℕ

structure Undirected (A : Adj) : Prop where
  symm : ∀ x y, A x y = A y x
  diag : ∀ x, A x x = 0

def seq (V : Finset ℕ) (d : ℕ → ℕ) : Multiset ℕ := V.val.map d

def row (A : Adj) (V : Finset ℕ) (x : ℕ) : ℕ := ∑ y ∈ V, A x y

def total (A : Adj) (V : Finset ℕ) : ℕ := ∑ x ∈ V, row A V x

def Closed (A : Adj) (V U : Finset ℕ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ V, 0 < A x y → y ∈ U

def Connected (A : Adj) (V : Finset ℕ) : Prop :=
  ∀ U ⊆ V, U.Nonempty → Closed A V U → U = V

structure Nonseparable (A : Adj) (V : Finset ℕ) : Prop where
  order : 2 ≤ V.card
  whole : Connected A V
  delete : ∀ x ∈ V, Connected A (V.erase x)

variable {A B : Adj} {U V W : Finset ℕ} {d f : ℕ → ℕ} {x y m : ℕ}

@[simp] theorem seq_card (V : Finset ℕ) (d : ℕ → ℕ) : (seq V d).card = V.card := by
  simp [seq]

@[simp] theorem seq_sum (V : Finset ℕ) (d : ℕ → ℕ) :
    (seq V d).sum = ∑ x ∈ V, d x := rfl

@[simp] theorem mem_seq : m ∈ seq V d ↔ ∃ x ∈ V, d x = m := by
  simp [seq]

theorem row_erase (hx : x ∈ V) : row A (V.erase x) y + A y x = row A V y :=
  sum_erase_add V (A y) hx

theorem row_upper (hy : y ∈ V) : A x y ≤ row A V x :=
  single_le_sum (f:=A x) (fun _ _ => Nat.zero_le _) hy

theorem neighbor (h : 0 < row A V x) : ∃ y ∈ V, 0 < A x y :=
  (sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h

theorem Undirected.own (h : Undirected A) (hx : x ∈ V) :
    row A (V.erase x) x = row A V x := by
  have ht := row_erase (A:=A) (y:=x) hx
  rwa [h.diag,add_zero] at ht

theorem Undirected.handshake (h : Undirected A) (hx : x ∈ V) :
    total A (V.erase x) + 2*row A V x = total A V := by
  have he : ∑ y ∈ V.erase x, row A V y = total A (V.erase x)+row A V x := by
    rw [← h.own hx]
    unfold total row
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    rw [h.symm x]
    exact (row_erase hx).symm
  have ht := sum_erase_add V (row A V) hx
  rw [he] at ht
  unfold total at *
  omega

theorem Undirected.even (h : Undirected A) (V : Finset ℕ) : 2 ∣ total A V := by
  induction V using Finset.induction_on with
  | empty => simp [total]
  | @insert x U hx ih =>
    have hh := h.handshake (mem_insert_self x U)
    rw [erase_insert hx] at hh
    omega

theorem Connected.cross (h : Connected A V) (hu : U ⊆ V) (hn : U.Nonempty)
    (hne : U ≠ V) : ∃ x ∈ U, ∃ y ∈ V, y ∉ U ∧ 0 < A x y := by
  by_contra! hf
  exact hne (h U hu hn (fun x hx y hy ht => by_contra fun hw =>
    (hf x hx y hy hw).not_gt ht))

theorem Connected.positive (h : Connected A V) (hn : 2 ≤ V.card)
    (hx : x ∈ V) : 0 < row A V x := by
  have hs : ({x} : Finset ℕ) ⊆ V := singleton_subset_iff.mpr hx
  have he : ({x} : Finset ℕ) ≠ V := by
    intro he
    rw [← he,card_singleton] at hn
    omega
  obtain ⟨y,hy,z,hz,_,ht⟩ := h.cross hs (singleton_nonempty _) he
  obtain rfl := mem_singleton.mp hy
  exact ht.trans_le (row_upper hz)

theorem Connected.lower (h : Connected A V) (ha : Undirected A) :
    2*V.card ≤ total A V + 2 := by
  rcases V.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · simp
  let F := V.powerset.filter fun T => T.Nonempty ∧ 2*T.card ≤ total A T + 2
  have hinit : ({x} : Finset ℕ) ∈ F := by
    apply mem_filter.mpr
    exact ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx),singleton_nonempty _,
      by rw [card_singleton];omega⟩
  obtain ⟨U,hu,hmax⟩ := F.exists_max_image card ⟨_,hinit⟩
  rcases mem_filter.mp hu with ⟨hu,hn,hh⟩
  have ht := mem_powerset.mp hu
  by_cases he : U=V
  · rwa [← he]
  obtain ⟨z,hz,y,hy,hn',hzy⟩ := h.cross ht hn he
  have hp : 0 < row A (insert y U) y := by
    rw [ha.symm] at hzy
    exact hzy.trans_le (row_upper (mem_insert_of_mem hz))
  have hsum := ha.handshake (mem_insert_self y U)
  rw [erase_insert hn'] at hsum
  have hk := hmax (insert y U) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hy ht),
    insert_nonempty _ _,by rw [card_insert_of_notMem hn'];omega⟩)
  rw [card_insert_of_notMem hn'] at hk
  omega

theorem Nonseparable.local_test (h : Nonseparable A V) (ha : Undirected A) :
    Block (seq V (row A V)) := by
  refine ⟨by rw [seq_card];exact h.order,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_seq.mp hz
    exact h.whole.positive h.order hx
  · exact ha.even V
  · intro hn z hz
    obtain ⟨x,hx,rfl⟩ := mem_seq.mp hz
    obtain ⟨y,hy,hxy⟩ := neighbor (h.whole.positive h.order hx)
    have he : x ≠ y := by rintro rfl;rw [ha.diag] at hxy;omega
    rw [seq_card] at hn
    have ht := (h.delete y hy).positive (by rw [card_erase_of_mem hy];omega)
      (mem_erase.mpr ⟨he,hx⟩)
    have := row_erase (A:=A) (y:=x) hy
    omega
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_seq.mp hz
  rw [seq_card]
  change 2*row A V x+2*V.card ≤ total A V+4
  have := ha.handshake hx
  have := card_erase_add_one hx
  have := (h.delete x hx).lower ha
  omega

theorem Connected.mono (h : Connected A V)
    (hm : ∀ x ∈ V, ∀ y ∈ V, 0 < A x y → 0 < B x y) :
    Connected B V := by
  intro U hu hn hc
  exact h U hu hn (fun x hx y hy hxy => hc x hx y hy (hm x (hu hx) y hy hxy))

theorem Nonseparable.mono (h : Nonseparable A V)
    (hm : ∀ x ∈ V, ∀ y ∈ V, 0 < A x y → 0 < B x y) :
    Nonseparable B V := by
  refine ⟨h.order,h.whole.mono hm,fun z hz => (h.delete z hz).mono ?_⟩
  exact fun x hx y hy => hm x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)

end SeparableParts.Graph
