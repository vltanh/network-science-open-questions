module

public import HakimiBonds.Cuts

@[expose] public section

open Finset
open scoped Classical

namespace HakimiBonds



def Realizes (A : Adj) (V : Finset ℕ) (d : ℕ → ℕ) : Prop :=
  Undirected A ∧ ∀ x ∈ V, row A V x = d x

def Simple (H : Adj) : Prop := Undirected H ∧ ∀ x y, H x y ≤ 1

def simplePart (A : Adj) : Adj := fun x y => if 0 < A x y then 1 else 0

/-- Reserve one copy on each edge, leaving residual half-sum u. -/
def Reserve (H : Adj) (V : Finset ℕ) (d : ℕ → ℕ) : Prop :=
  Simple H ∧ ∃ u : ℕ, ∑ x ∈ V, d x = total H V + 2*u ∧
    ∀ x ∈ V, row H V x ≤ d x ∧ d x ≤ row H V x + u

variable {A B H : Adj} {V U W S T : Finset ℕ} {d : ℕ → ℕ} {x y m t : ℕ}
  {C D E : Finset Pair} {p : Pair}

theorem simple_ok (h : Undirected A) : Simple (simplePart A) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x y
    simp [simplePart,h.symm]
  · intro x
    simp [simplePart,h.diag]
  intro x y
  unfold simplePart
  split <;> omega

theorem support_simple (A : Adj) (V : Finset ℕ) :
    support (simplePart A) V = support A V := by
  ext p
  simp only [mem_support,simplePart]
  split <;> simp_all

theorem Simple.volume (h : Simple H) (V : Finset ℕ) :
    total H V = 2*(support H V).card := by
  let w := fun (x y : ℕ) => if x < y ∧ 0 < H x y then (1:ℕ) else 0
  have hw : ∑ x ∈ V, ∑ y ∈ V, w x y = (support H V).card := by
    rw [← sum_product',show (fun p : Pair => w p.1 p.2) =
      fun p => if p.1 < p.2 ∧ 0 < H p.1 p.2 then 1 else 0 from rfl]
    simp [← sum_filter,support]
  rw [Nat.two_mul,← hw]
  calc
    _ = ∑ x ∈ V, ∑ y ∈ V, (w x y + w y x) := by
      apply sum_congr rfl
      intro x hx
      apply sum_congr rfl
      intro y hy
      have := h.2 x y
      by_cases hxy : x=y
      · subst y
        simp [w,h.1.diag]
      simp only [w,h.1.symm y x]
      split_ifs <;> omega
    _ = _ := by simp_rw [sum_add_distrib];rw [sum_comm (γ:=ℕ) (s:=V) (t:=V) (f:=fun x y => w y x)]

theorem reserve_iff (hh : Simple H) :
    Reserve H V d ↔ ∃ A, Realizes A V d ∧ support H V ⊆ support A V := by
  constructor
  · rintro ⟨_,u,hs,hb⟩
    have ht : ∑ x ∈ V, (d x - row H V x) = 2*u := by
      rw [sum_tsub_distrib _ (fun x hx => (hb x hx).1),hs]
      unfold total
      omega
    obtain ⟨A,ha,hr⟩ := matrix_exists ht (fun x hx => by have := hb x hx;omega)
    refine ⟨plus H A,⟨hh.1.plus ha,?_⟩,?_⟩
    · intro x hx
      rw [row_plus,hr x hx,Nat.add_sub_of_le (hb x hx).1]
    intro p hp
    have ⟨hx,hy,he,hp'⟩ := mem_support.mp hp
    exact mem_support.mpr ⟨hx,hy,he,Nat.add_pos_left hp' _⟩
  rintro ⟨A,⟨ha,hr⟩,he⟩
  let B : Adj := fun x y => A x y - H x y
  have hu : Undirected B :=
    ⟨fun x y => by simp [B,ha.symm x y,hh.1.symm x y],fun x => by simp [B,ha.diag]⟩
  have hp : ∀ x ∈ V, ∀ y ∈ V, x < y → H x y ≤ A x y := by
    intro x hx y hy h
    by_cases hw : 0 < H x y
    · exact (hh.2 x y).trans (mem_support.mp (he
        ((mem_support (p:=(x,y))).mpr ⟨hx,hy,h,hw⟩))).2.2.2
    omega
  have hb : ∀ x ∈ V, ∀ y ∈ V, H x y ≤ A x y := by
    intro x hx y hy
    rcases lt_trichotomy x y with h|rfl|h
    · exact hp x hx y hy h
    · simp [hh.1.diag]
    rw [ha.symm,hh.1.symm]
    exact hp y hy x hx h
  obtain ⟨u,hs⟩ := hu.even V
  have hr' : ∀ x ∈ V, row H V x + row B V x = d x := by
    intro x hx
    rw [← hr x hx]
    unfold row
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun y hy => Nat.add_sub_of_le (hb _ hx _ hy))
  refine ⟨hh,u,?_,?_⟩
  · rw [← hs]
    unfold total
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun x hx => (hr' x hx).symm)
  intro x hx
  have := hu.handshake hx
  have := hr' x hx
  omega

/-- The upper tails of the two objectives coincide, including empty fibres. -/
theorem maximum_test (V : Finset ℕ) (d : ℕ → ℕ) (t : ℕ) :
    (∃ A, Realizes A V d ∧ t ≤ beta A V) ↔
    ∃ H, Reserve H V d ∧ t ≤ beta H V := by
  constructor
  · rintro ⟨A,ha,hb⟩
    refine ⟨simplePart A,(reserve_iff (simple_ok ha.1)).mpr ⟨A,ha,?_⟩,
      hb.trans (beta_mono ?_)⟩ <;> rw [support_simple]
  rintro ⟨H,h,hb⟩
  obtain ⟨A,ha,he⟩ := (reserve_iff h.1).mp h
  exact ⟨A,ha,hb.trans (beta_mono he)⟩

end HakimiBonds
