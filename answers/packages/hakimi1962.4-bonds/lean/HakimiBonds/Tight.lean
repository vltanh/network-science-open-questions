module

public import HakimiBonds.Deficit

@[expose] public section

open Finset
open scoped Classical

namespace HakimiBonds



def MaximalReserve (H : Adj) (V : Finset ℕ) (d : ℕ → ℕ) : Prop :=
  Reserve H V d ∧ ∀ G, Reserve G V d → support H V ⊆ support G V →
    support G V = support H V

def omitted (H : Adj) : Adj := fun x y => if x ≠ y ∧ H x y = 0 then 1 else 0

variable {A B H : Adj} {V U W S T : Finset ℕ} {d : ℕ → ℕ} {x y m t : ℕ}
  {C E : Finset Pair} {p : Pair}

variable {D u : ℕ}

theorem omitted_ok (hh : Simple H) : Simple (omitted H) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x y
    simp [omitted,ne_comm,hh.1.symm]
  · intro x
    simp [omitted]
  intro x y
  unfold omitted
  split <;> omega

theorem omitted_row (H : Adj) (V : Finset ℕ) (x : ℕ) :
    row (omitted H) V x = (absent H V x).card := by
  have he : absent H V x = V.filter (fun y => x ≠ y ∧ H x y = 0) := by
    ext y
    simp [absent,ne_comm]
    tauto
  rw [he,card_filter]
  rfl

theorem pair_cap (hh : Simple H) (hx : x ∈ V) (hy : y ∈ V) (hne : x ≠ y) :
    (absent H V x).card + (absent H V y).card ≤ holes H V + 1 := by
  have h := omitted_ok hh
  have ht : total (omitted H) V = 2*holes H V := by
    simp only [total,omitted_row,holes_total hh]
  have hi := h.1.handshake hx
  have hj := h.1.handshake (mem_erase.mpr ⟨hne.symm,hy⟩)
  have hr := row_erase (A:=omitted H) (y:=y) hx
  have hu := h.2 y x
  rw [← omitted_row,← omitted_row]
  omega

theorem add_missing (hh : Simple H) (he : 0 < omitted H x y) :
    Simple (plus H (edge x y)) := by
  unfold omitted at he
  split at he
  · rename_i h
    refine ⟨hh.1.plus (edge_ok h.1),?_⟩
    intro i j
    have hu := hh.2 i j
    unfold plus edge
    split
    · have hs := hh.1.symm x y
      grind
    omega
  omega

theorem tight_witness (h : MaximalReserve H V d) (hs : ∑ i ∈ V, d i = total H V + 2*u)
    (hb : ∀ i ∈ V, row H V i ≤ d i ∧ d i ≤ row H V i + u)
    (hu : 0 < u) (hx : x ∈ V) (hy : y ∈ V) (he : 0 < omitted H x y)
    (hp : row H V x < d x) (hq : row H V y < d y) :
    ∃ z ∈ V, z ≠ x ∧ z ≠ y ∧ d z = row H V z + u := by
  by_contra! hh
  let G := plus H (edge x y)
  have hg : Simple G := add_missing h.1.1 he
  have ho : x ≠ y ∧ H x y = 0 := by
    unfold omitted at he
    split at he <;> simp_all
  have hr : Reserve G V d := by
    refine ⟨hg,u-1,?_,?_⟩
    · have ht : total G V = total H V + 2 := by
        simp only [G,total,row_plus,edge_row hx hy,sum_add_distrib,pin_sum hx hy ho.1]
      omega
    intro z hz
    have := hb z hz
    rw [show row G V z = row H V z + pin x y z by rw [row_plus,edge_row hx hy]]
    unfold pin
    split
    · rename_i h'
      rcases h' with rfl|rfl <;> omega
    rename_i h'
    have := hh _ hz (not_or.mp h').1 (not_or.mp h').2
    omega
  have heq := h.2 G hr (by
    intro p he'
    obtain ⟨a,b,c,e⟩ := mem_support.mp he'
    exact mem_support.mpr ⟨a,b,c,Nat.add_pos_left e _⟩)
  have hn : ∀ p ∈ support G V, p ∈ support H V := fun _ hp' => heq ▸ hp'
  have him := hn (x,y)
  have hjm := hn (y,x)
  simp [G,plus,edge,hx,hy,ho.2,h.1.1.1.symm y x] at him hjm
  omega

end HakimiBonds
