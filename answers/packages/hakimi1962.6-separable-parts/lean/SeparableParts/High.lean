module

public import SeparableParts.Regular
public import SeparableParts.Triangle

@[expose] public section

open Multiset
open scoped Classical

namespace SeparableParts


variable {s : Multiset ℕ} {b c m D : ℕ}

theorem star_tree (d : Degrees s m D) (h : ¬Strict s) : Tree s := by
  have he : D = m := by
    by_contra! hw
    apply h
    intro z hz
    have := d.dominates z hz
    have := d.bound
    have := d.total
    exact ⟨d.positive z hz,by omega⟩
  obtain ⟨t,rfl⟩ := exists_cons_of_mem d.top
  have ht := d.total
  rw [sum_cons] at ht
  apply tree_of_test
  refine ⟨d.order,d.positive,⟨D ::ₘ 0,t,by simp,by simp;omega⟩,?_⟩
  intro g hg hd
  have hl := card_mul_le (s:=t) (x:=g) (fun z hz =>
    Nat.le_of_dvd (d.positive z (mem_cons_of_mem hz)) (hd z (mem_cons_of_mem hz)))
  rw [card_cons,sum_cons]
  linarith

theorem blocked_tree (h : Blocked s) : Tree s := by
  obtain ⟨a,p,i,j,ha,hp,hi,hj,rfl⟩ := h
  apply tree_of_test
  refine ⟨by simp,?_,?_,?_⟩
  · simp [Positive,mem_replicate]
    omega
  · refine ⟨(p+i*a) ::ₘ replicate j a,(p+j*a) ::ₘ replicate i a,?_,?_⟩
    · rw [cons_add,add_cons,← replicate_add,Nat.add_comm i j]
    simp
    omega
  intro g hg hd
  simp only [divides_cons] at hd
  have hga := hd.2.2 a (mem_replicate.mpr ⟨by omega,rfl⟩)
  have hgp := (Nat.dvd_add_left (dvd_mul_of_dvd_right hga i)).mp hd.1
  have hl := Nat.le_of_dvd ha hga
  have hm := Nat.le_of_dvd hp hgp
  simp
  linarith [Nat.mul_le_mul_left (i+j) hl]

theorem high_triangle (d : Degrees s m D)
    (hs : 2*s.card ≤ s.sum/s.gcd + 3) (ht : ¬Tree s) : Triangle s := by
  have hstrict : Strict s := by
    by_contra h
    exact ht (star_tree d h)
  have hn : 3 ≤ s.card := by
    by_contra! h
    obtain ⟨x,t,rfl⟩ := exists_head (s:=s) (by have := d.order;omega)
    have := d.order
    obtain ⟨y,rfl⟩ := card_eq_one.mp (show t.card = 1 by rw [card_cons] at h this;omega)
    simp [Strict] at hstrict
    omega
  have he : s.sum/s.gcd ≠ 2*s.card-2 := by
    intro he
    have hs' := scaled d (k:=s.card-1) (by omega) (by omega)
    exact ht (hs'.tree (by omega) (by omega))
  exact (triangle_normalized s).mpr ⟨hn,d.even,hstrict,by omega,he,fun h => ht (blocked_tree h)⟩

theorem Triangle.scaled_bound (h : Triangle s) : 2*s.card ≤ s.sum/s.gcd+3 := by
  have := ((triangle_normalized s).mp h).2.2.2.1
  omega

theorem Tree.scaled_bound (h : Tree s) : 2*s.card ≤ s.sum/s.gcd+2 := by
  have := ((tree_iff s).mp h).2.2.2
  omega

theorem Parts.no_tree (h : Parts b c s) (hn : 2 ≤ s.card)
    (ht : ¬Tree s) : b ≤ s.card-2 := by
  obtain ⟨x,t,rfl⟩ := exists_head (s:=s) (by omega)
  have := h.rank
  have := h.nonempty
  by_contra! hh
  exact ht (h.tree (by omega) (by omega))

theorem Parts.small_scale (h : Parts b c s) (hn : 2 ≤ s.card)
    (hs : s.sum/s.gcd + 3 < 2*s.card)
    (hc : c = 1 ∨ s.sum/s.gcd + 4 < 2*s.card) : b ≤ s.card-3 := by
  have ht : ¬Tree s := fun ht => by have := ht.scaled_bound;omega
  have hh := h.no_tree hn ht
  by_contra! hw
  rcases h.rank_two hn (by omega) with ⟨_,hb⟩ | ⟨_,hb⟩
  · have := hb.scaled_bound
    omega
  omega

end SeparableParts
