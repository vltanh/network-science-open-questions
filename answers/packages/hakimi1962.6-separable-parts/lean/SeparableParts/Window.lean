module

public import SeparableParts.Candidates

@[expose] public section

open Multiset
open scoped Classical

namespace SeparableParts


variable {s t : Multiset ℕ} {x y D b : ℕ}

theorem window_peel (h : Window (x ::ₘ y ::ₘ s) b)
    (hi : Interior (x ::ₘ y ::ₘ s) b) (hb : 3 ≤ b) (hy : x < y)
    (ho : ∀ z ∈ s, x ≤ z)
    (hw : ∀ z ∈ s, 2*z + 2*(s.card+2) + 2*x ≤ (x ::ₘ y ::ₘ s).sum+2*b+2) :
    Window ((y-x) ::ₘ s) (b-1) := by
  have hp := h.positive
  have hn := h.rank
  have he := h.even
  have hs := h.size
  have hr := h.roots y (by simp)
  simp only [positive_cons] at hp
  simp only [card_cons,sum_cons] at hn he hs hr hw
  refine ⟨positive_cons.mpr ⟨by omega,hp.2.2⟩,peel_even hy h.even,?_,?_,?_,?_⟩
  · rw [card_cons]
    omega
  · rw [card_cons,sum_cons]
    by_cases hx : x=1
    · omega
    have := card_mul_le ho
    have : 2*s.card ≤ s.card*x := by nlinarith [show 2 ≤ x by omega]
    omega
  · have hl := hi.1
    rw [count_cons,count_cons] at hl
    rw [count_cons]
    by_cases hx : x=1
    · split_ifs at hl ⊢ <;> omega
    have hz : s.count 1 = 0 := count_eq_zero.mpr (fun h => by have := ho 1 h;omega)
    split <;> omega
  intro z hz
  rw [card_cons,sum_cons]
  rcases mem_cons.mp hz with rfl | hz
  · omega
  have := hw z hz
  omega

theorem peel_one (h : Window (1 ::ₘ y ::ₘ s) b) (hi : Interior (1 ::ₘ y ::ₘ s) b)
    (hb : 3 ≤ b) (hy : 1 < y) : Window ((y-1) ::ₘ s) (b-1) := by
  apply window_peel h hi hb hy (fun z hz => h.positive z (by simp [hz]))
  intro z hz
  have ht := hi.2 z (by simp [hz])
  simp only [card_cons] at ht
  omega

theorem peel_largest (h : Window (x ::ₘ D ::ₘ s) b) (hi : Interior (x ::ₘ D ::ₘ s) b)
    (hb : 3 ≤ b) (hx : 2 ≤ x) (hD : x < D)
    (ho : ∀ z ∈ s, x ≤ z ∧ z ≤ D) : Window ((D-x) ::ₘ s) (b-1) := by
  apply window_peel h hi hb hD (fun z hz => (ho z hz).1)
  intro z hz
  have hz' := (ho z hz).2
  have hn := h.rank
  obtain ⟨u,rfl⟩ := exists_cons_of_mem hz
  simp only [card_cons,sum_cons] at hn ⊢
  have ht := card_mul_le (s:=u) (x:=x) (fun w hw => (ho w (mem_cons_of_mem hw)).1)
  have : 2*u.card + x ≤ u.card*x + 2 := by nlinarith
  omega

theorem leaves_absent (h : ∀ z ∈ s, 2 ≤ z) : s.count 1 = 0 :=
  count_eq_zero.mpr (fun hm => by have := h 1 hm;omega)

theorem parity_two (h : ParityTest (2 ::ₘ D ::ₘ s) b) (hb : 1 ≤ b) (hd : 2 < D) :
    ParityTest ((D-2) ::ₘ s) (b-1) := by
  intro ht
  rcases divides_cons.mp ht with ⟨he,hs⟩
  specialize h (divides_cons.mpr ⟨dvd_refl _,divides_cons.mpr
    ⟨(Nat.dvd_sub_iff_left hd.le (dvd_refl _)).mp he,hs⟩⟩)
  simp only [card_cons,sum_cons] at h ⊢
  omega

theorem parity_many (h : Window (x ::ₘ s) b) (ho : ∀ z ∈ s, 3 ≤ z) :
    ParityTest (x ::ₘ s) b := by
  intro hd
  have hn := h.rank
  rw [card_cons] at hn
  rw [card_cons,sum_cons]
  have ht := card_mul_le (s:=s) (x:=4) (fun z hz => by
    have := ho z hz
    have := hd z (mem_cons_of_mem hz)
    omega)
  omega

theorem mixed {z : ℕ} (h : z ∈ s) (hz : ¬2 ∣ z) : ParityTest s b :=
  fun hd => (hz (hd z h)).elim

end SeparableParts
