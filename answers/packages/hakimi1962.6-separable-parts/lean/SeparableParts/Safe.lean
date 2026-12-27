module

public import SeparableParts.Frequencies
public import SeparableParts.Results

@[expose] public section

open Multiset
open scoped Classical

namespace SeparableParts



/-- Every integer between two connected counts occurs. -/
def Full (s : Multiset ℕ) : Prop :=
  ∀ l b u, Parts l 1 s → Parts u 1 s → l ≤ b → b ≤ u → Parts b 1 s

variable {h : List ℕ} {s : Multiset ℕ} {b m D : ℕ}

theorem support_three (hs : 3 ≤ s.toFinset.card) (x y : ℕ) :
    ¬∀ z ∈ s, z=x ∨ z=y := by
  intro h
  have hh : s.toFinset ⊆ ({x,y} : Finset ℕ) := by
    intro z hz
    simpa using h z (mem_toFinset.mp hz)
  have hc := Finset.card_le_card hh
  have : ({x,y} : Finset ℕ).card ≤ 2 := by
    by_cases hx : x=y <;> simp [hx]
  omega

theorem Sorted.test (hs : Sorted h) (hf : Frequencies h s)
    (hn : 5 ≤ s.card) (hw : 2*s.card ≤ weight h+1) (d : Degrees s m D)
    (h0 : Window s b) : Eligible s b := by
  have hh : 3 ≤ s.toFinset.card := by
    rw [hf.support]
    apply hs.many <;> rwa [← hf.card]
  have ht := h0.rank
  refine ⟨h0,?_,?_,?_,?_,?_⟩
  · intro he
    have := hf.weighted hs d.positive he
    omega
  · intro x y t he _ _ h2
    have hc := hs.no_large hf hn hw 2
    have hr := eq_replicate_of_mem h2
    rw [he,card_cons,card_cons] at hc
    rw [count_cons,count_cons] at hc
    have ht : t.count 2 = t.card := by simpa using congrArg (count 2) hr
    omega
  · intro _ hl
    by_contra hn1
    apply support_three hh 2 3
    intro z hz
    have := d.positive z hz
    have := hl z hz
    have : z ≠ 1 := fun h => hn1 (h ▸ hz)
    omega
  · intro _ hl
    exact (support_three hh 1 3 hl).elim
  intro _ hl
  exact support_three hh 3 3 (fun z hz => .inl (hl z hz))

theorem Sorted.full (hs : Sorted h) (hf : Frequencies h s)
    (hn : 5 ≤ s.card) (hw : 2*s.card ≤ weight h+1) (d : Degrees s m D) :
    Full s := by
  intro l b u hl hu ha hb
  rcases hb.eq_or_lt with rfl | hb
  · exact hu
  have hr := hu.rank
  have he : weight h ≤ s.sum/s.gcd := by
    rw [Nat.le_div_iff_mul_le d.gcd_pos]
    exact hf.weighted hs d.positive (fun _ hz => Multiset.gcd_dvd hz)
  have hsum : 2*s.card ≤ s.sum := by
    have hdiv := Nat.div_le_self s.sum s.gcd
    have := d.total
    omega
  by_cases hc : b+3 ≤ s.card
  · exact eligible_parts (hs.test hf hn hw d (window_of_lower hl ha hc hsum))
  rw [show b = s.card-2 by omega,connected_near_iff d]
  have hh := hl.hub D d.top
  have := d.total
  refine ⟨by omega,by omega,by omega,?_⟩
  rintro ⟨a,p,i,j,_,_,_,_,he⟩
  have ht := hs.no_large hf hn hw a
  rw [he,count_cons,count_cons,count_replicate_self,card_cons,card_cons,card_replicate] at ht
  omega


theorem full_constant_odd {n q : ℕ} (hn : 5 ≤ n) (ho : n%2=1)
    (d : Degrees (replicate n q) m D) : Full (replicate n q) := by
  have he : 2 ∣ n*q := by simpa using d.even
  have hp := d.positive q (mem_replicate.mpr ⟨by omega,rfl⟩)
  have hq : 2 ∣ q := by
    have := Nat.mod_eq_zero_of_dvd he
    rw [Nat.mul_mod,ho] at this
    omega
  have hd : Divides q (replicate n q) := by
    intro z hz
    rw [(mem_replicate.mp hz).2]
  have he' : Divides 2 (replicate n q) := fun z hz => dvd_trans hq (hd z hz)
  have hs : (replicate n q).sum = n*q := by simp
  have hsum : 2*(replicate n q).card ≤ (replicate n q).sum := by
    rw [card_replicate,hs,mul_comm 2]
    exact Nat.mul_le_mul_left _ (by omega)
  intro l b u hl hu ha hb
  rcases ha.eq_or_lt with rfl | ha
  · exact hl
  have h1 := (hl.connected_leaves rfl).2.2 hsum
  have h3 : 3 ≤ q := by
    have := (hu.parity he').2
    rw [card_replicate,hs] at this
    by_contra! h
    rw [show q=2 by omega] at this
    omega
  have hg := Nat.le_of_dvd d.gcd_pos (Multiset.dvd_gcd.mpr hd)
  have hv : (replicate n q).sum/(replicate n q).gcd ≤ n := by
    apply Nat.div_le_of_le_mul
    rw [hs,mul_comm n]
    exact Nat.mul_le_mul_right n hg
  have ht := hu.small_scale d.order (by rw [card_replicate];omega) (.inl rfl)
  rw [card_replicate] at ht
  exact constant_connected h3 he (by omega) (by omega) (by omega)

end SeparableParts
