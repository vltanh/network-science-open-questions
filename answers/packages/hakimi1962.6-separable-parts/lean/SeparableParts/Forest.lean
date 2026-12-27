module

public import SeparableParts.Degrees
public import SeparableParts.Exchange

@[expose] public section

open Multiset
open scoped Classical

namespace SeparableParts


variable {s t : Multiset ℕ} {m D b c x y k g : ℕ}

theorem Block.tight (h : Block s) (hs : s.sum+2 = 2*s.card) : s.card = 2 := by
  have := h.order
  by_contra! ht
  have hmin := h.minimum (by omega)
  have := card_mul_le hmin
  omega

theorem Parts.forest_bound (h : Parts b c s) :
    2*s.card ≤ s.sum+2*c ∧ (2*s.card = s.sum+2*c → s.card = b+c) := by
  induction h with
  | empty => simp
  | isolated bl _ ih =>
    have hd := bl.dense
    rw [card_add,sum_add]
    refine ⟨by omega,fun hh => ?_⟩
    have := bl.tight (by omega)
    omega
  | attach bl _ ih =>
    have hd := bl.dense
    rw [card_cons,card_add,sum_cons,sum_add]
    simp only [card_cons,sum_cons] at ih hd
    refine ⟨by omega,fun hh => ?_⟩
    have ht := bl.tight (by rw [card_cons,sum_cons];omega)
    rw [card_cons] at ht
    omega

theorem many_pairs (hg : 0 < g) (k : ℕ) :
    Parts k k (replicate (2*k) g) := by
  induction k with
  | zero => simpa using Parts.empty
  | succ k ih =>
    have h := Parts.isolated (bundle hg) ih
    rw [show 2*(k+1) = 2*k+1+1 by omega,replicate_succ,replicate_succ]
    rwa [cons_add,cons_add,zero_add] at h

theorem scaled_forest {s : Multiset ℕ} {k : ℕ}
    (hg : 0 < g) (hn : k+1 ≤ s.card) (hs : s.sum = 2*k*g)
    (hp : Positive s) (hd : Divides g s) (hm : ∀ z ∈ s, z ≤ k*g) :
    Parts k (s.card-k) s := by
  by_cases ht : ∀ z ∈ s, z = g
  · have he := eq_replicate_of_mem ht
    have hsum := congrArg sum he
    simp at hsum
    have hk := Nat.mul_right_cancel hg (hsum.symm.trans hs)
    have hu := he
    rw [hk] at hu
    rw [hk,Nat.two_mul,Nat.add_sub_cancel,hu]
    exact many_pairs hg k
  have hlarge : ∃ z ∈ s, g < z := by
    push Not at ht
    obtain ⟨z,hz,he⟩ := ht
    exact ⟨z,hz,(Nat.le_of_dvd (hp z hz) (hd z hz)).lt_of_ne he.symm⟩
  have hk : 2 ≤ k := by
    obtain ⟨z,hz,he⟩ := hlarge
    have := hm z hz
    by_contra! hf
    nlinarith
  obtain ⟨x,D,t,rfl,h,ho⟩ := ordered (s:=s) (by omega)
  have hx : x = g := by
    by_contra! h'
    have hl := next_multiple (hd x (mem_cons_self ..)) (hp x (mem_cons_self ..)) h'.symm
    have hb : ∀ z ∈ x ::ₘ D ::ₘ t, 2*g ≤ z := by
      intro z hz
      simp only [mem_cons] at hz
      rcases hz with rfl | rfl | hz
      · exact hl
      · exact hl.trans h
      exact hl.trans (ho z hz).1
    have hw := card_mul_le hb
    linarith [Nat.mul_le_mul_right g hn]
  subst x
  have hD : g < D := by
    obtain ⟨z,hz,he⟩ := hlarge
    simp only [mem_cons] at hz
    rcases hz with rfl | rfl | hz
    · omega
    · exact he
    exact he.trans_le (ho z hz).2
  have hDm := hm D (by simp)
  have hk' : (k-1)*g + g = k*g := by rw [Nat.sub_mul,one_mul];omega
  have hu : ∀ z ∈ (D-g) ::ₘ t, z ≤ (k-1)*g := by
    intro z hz
    rcases mem_cons.mp hz with rfl | hz
    · omega
    have hz' := (ho z hz).2
    have hdz := hd z (by simp [hz])
    have hzsum : z ≤ t.sum := by
      obtain ⟨v,hv⟩ := exists_cons_of_mem hz
      rw [hv,sum_cons]
      omega
    have hl : z < k*g := by
      simp only [sum_cons] at hs
      linarith
    have := narrow_step hdz (dvd_mul_left _ _) hl
    omega
  simp only [positive_cons] at hp
  simp only [divides_cons] at hd
  simp only [sum_cons] at hs
  simp only [card_cons] at hn
  have h' := scaled_forest (s:=(D-g) ::ₘ t) (k:=k-1) hg (by rw [card_cons];omega)
    (by rw [sum_cons];linarith [Nat.sub_add_cancel hD.le])
    (positive_cons.mpr ⟨by omega,hp.2.2⟩)
    (divides_cons.mpr ⟨Nat.dvd_sub hd.2.1 (dvd_refl _),hd.2.2⟩) hu
  have hw := Parts.leaf hg h'
  rw [Nat.add_sub_of_le hD.le,Nat.sub_add_cancel (by omega : 1 ≤ k)] at hw
  simp only [card_cons] at hw ⊢
  convert hw using 1
  omega
termination_by k
decreasing_by omega

theorem sparse (d : Degrees s m D) (hn : m+1 ≤ s.card) :
    Parts m (s.card-m) s := by
  apply scaled_forest (g:=1) (by decide) hn (by simp [d.total]) d.positive
      (fun _ _ => one_dvd _)
  intro z hz
  simpa using (d.dominates z hz).trans d.bound

theorem scaled (d : Degrees s m D) (hn : k+1 ≤ s.card)
    (hs : s.sum/s.gcd = 2*k) : Parts k (s.card-k) s := by
  have hd : Divides s.gcd s := fun _ hz => Multiset.gcd_dvd hz
  have ht := Nat.mul_div_cancel' hd.sum
  rw [hs,mul_comm] at ht
  apply scaled_forest d.gcd_pos hn ht.symm d.positive hd
  intro z hz
  have := (d.dominates z hz).trans d.bound
  linarith [d.total]

theorem tree_case (d : Degrees s m D) (hn : m+1 = s.card) :
    Parts (s.card-1) 1 s := by
  have hs := sparse d hn.le
  rw [← hn] at hs ⊢
  simpa using hs

end SeparableParts
