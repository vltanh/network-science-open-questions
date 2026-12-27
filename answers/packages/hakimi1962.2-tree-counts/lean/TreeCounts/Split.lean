module

public import TreeCounts.Minimum

@[expose] public section

open Finset Matrix
open scoped Classical

namespace TreeCounts

variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}
  {S : Finset V} {h i : V} {r : ℕ}

def Balanced (d : V → ℕ) (S : Finset V) : Prop :=
  S.Nonempty ∧ Even (∑ i ∈ S, d i) ∧ ∀ i ∈ S, 2*d i ≤ ∑ j ∈ S, d j

def Split (d : V → ℕ) (h : V) (r : ℕ) : Prop :=
  ∃ S, h ∉ S ∧ Balanced d S ∧ (∑ i ∈ S, d i) ≤ 2*r

theorem split_iff (hh : ∀ i, d i ≤ d h) (ht : ∑ i, d i = 2*(d h+r)) :
    Split d h r ↔ ∃ S, h ∉ S ∧ Balanced d S ∧ Balanced d Sᶜ := by
  have eq (S : Finset V) := (sum_add_sum_compl S d).trans ht
  constructor
  · rintro ⟨S,hs,hb,hu⟩
    refine ⟨S,hs,hb,⟨h,mem_compl.mpr hs⟩,?_,?_⟩
    · have ha : Even ((∑ i ∈ S, d i)+(∑ i ∈ Sᶜ, d i)) := by
        rw [eq]; exact even_two_mul _
      exact (Nat.even_add.mp ha).mp hb.2.1
    intro i _
    linarith [eq S,hh i]
  rintro ⟨S,hs,hb,ht⟩
  exact ⟨S,hs,hb,by linarith [eq S,ht.2.2 h (mem_compl.mpr hs)]⟩

omit [Fintype V] in
private lemma trim_pair {a : ℕ} (hs : 3*a < ∑ i ∈ S, d i)
    (hd : ∀ i ∈ S, d i ≤ a) :
    ∃ T ⊆ S, T.Nonempty ∧ Even (∑ i ∈ T, d i) ∧ (∑ i ∈ T, d i) ≤ 2*a := by
  have hc : 1 < S.card := by
    by_contra! he
    have hb := sum_le_card_nsmul S d a hd
    rw [smul_eq_mul] at hb
    have ht := Nat.mul_le_mul_right a he
    linarith
  obtain ⟨u,hu⟩ := card_pos.mp (lt_trans Nat.zero_lt_one hc)
  obtain ⟨v,hv,hne⟩ := exists_mem_ne hc u
  by_cases he : Even (d u)
  · exact ⟨{u},singleton_subset_iff.mpr hu,singleton_nonempty _,by simpa,
      by simpa using (hd u hu).trans (by omega : a ≤ 2*a)⟩
  by_cases hf : Even (d v)
  · exact ⟨{v},singleton_subset_iff.mpr hv,singleton_nonempty _,by simpa,
      by simpa using (hd v hv).trans (by omega : a ≤ 2*a)⟩
  refine ⟨{v,u},insert_subset hv (singleton_subset_iff.mpr hu),insert_nonempty _ _,?_,?_⟩
  · simp [hne,Nat.even_add,he,hf]
  simp only [sum_insert (show v ∉ ({u} : Finset V) by simp [hne]),sum_singleton]
  linarith [hd u hu,hd v hv]

omit [Fintype V] in
private lemma trim {a : ℕ} (hs : a ≤ ∑ i ∈ S, d i)
    (ho : Even (a + ∑ i ∈ S, d i)) (hd : ∀ i ∈ S, d i ≤ a) :
    ∃ T ⊆ S, a ≤ (∑ i ∈ T, d i) ∧ Even (a + ∑ i ∈ T, d i) ∧
      (∑ i ∈ T, d i) ≤ 3*a := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases le_or_gt (∑ i ∈ S, d i) (3*a) with hu|hu
    · exact ⟨S,Subset.rfl,hs,ho,hu⟩
    obtain ⟨T,ht,hn,he,hl⟩ := trim_pair hu hd
    have eq := sum_sdiff (f := d) ht
    have hn' : S \ T ⊂ S := by
      refine ⟨sdiff_subset,?_⟩
      obtain ⟨v,hv⟩ := hn
      exact fun hh => (mem_sdiff.mp (hh (ht hv))).2 hv
    have hp : Even (a + ∑ i ∈ S \ T, d i) := by
      rw [← eq,← add_assoc,Nat.even_add] at ho
      exact ho.mpr he
    obtain ⟨U,hu,h1,h2,h3⟩ := ih _ hn' (by omega) hp (fun i hi => hd i (mem_sdiff.mp hi).1)
    exact ⟨U,hu.trans sdiff_subset,h1,h2,h3⟩

omit [Fintype V] in
lemma parity_guard (hn : ¬Split d h r) (hh : i ≠ h) (hi : 2*d i ≤ r)
    (hs : h ∉ S) (ht : i ∉ S) (hd : ∀ j ∈ S, d j ≤ d i)
    (he : Even (d i + ∑ j ∈ S, d j)) : (∑ j ∈ S, d j) < d i := by
  by_contra! hb
  obtain ⟨T,ht',hl,ho,hu⟩ := trim hb he hd
  have hi' : i ∉ T := mt (fun h => ht' h) ht
  have hs' : h ∉ T := mt (fun h => ht' h) hs
  refine hn ⟨insert i T,by simp [Ne.symm hh,hs'],?_,?_⟩
  · refine ⟨insert_nonempty _ _,by rwa [sum_insert hi'],?_⟩
    intro j hj
    rw [sum_insert hi']
    rcases mem_insert.mp hj with rfl|hj
    · omega
    linarith [hd j (ht' hj)]
  rw [sum_insert hi']
  omega

end TreeCounts
