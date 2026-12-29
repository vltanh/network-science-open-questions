module

public import ShoreMatch.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ShoreMatch

variable {V I C E A : Type}

@[simp] lemma opp_opp (a : Ends A) : opp (opp a) = a := by simp [opp]

lemma shore_disjoint {c : I → C} {r : I → Prop} {P : I → V → Prop}
    (hp : Pieces c r P) (s : Ends I) (x : V)
    (h : Shore c P s x) (k : Shore c P (opp s) x) : False := by
  rcases s with ⟨i,_|_⟩ <;> simp only [Shore,opp,Bool.not_true,Bool.not_false,
    Bool.false_eq_true, ↓reduceIte] at h k
  · obtain ⟨j,hj,n,p⟩ := h
    exact n (hp.2.1 i j x hj k p)
  obtain ⟨j,hj,n,p⟩ := k
  exact n (hp.2.1 i j x hj h p)

private def Good (c : I → C) (P : I → V → Prop) (x : Ends E → V) (i : I) (d : Ends E) :=
  P i (x d) ∧ ∃ j, Same c i j ∧ i ≠ j ∧ P j (x (opp d))

private lemma distinctEnds {c : I → C} {r : I → Prop} {P : I → V → Prop}
    (hp : Pieces c r P) {x : Ends E → V} {i j : I} {d e : Ends E}
    (h : Good c P x i d) (k : Good c P x j e) (hc : Same c i j) (he : d.1 = e.1) :
    i = j ∨ P j (x (opp d)) := by
  rcases d with ⟨a,_|_⟩ <;> rcases e with ⟨b,_|_⟩ <;> simp only at he <;> subst b
  · exact Or.inl (hp.2.1 i j _ hc h.1 k.1)
  · exact Or.inr k.1
  · exact Or.inr k.1
  exact Or.inl (hp.2.1 i j _ hc h.1 k.1)

private lemma distribute {c : I → C} {r : I → Prop} {P : I → V → Prop}
    (hp : Pieces c r P) {x : Ends E → V} (hx : Connected c P x)
    (S : Finset I) (hn : ∀ i ∈ S, ¬ r i) :
    ∃ g : I → Ends E, (∀ i, Good c P x i (g i)) ∧
      ∀ i ∈ S, ∀ j ∈ S, Same c i j → (g i).1 = (g j).1 → i = j := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨a,ha⟩ := hs
      obtain ⟨b,⟨hab,hb⟩,_⟩ := hp.2.2.1 a
      let U := S.filter (Same c a)
      have au : a ∈ U := mem_filter.mpr ⟨ha,rfl⟩
      have bu : b ∉ U := fun h => hn _ (mem_filter.mp h).1 hb
      obtain ⟨i,j,d,hi,hj,hij,hd,he⟩ := hx U a b au bu hab (fun _ h => (mem_filter.mp h).2)
      obtain ⟨hiS,hai⟩ := mem_filter.mp hi
      have hgd : Good c P x i d := ⟨hd,j,hij,fun h => hj (h ▸ hi),he⟩
      obtain ⟨g,hg,hinj⟩ := ih _ (erase_ssubset hiS)
        (fun p h => hn p (mem_of_mem_erase h))
      have uniq (p : I) (h : p ∈ S) (hc : Same c i p) (e : d.1 = (g p).1) : i = p := by
        rcases distinctEnds hp hgd (hg p) hc e with h'|h'
        · exact h'
        have eq := hp.2.1 j p _ (Eq.trans (Eq.symm hij) hc) he h'
        exact (hj (mem_filter.mpr ⟨eq.symm ▸ h, Eq.trans hai hij⟩)).elim
      refine ⟨fun p => if p = i then d else g p, ?_, ?_⟩
      · intro p
        by_cases h : p = i <;> simp only [h, ↓reduceIte]
        · subst p
          exact hgd
        exact hg _
      intro p h q k hc
      by_cases ep : p = i
      · subst p
        by_cases eq : q = i
        · exact fun _ => eq.symm
        simp only [ite_eq_right eq]
        exact uniq q k hc
      by_cases eq : q = i
      · subst q
        simp only [ite_eq_right ep]
        exact fun e => (uniq p h (Eq.symm hc) e.symm).symm
      simp only [ite_eq_right ep, ite_eq_right eq]
      exact hinj _ (mem_erase.mpr ⟨ep,h⟩) _ (mem_erase.mpr ⟨eq,k⟩) hc
    have haveEdge (i : I) : ∃ d, Good c P x i d := by
      obtain ⟨j,h,n⟩ := hp.2.2.2 i
      obtain ⟨p,q,d,hp',hq,hc,h₁,h₂⟩ := hx {i} i j (mem_singleton_self i)
        (by simpa using Ne.symm n) h (by simp [Same])
      obtain rfl := mem_singleton.mp hp'
      exact ⟨d,h₁,q,hc,fun e => hq (by simp [e]),h₂⟩
    obtain ⟨g,hg⟩ := Classical.axiomOfChoice haveEdge
    exact ⟨g,hg,fun i h => (hs ⟨i,h⟩).elim⟩

/-- Allocate disjoint occurrences to nonspecial pieces within each clump. See `lem:allocate`. -/
theorem allocate (V I C E : Type) [Fintype I] (c : I → C) (r : I → Prop)
    (P : I → V → Prop) (hp : Pieces c r P) (x : Ends E → V)
    (hx : Connected c P x) : ∃ a, Allocated c r P x a := by
  obtain ⟨g,hg,hg'⟩ := distribute hp hx (univ.filter fun i => ¬ r i)
    (fun _ h => (mem_filter.mp h).2)
  let a : Ends I → Ends E := fun s => if s.2 then g s.1 else opp (g s.1)
  refine ⟨a,?_,?_,?_⟩
  · rintro ⟨i,_|_⟩ <;> simp [a,opp]
  · rintro ⟨i,_|_⟩
    · exact (hg i).2
    exact (hg i).1
  have fst (s : Ends I) : (a s).1 = (g s.1).1 := by
    unfold a
    split <;> rfl
  rintro s t h ⟨hne,he,hs,ht⟩
  exact hne (hg' _ (mem_filter.mpr ⟨mem_univ _,hs⟩) _ (mem_filter.mpr ⟨mem_univ _,ht⟩)
    he (by rw [← fst s, ← fst t, h]))

end ShoreMatch
