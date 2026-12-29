module

public import SparseColours.Reserve

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {n q m a : ℕ}
abbrev Edges (n : ℕ) := Graph (Fin n)

/-- The last colour is forbidden at all vertices of S. -/
def allowedWith (q : ℕ) (S : Finset (Fin n)) (x : Edges n) : ℝ :=
  if ∃ c : Fin n → Fin (q+1), proper x c ∧ ∀ v ∈ S, c v ≠ Fin.last q then 1 else 0

lemma allowed_nn (q : ℕ) (S : Finset (Fin n)) (x : Edges n) :
    0 ≤ allowedWith q S x := by unfold allowedWith; split <;> simp

lemma allowed_lower (q : ℕ) [NeZero q] (S : Finset (Fin n)) (x : Edges n) :
    feasible q 0 x ≤ allowedWith q S x := by
  by_cases h : opt q x ≤ 0
  · obtain ⟨c,hc⟩ := (feasible_iff _).mp h
    have hh : proper x (fun v => (c v).castSucc) :=
      fun e he => (Fin.castSucc_injective _).ne (hc _ he)
    rw [feasible,ite_eq_left h,allowedWith,ite_eq_left ⟨_,hh,fun _ _ => Fin.castSucc_ne_last _⟩]
  rw [feasible,ite_eq_right h]
  exact allowed_nn _ _ _

lemma allowed_upper (q : ℕ) (S : Finset (Fin n)) (x : Edges n) :
    allowedWith q S x ≤ feasible (q+1) 0 x := by
  unfold allowedWith
  split
  · rename_i h
    obtain ⟨c,hc,_⟩ := h
    rw [feasible,ite_eq_left ((feasible_iff _).mpr ⟨c,hc⟩)]
  · exact feasible_nonneg _ _ _

def embedAway (u : Fin (n+1)) : Pair (Fin n) → Pair (Fin (n+1)) := edgeMap u.succAboveEmb

lemma embed_inj (u : Fin (n+1)) : Function.Injective (embedAway u) := by
  intro e d he
  apply Subtype.ext
  exact Prod.ext (u.succAboveEmb.injective (congrArg (fun j => j.val.1) he))
    (u.succAboveEmb.injective (congrArg (fun j => j.val.2) he))

lemma outside_hit {u : Fin (n+1)} {e : Pair (Fin (n+1))} (he : e ∉ Set.range (embedAway u)) :
    incident u e = true := by
  rw [incident_iff]
  by_contra! hh
  obtain ⟨a,ha⟩ := Fin.exists_succAbove_eq hh.1.symm
  obtain ⟨b,hb⟩ := Fin.exists_succAbove_eq hh.2.symm
  have hn : a ≠ b := by rintro rfl; exact ends e (ha.symm.trans hb)
  exact he ⟨⟨(a,b),mem_offDiag.mpr ⟨mem_univ _,mem_univ _,hn⟩⟩,Subtype.ext (Prod.ext ha hb)⟩

def forbid (u : Fin (n+1)) (S : Finset (Fin (n+1))) (x : Edges (n+1)) : Finset (Fin n) :=
  univ.filter fun a => u.succAbove a ∈ S ∪ (x.map (other u)).toFinset

lemma forbid_size (u : Fin (n+1)) (S : Finset (Fin (n+1))) (x : Edges (n+1)) :
    #(forbid u S x) ≤ #S + x.card := by
  have h : #(forbid u S x) ≤ #(S ∪ (x.map (other u)).toFinset) :=
    card_le_card_of_injOn u.succAbove (fun _ hi => (mem_filter.mp hi).2)
      Fin.succAbove_right_injective.injOn
  exact h.trans ((card_union_le _ _).trans (Nat.add_le_add_left
    ((Multiset.toFinset_card_le _).trans_eq (Multiset.card_map _ _)) _))


lemma restore_root (q : ℕ) {u : Fin (n+1)} {S : Finset (Fin (n+1))} (hu : u ∉ S)
    {x : Edges (n+1)} (hx : ∀ e ∈ x, e ∉ Set.range (embedAway u)) (y : Edges n) :
    allowedWith q (forbid u S x) y ≤ allowedWith q S (y.map (embedAway u) + x) := by
  unfold allowedWith
  split
  · rename_i hh
    obtain ⟨c,hc,hs⟩ := hh
    let d := Fin.insertNth (α:=fun _ => Fin (q+1)) u (Fin.last q) c
    have h₀ : d u = Fin.last q := Fin.insertNth_apply_same _ _ _
    have h₁ (a : Fin n) : d (u.succAbove a) = c a := Fin.insertNth_apply_succAbove _ _ _ _
    have h₂ (v : Fin (n+1)) (hv : v ≠ u) (he : v ∈ S ∪ (x.map (other u)).toFinset) :
        d v ≠ Fin.last q := by
      obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq hv
      rw [h₁]
      exact hs _ (mem_filter.mpr ⟨mem_univ _,he⟩)
    have h₃ : proper (y.map (embedAway u) + x) d := by
      intro e he
      rcases Multiset.mem_add.mp he with he|he
      · obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp he
        change d (u.succAbove a.val.1) ≠ d (u.succAbove a.val.2)
        rw [h₁,h₁]
        exact hc _ ha
      have ho : other u e ∈ S ∪ (x.map (other u)).toFinset :=
        mem_union_right _ (Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ he))
      rcases (incident_iff _ _).mp (outside_hit (hx e he)) with hi|hi
      · have hne := (hi.trans_ne (ends e)).symm
        rw [other,ite_eq_left hi] at ho
        rw [← hi,h₀]
        exact (h₂ _ hne ho).symm
      · have hne := (hi.trans_ne (ends e).symm).symm
        rw [other,ite_eq_right hne.symm] at ho
        rw [← hi,h₀]
        exact h₂ _ hne ho
    have h₄ (v : Fin (n+1)) (hv : v ∈ S) : d v ≠ Fin.last q :=
      h₂ v (by rintro rfl; contradiction) (mem_union_left _ hv)
    rw [ite_eq_left ⟨d,h₃,h₄⟩]
  split <;> norm_num

end SparseColours.Occ
