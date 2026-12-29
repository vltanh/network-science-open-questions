module

public import LateClique.Tally

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {n L t b d i j W : ℕ} {ω : Drawing n L} {p : Slot L} {v : Fin n}

variable {χ ψ : Pattern L}
variable {r J : ℕ} {z ρ α : ℝ} {x : Fin n} {c : Bool}

def touched (ω : Drawing n L) (t : ℕ) := (earlier L t).image ω

lemma touched_bound (ω : Drawing n L) (h : t ≤ 2*L) : #(touched ω t) ≤ t :=
  card_image_le.trans (earlier_card h).le

def witnesses (χ : Pattern L) (ω : Drawing n L) (r t : ℕ) : Finset (Fin n) :=
  univ.filter fun v => countAt ω t v = 1 ∧
    ∃ q, position q < r ∧ position q < t ∧ χ q = true ∧ ω q = v

lemma witness_active (hd : 2 ≤ d) (χ : Pattern L) (ω : Drawing n L) (r t : ℕ) :
    witnesses χ ω r t ⊆ available d ω t :=
  fun _ hv => in_available.mpr (by rw [(mem_filter.mp hv).2.1]; exact hd)

lemma witness_touched (χ : Pattern L) (ω : Drawing n L) (r t : ℕ) :
    witnesses χ ω r t ⊆ touched ω t := by
  intro v hv
  obtain ⟨q,_,hq,_,he⟩ := (mem_filter.mp hv).2.2
  exact mem_image.mpr ⟨q,mem_earlier.mpr hq,he⟩

lemma witness_hit (hp : position p = t) (hx : x ∈ witnesses χ ω r t)
    (hc : consistent χ (Function.update ω p x) (t+1)) : χ p = true := by
  obtain ⟨q,_,hq,hχ,he⟩ := (mem_filter.mp hx).2.2
  have hh := update_agree ω p x
  rw [hp] at hh
  exact (hc p q (by omega) (by omega) (by rw [Function.update_self,hh _ hq,he])).trans hχ

lemma update_count (hp : position p = t) (ω : Drawing n L) (x v : Fin n) :
    countAt (Function.update ω p x) (t+1) v =
      countAt ω t v + if x = v then 1 else 0 := by
  have hh := update_agree ω p x
  rw [hp] at hh
  rw [count_succ _ hp,hh.count,Function.update_self]

lemma witness_keep (hp : position p = t) (hx : v ∈ witnesses χ ω r t)
    (he : x ≠ v) :
    v ∈ witnesses χ (Function.update ω p x) r (t+1) := by
  obtain ⟨_,h₁,q,hr,hq,hχ,hv⟩ := mem_filter.mp hx
  have hh := update_agree ω p x
  rw [hp] at hh
  refine mem_filter.mpr ⟨mem_univ _,?_,q,hr,by omega,hχ,(hh q hq).trans hv⟩
  rw [update_count hp,h₁,ite_eq_right he,add_zero]

lemma witnesses_mono (hp : position p = t) (hx : x ∉ witnesses χ ω r t) :
    witnesses χ ω r t ⊆ witnesses χ (Function.update ω p x) r (t+1) := by
  intro v hv
  exact witness_keep hp hv (by rintro rfl; contradiction)

lemma witness_drop (hp : position p = t) (ω : Drawing n L) (χ : Pattern L)
    (r : ℕ) (x : Fin n) :
    #(witnesses χ ω r t) ≤ #(witnesses χ (Function.update ω p x) r (t+1))+1 := by
  refine (card_le_card ?_).trans (card_insert_le x _)
  intro v hv
  by_cases he : x = v
  · exact mem_insert.mpr (Or.inl he.symm)
  exact mem_insert_of_mem (witness_keep hp hv he)

lemma witness_new (hp : position p = t) (hr : t < r) (hχ : χ p = true)
    (hx : x ∉ touched ω t) :
    #(witnesses χ ω r t)+1 ≤ #(witnesses χ (Function.update ω p x) r (t+1)) := by
  have hz : countAt ω t x = 0 := by
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr fun q hq => hx (mem_image.mpr ⟨q,mem_filter.mp hq⟩)
  have hx' : x ∉ witnesses χ ω r t := fun he => hx (witness_touched _ _ _ _ he)
  rw [← card_insert_of_notMem hx']
  refine card_le_card (insert_subset ?_ (witnesses_mono hp hx'))
  refine mem_filter.mpr ⟨mem_univ _,?_,p,by omega,by omega,hχ,Function.update_self _ _ _⟩
  rw [update_count hp,hz,ite_eq_left rfl,zero_add]

end LateClique
