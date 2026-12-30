module

public import SparseColours.SurplusDefs
public import SparseColours.StagePair

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Surplus

open Occ

variable {V : Type} [Fintype V] {x : Graph V} {S A B : Finset V} {u v w : V}

def key (e : Pair V) : Finset V := {e.val.1,e.val.2}

def Simple (x : Graph V) : Prop := (x.map key).Nodup

def Adj (x : Graph V) (u v : V) : Prop :=
  ∃ e ∈ x, (u = e.val.1 ∧ v = e.val.2) ∨ (u = e.val.2 ∧ v = e.val.1)

lemma Adj.symm (h : Adj x u v) : Adj x v u := by
  obtain ⟨e,he,h⟩ := h
  exact ⟨e,he,by tauto⟩

lemma Adj.ne (h : Adj x u v) : u ≠ v := by
  obtain ⟨e,_,h⟩ := h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ends e
  · exact (ends e).symm

lemma adj_of_mem {e : Pair V} (he : e ∈ x) : Adj x e.val.1 e.val.2 :=
  ⟨e,he,Or.inl ⟨rfl,rfl⟩⟩

def deg (x : Graph V) (S : Finset V) (v : V) := (S.filter (Adj x v)).card

lemma deg_lt (hv : v ∈ S) : deg x S v < S.card := by
  refine card_lt_card ⟨filter_subset _ _,fun h => ?_⟩
  exact (mem_filter.mp (h hv)).2.ne rfl

lemma deg_erase (hv : v ∈ S) (he : Adj x u v) :
    deg x (S.erase v) u + 1 = deg x S u := by
  unfold deg
  rw [filter_erase]
  exact card_erase_add_one (mem_filter.mpr ⟨hv,he⟩)

lemma deg_loss : deg x S u ≤ deg x (S.erase v) u + 1 := by
  by_cases hv : v ∈ S.filter (Adj x u)
  · exact (deg_erase (mem_filter.mp hv).1 (mem_filter.mp hv).2).symm.le
  unfold deg
  rw [filter_erase,erase_eq_of_notMem hv]
  omega

lemma neighbors (hv : v ∈ S) :
    ((star (insideSet S x) v).map (other v)).toFinset = S.filter (Adj x v) := by
  ext u
  simp only [Multiset.mem_toFinset,Multiset.mem_map,star,insideSet,Multiset.mem_filter,
    incident_iff,mem_filter]
  constructor
  · rintro ⟨e,⟨⟨he,h₁,h₂⟩,hi⟩,rfl⟩
    rcases hi with rfl|rfl
    · simpa [other] using And.intro h₂ (adj_of_mem he)
    · simpa [other,(ends e).symm] using And.intro h₁ (adj_of_mem he).symm
  · rintro ⟨hu,e,he,h⟩
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨e,⟨⟨he,hv,hu⟩,Or.inl rfl⟩,by simp [other]⟩
    · exact ⟨e,⟨⟨he,hu,hv⟩,Or.inr rfl⟩,by simp [other,(ends e).symm]⟩

lemma star_nodup (hs : Simple x) (S : Finset V) (v : V) :
    ((star (insideSet S x) v).map (other v)).Nodup := by
  let y := star (insideSet S x) v
  have hy : y ≤ x := (Multiset.filter_le _ _).trans (Multiset.filter_le _ _)
  have hk : (y.map key).Nodup := Multiset.nodup_of_le (Multiset.map_le_map hy) hs
  apply Multiset.Nodup.of_map (fun u => ({v,u} : Finset V))
  rw [Multiset.map_map]
  have he : y.map ((fun u => ({v,u} : Finset V)) ∘ other v) = y.map key := by
    refine Multiset.map_congr rfl ?_
    intro e he
    have hi : incident v e = true := (Multiset.mem_filter.mp he).2
    rcases (incident_iff _ _).mp hi with rfl|rfl
    · simp [key,other]
    · simp [key,other,(ends e).symm,pair_comm]
  exact he.symm ▸ hk

lemma deg_star (hs : Simple x) (hv : v ∈ S) :
    deg x S v = (star (insideSet S x) v).card := by
  rw [deg,← neighbors hv,Multiset.toFinset_card_of_nodup (star_nodup hs _ _),Multiset.card_map]

lemma inside_erase (x : Graph V) (S : Finset V) (v : V) :
    insideSet (S.erase v) x = dropAt (insideSet S x) v := by
  unfold insideSet dropAt
  rw [Multiset.filter_filter]
  refine Multiset.filter_congr fun e _ => ?_
  simp only [mem_erase,ne_eq,incident_iff]
  grind

lemma erase_edges (hs : Simple x) (hv : v ∈ S) :
    (insideSet (S.erase v) x).card + deg x S v = (insideSet S x).card := by
  rw [inside_erase,deg_star hs hv,add_comm,← Multiset.card_add]
  exact congrArg Multiset.card (Multiset.filter_add_not _ _)

lemma inside_small (x : Graph V) (hS : S.card ≤ 1) : insideSet S x = 0 := by
  refine Multiset.filter_eq_nil.mpr fun e _ h => ?_
  exact ends e (card_le_one.mp hS _ h.1 _ h.2)

lemma inside_all (x : Graph V) : insideSet univ x = x := by
  exact Multiset.filter_eq_self.mpr fun e _ => ⟨mem_univ _,mem_univ _⟩

lemma stars_total {g : Graph V} (h : ∀ e ∈ g, e.val.1 ∈ S ∧ e.val.2 ∈ S) :
    (∑ v ∈ S, (star g v).card) = 2*g.card := by
  induction g using Multiset.induction_on with
  | empty => simp [star]
  | cons e g ih =>
    have he := h e (Multiset.mem_cons_self _ _)
    have hg := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    have hstep (v : V) : (star (e ::ₘ g) v).card =
        (if e.val.1 = v then 1 else 0) + (if e.val.2 = v then 1 else 0) +
          (star g v).card := by
      by_cases h₁ : v = e.val.1
      · subst v
        simp [star,incident,(ends e).symm,add_comm]
      by_cases h₂ : v = e.val.2
      · subst v
        simp [star,incident,ends e,add_comm]
      simp [star,incident,h₁,h₂,Ne.symm h₁,Ne.symm h₂]
    simp only [hstep,sum_add_distrib,hg,Multiset.card_cons]
    simp [he.1,he.2]
    omega

lemma degree_sum (hs : Simple x) (S : Finset V) :
    (∑ v ∈ S, deg x S v) = 2*(insideSet S x).card := by
  refine (sum_congr rfl (fun _ hv => deg_star hs hv)).trans ?_
  exact stars_total (fun _ he => (Multiset.mem_filter.mp he).2)

lemma dense_of_deg (hs : Simple x) (hd : ∀ v ∈ S, 2 ≤ deg x S v) :
    S.card ≤ (insideSet S x).card := by
  have h := sum_le_sum hd
  rw [sum_const,smul_eq_mul,degree_sum hs] at h
  omega

end SparseColours.Surplus
