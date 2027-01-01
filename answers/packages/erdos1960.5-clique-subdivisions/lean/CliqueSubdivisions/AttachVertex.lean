module

public import CliqueSubdivisions.AttachDefs

@[expose] public section

namespace CliqueSubdivisions

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

variable {n : ℕ}

@[simp] theorem oldLabel_spec (e : Fin (n.choose 2)) :
    (edgeLabels (n+1) (oldLabel e)).val = (edgeLabels n e).val.image Fin.castSucc :=
  congrArg Subtype.val ((edgeLabels (n+1)).apply_symm_apply _)

@[simp] theorem starLabel_spec (i : Fin n) :
    (edgeLabels (n+1) (starLabel i)).val = {Fin.last n,i.castSucc} :=
  congrArg Subtype.val ((edgeLabels (n+1)).apply_symm_apply _)

theorem oldLabel_injective (n : ℕ) : Function.Injective (oldLabel (n := n)) := by
  intro e f h
  apply (edgeLabels n).injective
  apply Subtype.ext
  apply image_injective (Fin.castSucc_injective n)
  rw [← oldLabel_spec, ← oldLabel_spec,h]

theorem starLabel_injective (n : ℕ) : Function.Injective (starLabel (n := n)) := by
  intro i j h
  have ht : i.castSucc ∈ (edgeLabels (n+1) (starLabel j)).val := by
    rw [← h,starLabel_spec]
    simp
  simpa [Fin.castSucc_ne_last] using ht

private lemma omit_last (S : Finset (Fin n)) : Fin.last n ∉ S.image Fin.castSucc := by
  intro he
  obtain ⟨i,_,hi⟩ := mem_image.mp he
  exact Fin.castSucc_ne_last i hi

theorem labels_ne (e : Fin (n.choose 2)) (i : Fin n) : oldLabel e ≠ starLabel i := by
  intro he
  apply omit_last (edgeLabels n e).val
  rw [← oldLabel_spec,he,starLabel_spec]
  exact mem_insert_self _ _

@[simp] theorem attach_old (S : EdgeSet n) (A : Finset (Fin n)) (i j : Fin n) :
    (host (attachVertex S A)).Adj i.castSucc j.castSucc ↔ (host S).Adj i j := by
  constructor
  · rintro ⟨h,e,he,he'⟩
    rcases mem_union.mp he with h₁|h₂
    · obtain ⟨f,hf,rfl⟩ := mem_image.mp h₁
      refine ⟨fun he => h (congrArg _ he),f,hf,?_⟩
      apply image_injective (Fin.castSucc_injective n)
      rw [← oldLabel_spec,he',image_insert,image_singleton]
    obtain ⟨x,_,rfl⟩ := mem_image.mp h₂
    have hm : Fin.last n ∈ ({i.castSucc,j.castSucc} : Finset (Fin (n+1))) := by
      rw [← he',starLabel_spec]
      exact mem_insert_self _ _
    exact False.elim ((omit_last {i,j}) (by simpa using hm))
  rintro ⟨h,e,he,he'⟩
  refine ⟨(Fin.castSucc_injective n).ne h,oldLabel e,
    mem_union_left _ (mem_image_of_mem _ he),?_⟩
  rw [oldLabel_spec,he',image_insert,image_singleton]

@[simp] theorem attach_last (S : EdgeSet n) (A : Finset (Fin n)) (i : Fin n) :
    (host (attachVertex S A)).Adj (Fin.last n) i.castSucc ↔ i ∈ A := by
  constructor
  · rintro ⟨_,e,he,he'⟩
    have heq : e = starLabel i := by
      apply (edgeLabels (n+1)).injective
      exact Subtype.ext (he'.trans (starLabel_spec i).symm)
    rcases mem_union.mp he with h₁|h₂
    · obtain ⟨f,_,rfl⟩ := mem_image.mp h₁
      exact (labels_ne _ _ heq).elim
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h₂
    exact starLabel_injective _ heq ▸ hj
  intro hi
  exact ⟨(Fin.castSucc_ne_last i).symm,starLabel i,
    mem_union_right _ (mem_image_of_mem _ hi),starLabel_spec i⟩

theorem attach_card (S : EdgeSet n) (A : Finset (Fin n)) :
    (attachVertex S A).card = S.card + A.card := by
  unfold attachVertex
  rw [card_union_of_disjoint,card_image_of_injective _ (oldLabel_injective n),
    card_image_of_injective _ (starLabel_injective n)]
  apply disjoint_left.mpr
  intro e he hf
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  obtain ⟨j,_,h⟩ := mem_image.mp hf
  exact labels_ne i j h.symm

theorem attach_bijective (n : ℕ) :
    Function.Bijective (fun p : EdgeSet n × Finset (Fin n) => attachVertex p.1 p.2) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
  · rintro ⟨S,A⟩ ⟨T,B⟩ h
    change attachVertex S A = attachVertex T B at h
    apply Prod.ext
    · apply (host_bijective n).injective
      change host S = host T
      ext i j
      rw [← attach_old S A,← attach_old T B,h]
    change A = B
    ext i
    rw [← attach_last S A,← attach_last T B,h]
  simp only [EdgeSet,Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,Nat.choose_succ_succ,
    Nat.choose_one_right,pow_add,mul_comm]

section Map
variable {m : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
  {f : Fin n → Fin m}

lemma nbr_map (hf : Function.Injective f) (ha : ∀ i j, G.Adj i j → H.Adj (f i) (f j))
    {U : Finset (Fin n)} {V : Finset (Fin m)} (h : ∀ i ∈ U, f i ∈ V) (v : Fin n) :
    (nbr G U v).card ≤ (nbr H V (f v)).card := by
  rw [← card_image_of_injective _ hf]
  apply card_le_card
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨hx',ha'⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h x hx',ha v x ha'⟩

theorem core_map (hf : Function.Injective f)
    (ha : ∀ i j, G.Adj i j → H.Adj (f i) (f j)) (v : Fin n) (hv : v ∈ core G) :
    f v ∈ core H := by
  refine subset_core (G := H) (S := (core G).image f) ?_ (mem_image_of_mem _ hv)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact (core_thick G _ hx).trans (nbr_map hf ha (fun _ he => mem_image_of_mem _ he) _)

theorem qualified_map (hf : Function.Injective f)
    (ha : ∀ i j, G.Adj i j → H.Adj (f i) (f j)) (D : ℕ)
    (v : Fin n) (hv : v ∈ qualified G D) : f v ∈ qualified H D := by
  obtain ⟨hx,hx'⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨core_map hf ha v hx,hx'.trans (nbr_map hf ha (core_map hf ha) _)⟩

end Map

lemma attach_core (S : EdgeSet n) (A : Finset (Fin n)) (v : Fin n)
    (hv : v ∈ core (host S)) : v.castSucc ∈ core (host (attachVertex S A)) :=
  core_map (Fin.castSucc_injective n) (fun _ _ => (attach_old S A _ _).mpr) v hv

lemma attach_qualified (S : EdgeSet n) (A : Finset (Fin n)) (D : ℕ) (v : Fin n)
    (hv : v ∈ qualified (host S) D) : v.castSucc ∈ qualified (host (attachVertex S A)) D :=
  qualified_map (Fin.castSucc_injective n) (fun _ _ => (attach_old S A _ _).mpr) D v hv

theorem attach_supply_le (S : EdgeSet n) (A : Finset (Fin n)) (D : ℕ) :
    supply (host S) D ≤ supply (host (attachVertex S A)) D := by
  change (qualified (host S) D).card ≤ (qualified (host (attachVertex S A)) D).card
  rw [← card_image_of_injective _ (Fin.castSucc_injective n)]
  apply card_le_card
  rintro x hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  exact attach_qualified S A D _ hv

theorem qualified_perm {G H : SimpleGraph (Fin n)} (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i j, H.Adj (σ i) (σ j) ↔ G.Adj i j) (D : ℕ) :
    qualified H D = (qualified G D).image σ := by
  ext x
  constructor
  · intro hx
    refine mem_image.mpr ⟨σ.symm x,qualified_map σ.symm.injective ?_ D x hx,σ.apply_symm_apply x⟩
    intro i j
    rw [← hσ,σ.apply_symm_apply,σ.apply_symm_apply]
    exact id
  intro hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  exact qualified_map σ.injective (fun i j => (hσ i j).mpr) D v hv

theorem supply_perm {G H : SimpleGraph (Fin n)} (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i j, H.Adj (σ i) (σ j) ↔ G.Adj i j) (D : ℕ) :
    supply H D = supply G D := by
  exact (congrArg card (qualified_perm σ hσ D)).trans (card_image_of_injective _ σ.injective)

end

end CliqueSubdivisions
