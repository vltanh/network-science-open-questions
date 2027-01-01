module

public import CliqueSubdivisions.ArmsSuppress
public import CliqueSubdivisions.ArmsRoutes
public import CliqueSubdivisions.SimplicityCore

@[expose] public section

namespace CliqueSubdivisions.Arms

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Simplicity

variable {D k m n s u : ℕ}

def Fit (D : ℕ) (v : Word s m) :=
  (∀ j, 2 ≤ freq v j ∧ freq v j ≤ D) ∧
    D+1 ≤ (univ.filter fun j => freq v j = D).card

lemma branches_count (v : Word s m) (hv : Fit D v) (hm : 2*m = 2*s+u) :
    u ≤ (branches v).card := by
  have he : u = ∑ j, (freq v j - 2) :=
    Nat.add_left_cancel (hm.symm.trans (sum_extra v fun j => (hv.1 j).1))
  rw [he, card_eq_sum_card_fiberwise (f := v) (t := univ) (fun i _ => mem_univ _)]
  apply sum_le_sum
  intro j _
  by_cases hj : freq v j = 2
  · simp [hj]
  refine (Nat.sub_le _ 2).trans (card_le_card ?_)
  intro i hi
  have he' := (mem_filter.mp hi).2
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,he'⟩
  rw [he']
  exact hj

lemma roots (hD : 4 ≤ D) {v : Word s m} (hv : Fit D v) :
    ∃ (ρ : Fin (D+1) ↪ Fin s) (r : Arm D → Slot m),
      (∀ a, v (r a) = ρ a.1) ∧ Branches D v r (branches v) := by
  let U := univ.filter fun j => freq v j = D
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (D+1)) (β := U)
    (by rw [Fintype.card_fin, Fintype.card_coe]; exact hv.2)
  let ρ : Fin (D+1) ↪ Fin s := ⟨fun i => g i,fun _ _ h => g.injective (Subtype.ext h)⟩
  have hd (i : Fin (D+1)) : (fibre v (ρ i)).card = D :=
    (mem_filter.mp (g i).property).2
  let e (i : Fin (D+1)) := (equivFinOfCardEq (hd i)).symm
  let r (a : Arm D) := (e a.1 a.2).val
  have he (a : Arm D) : v (r a) = ρ a.1 := mem_fibre.mp (e a.1 a.2).property
  refine ⟨ρ,r,he,?_,?_,fun i _ => (hv.1 (v i)).2,?_,?_⟩
  · intro i hi j hj
    exact mem_filter.mpr ⟨mem_univ _,by rw [mem_fibre.mp hj]; exact (mem_filter.mp hi).2⟩
  · intro i hi
    have hl : 2 ≤ (fibre v (v i)).card := (hv.1 _).1
    have hn := (mem_filter.mp hi).2
    omega
  · intro a
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [he,hd]
    omega
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have hij : i = j := ρ.injective ((he (i,a)).symm.trans ((congrArg v h).trans (he (j,b))))
  subst j
  exact Prod.ext rfl ((e i).injective (Subtype.ext h))

/-- A core edge set with the specified degree constraints which admits an extension
to a graph without an arm router. -/
def Bad (D : ℕ) (A : Finset (Fin n)) (T : EdgeSet n) :=
  ∃ S : EdgeSet n, verts S = A ∧ within A S = T ∧ hubs D (D+1) S ∧ ¬ hubs (D+1) 1 S ∧
    ¬ ∃ L, Nonempty (Router (host S) (D+1) L)

def BadWord (D : ℕ) (A : Finset (Fin n)) (w : Word A.card m) :=
  Simple w ∧ Bad D A (readEdges A w)

lemma max_supply {S : EdgeSet n} (h : ¬ hubs (D+1) 1 S) (d : ℕ) (hd : D < d) :
    supply (host S) d = 0 := by
  have hm := supply_antitone (host S) (show D+1 ≤ d from hd)
  unfold hubs at h
  omega

lemma fit_bad {A : Finset (Fin n)} {w : Word A.card m} (h : BadWord D A w) : Fit D w := by
  obtain ⟨hs,S,hA,hT,hb,hb',_⟩ := h
  have hA' : A = core (host S) := hA.symm
  have hr : Realizes A (within A S) w := hT.symm ▸ read_realizes hs
  have he (j : Fin A.card) :
      freq w j = (nbr (host S) (core (host S)) (name A j)).card := by
    rw [realized_degree hr,internal_neighbors _ _ (name_mem A j)]
    exact congrArg card (congrArg (fun B => nbr (host S) B (name A j)) hA')
  have hm (j : Fin A.card) : name A j ∈ core (host S) := hA' ▸ name_mem A j
  have hl (j : Fin A.card) : freq w j ≤ D := by
    by_contra! h'
    have hp : 0 < supply (host S) (freq w j) :=
      card_pos.mpr ⟨name A j, mem_filter.mpr ⟨hm j,(he j).le⟩⟩
    exact (max_supply hb' _ h').not_gt hp
  refine ⟨fun j => ⟨by rw [he]; exact core_thick _ _ (hm j),hl j⟩,le_trans hb ?_⟩
  apply le_of_eq
  symm
  apply card_bij (fun j _ => name A j)
  · intro j hj
    exact mem_filter.mpr ⟨hm j, by rw [← he,(mem_filter.mp hj).2]⟩
  · intro _ _ _ _ he'; exact name_inj A he'
  intro i hi
  have hi' : i ∈ A := by rw [hA']; exact (mem_filter.mp hi).1
  obtain ⟨j,rfl⟩ := name_surj hi'
  exact ⟨j,mem_filter.mpr ⟨mem_univ _,le_antisymm (hl j)
    (by rw [he]; exact (mem_filter.mp hi).2)⟩,rfl⟩

lemma mass_badword (hD : 4 ≤ D) (hk : 65536*(D+1)^4 ≤ k) (hu : k^7 ≤ u)
    (A : Finset (Fin n)) (v : Word A.card m) (hv : Fit D v) (hm : 2*m = 2*A.card+u) :
    mass univ (fun π : Shuffle m => BadWord D A (v ∘ π.symm)) ≤
      (Fintype.card (Shuffle m) : ℝ) * risk D k := by
  obtain ⟨ρ,r,he,hf⟩ := roots hD hv
  have ha : Fintype.card (Arm D) ≤ (D+1)^2 := by
    simp only [Arm,Fintype.card_prod,Fintype.card_fin,sq]
    exact Nat.mul_le_mul_left _ (Nat.le_succ D)
  rw [← card_univ]
  refine le_trans (mass_mono ?_)
    (search hk (hu.trans (branches_count v hv hm)) ha (law_branches v) hf)
  rintro π _ ⟨hs,S,_,hT,_,hb',hno⟩ hr
  have hreal : Realizes A (within A S) (v ∘ π.symm) := hT.symm ▸ read_realizes hs
  have hedge (i : Slot m) :
      (host S).Adj (name A (v i)) (name A (v (mate π i))) := by
    obtain ⟨hne,e,hmem,heq⟩ := (realized_adj hreal _ _).mpr
      ⟨π i,show name A ((v ∘ π.symm) (π i)) = name A (v i) by simp,
        show name A ((v ∘ π.symm) (turn (π i))) = name A (v (mate π i)) from rfl⟩
    exact ⟨hne,e,(mem_filter.mp hmem).1,heq⟩
  have hl := routed_labels (G := fun x y => (host S).Adj (name A x) (name A y))
    (through_seam v) (mate_mate π) hedge hf.separate
    (fun a => (branch_iff v _).mp (hf.here a)) hr
  rw [show v ∘ r = fun a : Arm D => ρ a.1 from funext he] at hl
  exact hno ⟨n,labels_router (name_inj A) ρ hl (max_supply hb')⟩

end

end CliqueSubdivisions.Arms
