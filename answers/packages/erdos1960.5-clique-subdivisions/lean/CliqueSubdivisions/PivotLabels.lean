module

public import CliqueSubdivisions.PivotRoots
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! Simple paths inside the permitted colour classes give a subdivision.
Every target edge uses its own ports at both ends. -/

@[expose] public section

namespace CliqueSubdivisions.Pivot

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Arms Simplicity

variable {n s R m D : ℕ} {H : SimpleGraph (Fin R)} {G : SimpleGraph (Fin n)}
    {ι : Fin s → Fin n} {ρ : Fin R ↪ Fin s}

private lemma cross_path (hi : Function.Injective ι) {A : Fin s → Prop}
    {x y : Fin s} (hne : x ≠ y) (hx : A x)
    (hc : Cross (fun u v => G.Adj (ι u) (ι v)) A x y) :
    ∃ p : Route G (ι x) (ι y) n, ∀ w, Interior p w →
      ∃ v, ι v = w ∧ v ≠ x ∧ v ≠ y ∧ A v := by
  let F : SimpleGraph (Fin s) := {
    Adj := fun u v => G.Adj (ι u) (ι v) ∧ A u ∧ A v
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hr : F.Reachable x y ∧ A y := by
    refine hc (fun z => F.Reachable x z ∧ A z) ⟨.rfl,hx⟩ ?_
    intro u v hu he hv
    exact ⟨hu.1.trans (SimpleGraph.Adj.reachable (G := F) ⟨he,hu.2,hv⟩),hv⟩
  obtain ⟨p,hp⟩ := hr.1.exists_isPath
  have ht : 0 < p.length := by
    by_contra! h
    apply hne
    exact p.getVert_zero.symm.trans (by rw [show 0 = p.length by omega,p.getVert_length])
  have hb : p.length ≤ n :=
    hp.length_lt.le.trans ((Fintype.card_le_of_injective _ hi).trans_eq (Fintype.card_fin _))
  have hinj (i j : ℕ) (hi : i ≤ p.length) (hj : j ≤ p.length) :
      p.getVert i = p.getVert j → i = j := hp.getVert_injOn hi hj
  refine ⟨⟨p.length,ht,hb,ι ∘ p.getVert,congrArg ι p.getVert_zero,
    congrArg ι p.getVert_length, fun _ h => (p.adj_getVert_succ h).1,
    fun i j hi' hj he => hinj i j hi' hj (hi he)⟩,?_⟩
  rintro w ⟨t,ht,hb,rfl⟩
  change t < p.length at hb
  refine ⟨p.getVert t,rfl,?_,?_,(p.adj_getVert_succ hb).2.1⟩
  · intro he
    exact ht.ne (hinj 0 t (Nat.zero_le _) hb.le (p.getVert_zero.trans he.symm))
  intro he
  exact hb.ne (hinj t p.length hb.le le_rfl (he.trans p.getVert_length.symm))

lemma labels_model (hi : Function.Injective ι) (hH : ∀ i, 2 ≤ deg H i)
    (hl : Labels (fun x y => G.Adj (ι x) (ι y)) (fun a : Arc H => ρ a.val.1)) :
    Contains H G n := by
  obtain ⟨L,hL,hc⟩ := hl
  have hf (i : Fin R) : L (ρ i) = none := by
    have ht : 0 < (nbr H univ i).card := lt_of_lt_of_le (show 0 < 2 by decide) (hH i)
    obtain ⟨j,hj⟩ := card_pos.mp ht
    exact hL (arc (mem_filter.mp hj).2)
  have paths (i j : Fin R) (h : H.Adj i j) :
      ∃ p : Route G (ι (ρ i)) (ι (ρ j)) n, ∀ w, Interior p w →
        ∃ v, ι v = w ∧ (L v = some (arc h) ∨ L v = some (arc h.symm)) := by
    have hn : arc h ≠ arc h.symm := fun he => h.ne (congrArg (fun a => a.val.1) he)
    obtain ⟨p,hp⟩ := cross_path hi (ρ.injective.ne h.ne) (Or.inl rfl) (hc _ _ hn)
    refine ⟨p,fun w hw => ?_⟩
    obtain ⟨v,hv,hx,hy,hA⟩ := hp w hw
    exact ⟨v,hv,(hA.resolve_left hx).resolve_left hy⟩
  choose p hp using paths
  refine ⟨⟨⟨ι ∘ ρ,hi.comp ρ.injective⟩,p,?_,?_⟩⟩
  · intro i j h w hw k he
    obtain ⟨v,hv,hv'⟩ := hp i j h w hw
    rw [hi (hv.trans he),hf] at hv'
    simp at hv'
  intro i j k l h h' w hw hw'
  obtain ⟨v,hv,hv'⟩ := hp i j h w hw
  obtain ⟨u,hu,hu'⟩ := hp k l h' w hw'
  rw [hi (hu.trans hv.symm)] at hu'
  rcases hv' with he|he <;> rcases hu' with he'|he'
  · exact Or.inl (Prod.mk.inj (congrArg Subtype.val (Option.some.inj (he.symm.trans he'))))
  · exact Or.inr (Prod.mk.inj (congrArg Subtype.val (Option.some.inj (he.symm.trans he'))))
  · exact Or.inr (Prod.mk.inj (congrArg Subtype.val (Option.some.inj (he.symm.trans he')))).symm
  exact Or.inl (Prod.mk.inj (congrArg Subtype.val (Option.some.inj (he.symm.trans he')))).symm

lemma routed_occurs {A : Finset (Fin n)} {T : EdgeSet n} {π : Shuffle m}
    {v : Word A.card m} {r : Arc H → Slot m} {ρ : Fin R ↪ Fin A.card}
    (hH : ∀ i, 2 ≤ deg H i) (hr : ∀ a, v (r a) = ρ a.val.1)
    (hf : Branches (max D R) v r (branches v)) (h : Realizes A T (v ∘ π.symm))
    (hroute : Routed v r (compressed v π)) : occurs H T := by
  have he (i : Slot m) :
      (host T).Adj (name A (v i)) (name A (v (mate π i))) := by
    exact (realized_adj h _ _).mpr ⟨π i,by simp,rfl⟩
  have hl := routed_labels (G := fun x y => (host T).Adj (name A x) (name A y))
    (through_seam v) (mate_mate π) he hf.separate
    (fun a => (branch_iff v _).mp (hf.here a)) hroute
  rw [show v ∘ r = fun a : Arc H => ρ a.val.1 from funext hr] at hl
  exact ⟨n,labels_model (name_inj A) hH hl⟩

end

end CliqueSubdivisions.Pivot
