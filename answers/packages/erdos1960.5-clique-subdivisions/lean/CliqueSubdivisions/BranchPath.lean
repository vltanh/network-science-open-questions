module

public import CliqueSubdivisions.BranchRank

@[expose] public section

namespace CliqueSubdivisions.Bare.Branch

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Arms Simplicity Pivot

variable {m n s B k : ℕ} {v : Word s m} {A : Finset (Fin n)} {S : EdgeSet n}

variable {G : SimpleGraph (Fin n)}

/-- A crossing that visits only the prescribed labels between endpoints
has a simple path with the same restriction. -/
private lemma path_of_cross {x y : Fin n} {A : Fin n → Prop} (hne : x ≠ y)
    (hc : Cross G.Adj (fun v => v = x ∨ v = y ∨ A v) x y) :
    ∃ p : Route G x y n, ∀ v, Interior p v → A v := by
  let ok (v : Fin n) := v = x ∨ v = y ∨ A v
  let H : SimpleGraph (Fin n) := {
    Adj := fun u v => G.Adj u v ∧ ok u ∧ ok v
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hr : H.Reachable x y ∧ ok y :=
    hc (fun v => H.Reachable x v ∧ ok v) ⟨.rfl,Or.inl rfl⟩
      fun _ _ hu he hv => ⟨hu.1.trans (SimpleGraph.Adj.reachable (G := H) ⟨he,hu.2,hv⟩),hv⟩
  obtain ⟨p,hp⟩ := hr.1.exists_isPath
  have ht : 0 < p.length := Nat.pos_of_ne_zero fun hz =>
    hne (p.getVert_zero.symm.trans (hz ▸ p.getVert_length))
  have hb : p.length ≤ n := hp.length_lt.le.trans_eq (Fintype.card_fin _)
  have hinj (i j : ℕ) (hi : i ≤ p.length) (hj : j ≤ p.length) :
      p.getVert i = p.getVert j → i = j := hp.getVert_injOn hi hj
  refine ⟨⟨p.length,ht,hb,p.getVert,p.getVert_zero,p.getVert_length,
    fun _ h => (p.adj_getVert_succ h).1,hinj⟩,?_⟩
  rintro _ ⟨t,h₀,h₁,rfl⟩
  change t < p.length at h₁
  have hx : p.getVert t ≠ x := fun h =>
    h₀.ne (hinj 0 t (Nat.zero_le _) h₁.le (p.getVert_zero.trans h.symm))
  have hy : p.getVert t ≠ y := fun h =>
    h₁.ne (hinj t _ h₁.le le_rfl (h.trans p.getVert_length.symm))
  exact (((p.adj_getVert_succ h₁).2.1).resolve_left hx).resolve_left hy

lemma ports_router {ι : Fin s → Fin n} {d : Fin B → ℕ} (hi : Function.Injective ι)
    (ρ : Fin B ↪ Fin s) (hd : ∀ i, 3 ≤ d i)
    (hr : ∀ i t, i.val < supply G t → t ≤ d i)
    (hl : Labels (fun x y => G.Adj (ι x) (ι y)) (fun a : Port d => ρ a.1)) :
    Nonempty (Router G B n) := by
  obtain ⟨L,hL,hc⟩ := hl
  let index (a : Port d) := (a.1,a.2.val)
  let label := Function.extend ι (fun x => (L x).map index) (fun _ => none)
  have he (x) : label (ι x) = (L x).map index := hi.extend_apply _ _ _
  refine ⟨⟨⟨ι ∘ ρ,hi.comp ρ.injective⟩,d,hr,label,?_,?_⟩⟩
  · intro i
    have h₀ : 0 < d i := lt_of_lt_of_le (by decide) (hd i)
    change label (ι (ρ i)) = none
    rw [he,hL ⟨i,⟨0,h₀⟩⟩]
    rfl
  intro i j hij a b ha hb
  let p : Port d := ⟨i,⟨a,ha⟩⟩
  let q : Port d := ⟨j,⟨b,hb⟩⟩
  apply path_of_cross (hi.ne (ρ.injective.ne hij))
  intro T hx step
  refine hc p q (fun h => hij (congrArg Sigma.fst h)) (fun x => T (ι x)) hx ?_
  intro u v hu huv hv
  apply step _ _ hu huv
  rcases hv with h|h|h|h
  · exact Or.inl (congrArg ι h)
  · exact Or.inr (Or.inl (congrArg ι h))
  · exact Or.inr (Or.inr (Or.inl (by rw [he,h];rfl)))
  exact Or.inr (Or.inr (Or.inr (by rw [he,h];rfl)))

end

end CliqueSubdivisions.Bare.Branch
