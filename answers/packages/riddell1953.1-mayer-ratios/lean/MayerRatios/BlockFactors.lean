module

public import MayerRatios.BlockAssemble

@[expose] public section

namespace MayerRatios.Test.Block

open Finset SimpleGraph Graft
open scoped Classical
noncomputable section

variable {d : ℕ} {ι : Type} {f : Space d → ℝ}

private lemma out_orientation {V : Type} (u v : V) :
    s(u,v).out = (u,v) ∨ s(u,v).out = (v,u) := by
  rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(u,v)) with ⟨a,b⟩|⟨a,b⟩
  · exact .inl (Prod.ext a b)
  · exact .inr (Prod.ext a b)

lemma rootFactor_none_none (g : Space d → ℝ) (x : ι → Space d) :
    rootFactor g x s(none,none) = 1 := by
  unfold rootFactor
  rcases out_orientation (none : Option ι) none with h|h <;> rw [h]

lemma rootFactor_none_some (g : Space d → ℝ) (x : ι → Space d) (j : ι) :
    rootFactor g x s(none,some j) = g (x j) := by
  unfold rootFactor
  rcases out_orientation none (some j) with h|h <;> rw [h]

lemma rootFactor_some_none (g : Space d → ℝ) (x : ι → Space d) (j : ι) :
    rootFactor g x s(some j,none) = g (x j) := by
  rw [Sym2.eq_swap,rootFactor_none_some]

lemma rootFactor_some_some (g : Space d → ℝ) (x : ι → Space d) (i j : ι) :
    rootFactor g x s(some i,some j) = 1 := by
  unfold rootFactor
  rcases out_orientation (some i) (some j) with h|h <;> rw [h]

lemma edgeWeight_none_some (hf : Repulsive f) (g : Space d → ℝ) (x : ι → Space d) (j : ι) :
    edgeWeight f g x s(none,some j) = -(f (x j) * g (x j)) := by
  rw [edgeWeight,rootFactor_none_some,bondFactor_mk hf.even]
  simp [pinned,hf.even]

lemma edgeWeight_some_some (hf : Repulsive f) (g : Space d → ℝ) (x : ι → Space d) (i j : ι) :
    edgeWeight f g x s(some i,some j) = -f (x i - x j) := by
  rw [edgeWeight,rootFactor_some_some,bondFactor_mk hf.even,mul_one]
  rfl

variable (s : Finset ι) (x : Option ι → Space d)

lemma pinned_first (a : Inside s) :
    pinned (fun j => first s x (some j) - first s x none) a =
      first s x a - first s x none := by
  cases a with
  | none => rw [sub_self]; rfl
  | some j => rfl

lemma pinned_right (b : Outside s) :
    pinned x (right s b) = pinned (rest s x) b := by
  cases b <;> rfl

lemma edgeWeight_left (hf : Repulsive f) (g : Space d → ℝ) (e : Sym2 (Inside s)) :
    edgeWeight f g x ((left s).sym2Map e) =
      bondFactor f (fun j => first s x (some j) - first s x none) e := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [Function.Embedding.sym2Map_apply,Sym2.map_mk,bondFactor_mk hf.even,pinned_first,
      pinned_first,sub_sub_sub_cancel_right]
    exact edgeWeight_some_some hf g x (inner s a) (inner s b)

lemma edgeWeight_right (hf : Repulsive f) (g : Space d → ℝ) (e : Sym2 (Outside s)) :
    edgeWeight f g x ((right s).sym2Map e) = edgeWeight f g (rest s x) e := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [Function.Embedding.sym2Map_apply,Sym2.map_mk,edgeWeight,edgeWeight,bondFactor_mk hf.even,
      bondFactor_mk hf.even,pinned_right,pinned_right]
    congr 1
    cases a <;> cases b <;>
      simp only [right,Function.Embedding.coeFn_mk,Option.map_none,Option.map_some,
        rootFactor_none_none,rootFactor_none_some,rootFactor_some_none,rootFactor_some_some] <;> rfl

lemma edgeWeight_spoke (hf : Repulsive f) (g : Space d → ℝ) (a : Inside s) :
    edgeWeight f g x (spoke s a) = -(f (first s x a) * g (first s x a)) :=
  edgeWeight_none_some hf g x (inner s a)

end
end MayerRatios.Test.Block
