module

public import CliqueSubdivisions.SeparationBase

@[expose] public section

namespace CliqueSubdivisions.Separation

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Arms Simplicity

variable {s m : ℕ}

def onward (v : Word s m) (R : Finset (Slot m)) (i j : Slot m) :=
  (rest R i j).filter fun k => v k = v j

/-- Follow distinct pairs of the matching, allowing a vertex to recur. -/
def follow (v : Word s m) (π : Shuffle m) (y : Fin s) :
    ℕ → Finset (Slot m) → Slot m → Prop
  | 0, _, i => v (mate π i) = y
  | t+1, R, i => ∃ k ∈ onward v R i (mate π i),
      follow v π y t (rest R i (mate π i)) k

lemma path_follow {v : Word s m} {π : Shuffle m} {y : Fin s}
    (t : ℕ) (p : ℕ → Fin s) (R : Finset (Slot m))
    (hy : p (t+1) = y) (hp : Set.InjOn p (Set.Iic (t+1)))
    (he : ∀ a < t+1, ∃ i ∈ R, mate π i ∈ R ∧ v i = p a ∧ v (mate π i) = p (a+1)) :
    ∃ i ∈ R, v i = p 0 ∧ follow v π y t R i := by
  induction t generalizing p R with
  | zero =>
    obtain ⟨i,hi,_,h₀,h₁⟩ := he 0 (by omega)
    exact ⟨i,hi,h₀,show v (mate π i) = y from h₁.trans hy⟩
  | succ t ih =>
    obtain ⟨i,hi,hj,h₀,h₁⟩ := he 0 (by omega)
    let q a := p (a+1)
    have hq : Set.InjOn q (Set.Iic (t+1)) := by
      intro a ha b hb hab
      exact Nat.succ.inj (hp (Nat.succ_le_succ ha) (Nat.succ_le_succ hb) hab)
    have hq' : ∀ a < t+1, ∃ k ∈ rest R i (mate π i), mate π k ∈ rest R i (mate π i) ∧
        v k = q a ∧ v (mate π k) = q (a+1) := by
      intro a ha
      obtain ⟨k,hk,hl,hₖ,hₗ⟩ := he (a+1) (by omega)
      have hk₀ : k ≠ i := by
        intro eq
        have hh := hp (show a+1 ≤ t+1+1 by omega) (Nat.zero_le _) (hₖ.symm.trans
          ((congrArg v eq).trans h₀))
        omega
      have hl₀ : mate π k ≠ i := by
        intro eq
        have hh := hp (show a+1+1 ≤ t+1+1 by omega) (Nat.zero_le _) (hₗ.symm.trans
          ((congrArg v eq).trans h₀))
        omega
      have hki : k ≠ mate π i := fun eq => hl₀ (by rw [eq,mate_mate])
      have hli : mate π k ≠ mate π i := fun eq => hk₀ (mate_inj π eq)
      exact ⟨k,rest_iff.mpr ⟨hki,hk₀,hk⟩,rest_iff.mpr ⟨hli,hl₀,hl⟩,hₖ,hₗ⟩
    obtain ⟨k,hk,hk₀,hk'⟩ := ih q _ hy hq hq'
    exact ⟨i,hi,h₀,k,mem_filter.mpr ⟨hk,hk₀.trans h₁.symm⟩,hk'⟩

lemma short_follow {v : Word s m} {π : Shuffle m} {x y : Fin s} {J : ℕ}
    (h : short v π x y J) :
    ∃ t ∈ range J, ∃ i ∈ univ.filter (fun i => v i = x), follow v π y t univ i := by
  obtain ⟨j,hj,hJ,p,h₀,h₁,hp,he⟩ := h
  cases j with
  | zero => omega
  | succ t =>
    obtain ⟨i,hi,hx,hf⟩ := path_follow (v := v) (π := π) t p univ h₁ hp (by
      intro a ha
      obtain ⟨k,hk⟩ := he a ha
      exact ⟨k,mem_univ _,mem_univ _,hk⟩)
    exact ⟨t,mem_range.mpr hJ,i,mem_filter.mpr ⟨hi,hx.trans h₀⟩,hf⟩

end

end CliqueSubdivisions.Separation
