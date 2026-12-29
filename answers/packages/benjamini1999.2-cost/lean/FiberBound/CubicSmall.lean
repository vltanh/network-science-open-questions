module

public import FiberBound.CubicWitness
public import FiberBound.Universal

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Cubic

namespace Small

open MeasureTheory

variable {V G : Type} [Group G] {R : V → V → Prop} {e : G ≃ V} {S : Finset G}

lemma outgoing [Infinite V] (he : cayley R e S) (K : Finset V) (hK : e 1 ∈ K) :
    ∃ x ∈ K, ∃ y ∉ K, R x y ∧ R y x := by
  by_contra! h
  have step (g s) (hs : s ∈ S) (hg : e g ∈ K) : e (g*s) ∈ K := by
    by_contra hn
    exact h _ hg _ hn ((he.2.2.2 _ _).mpr (by simpa using hs))
      ((he.2.2.2 _ _).mpr (by simpa [mul_assoc] using he.2.1 _ hs))
  obtain ⟨v,hv⟩ := Infinite.exists_notMem_finset K
  obtain ⟨g,rfl⟩ := e.surjective v
  apply hv
  exact Subgroup.closure_induction_right (s := (S : Set G)) (p := fun x _ => e x ∈ K)
    hK (fun x _ y hy => step x y hy) (fun x _ y hy => step x y⁻¹ (he.2.1 y hy))
    (by rw [he.2.2.1]; exact Subgroup.mem_top _)

lemma add_vertex (K : Finset V) (x y : V) (hx : x ∈ K) (hy : y ∉ K)
    (h : R x y) (h' : R y x) :
    2 + ∑ v ∈ K, induced R K v ≤ ∑ v ∈ insert y K, induced R (insert y K) v := by
  have hp : 1 ≤ induced R (insert y K) y := by
    have ht : 1 ≤ #((insert y K).filter (R y)) :=
      card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_insert_of_mem hx,h'⟩⟩
    unfold induced
    exact_mod_cast ht
  have he (v) (_ : v ∈ K) : (if v = x then (1:ℝ) else 0) +
      induced R K v ≤ induced R (insert y K) v := by
    by_cases hv : v = x
    · subst v
      rw [ite_eq_left rfl,induced,induced,filter_insert,ite_eq_left h,
        card_insert_of_notMem (by simp [hy]),Nat.cast_add,Nat.cast_one,add_comm]
    · rw [ite_eq_right hv,zero_add]
      unfold induced
      exact_mod_cast card_le_card (filter_subset_filter (R v) (subset_insert y K))
  have hh := sum_le_sum he
  rw [sum_add_distrib,sum_ite_eq' _ _ (fun _ => 1),ite_eq_left hx] at hh
  rw [sum_insert hy]
  linarith

lemma large [Infinite V] (he : cayley R e S) (n : ℕ) :
    ∃ K : Finset V, e 1 ∈ K ∧ K.card = n+1 ∧
      2 * (n:ℝ) ≤ ∑ v ∈ K, induced R K v := by
  induction n with
  | zero =>
    refine ⟨{e 1},by simp,by simp,?_⟩
    simp [induced]
  | succ n ih =>
    obtain ⟨K,hK,hk,ht⟩ := ih
    obtain ⟨x,hx,y,hy,h,h'⟩ := outgoing he K hK
    refine ⟨insert y K,mem_insert_of_mem hK,by rw [card_insert_of_notMem hy,hk],?_⟩
    apply LE.le.trans _ (add_vertex K x y hx hy h h')
    push_cast
    linarith


lemma infinite_bound [Infinite V] (he : cayley R e S) {d : ℝ}
    (h : d ∈ upperBounds (finiteScores R)) : 2 ≤ d := by
  by_contra! hh
  obtain ⟨n,hn⟩ := exists_nat_gt (d / (2-d))
  obtain ⟨K,hK,hk,ht⟩ := large he n
  have hp : K.Nonempty := ⟨_,hK⟩
  have hm := h ⟨K,hp,rfl⟩
  rw [div_le_iff₀ (by exact_mod_cast card_pos.mpr hp),hk,Nat.cast_add,Nat.cast_one] at hm
  rw [div_lt_iff₀ (by linarith)] at hn
  linarith

lemma finite_case [Finite V] [Countable V] (he : cayley R e S) :
    IsLUB (finiteScores R) S.card ∧ IsLUB (bondScores R e S) S.card := by
  let _ : Fintype V := Fintype.ofFinite _
  let _ : Nonempty V := ⟨e 1⟩
  have hh (v : V) : induced R univ v = S.card := by
    obtain ⟨g,rfl⟩ := e.surjective v
    simp [he.degree]
  have hv : 0 < (Fintype.card V:ℝ) := by exact_mod_cast Fintype.card_pos
  have ht : (S.card:ℝ) ∈ finiteScores R := by
    refine ⟨univ,univ_nonempty,?_⟩
    simp [hh,mul_div_cancel_left₀ _ hv.ne']
  have hl : (S.card:ℝ) ∈ lawScores R e := by
    let C := fun (_ : Unit) (_ : V) => (univ : Finset V)
    refine ⟨Unit,inferInstance,Measure.dirac (),C,inferInstance,?_,?_,?_,?_⟩
    · intro _
      simp [cells,C]
    · intro _ _
      exact Set.Countable.measurableSet (Set.to_countable _)
    · intro g
      refine ⟨MeasurableEquiv.refl _,MeasurePreserving.id _,fun _ _ => ?_⟩
      ext u
      simp [C]
    · simp [C,hh]
  exact ⟨⟨he.score_le,fun _ h => h ht⟩,bond_lub he ⟨he.law_le he.score_le,fun _ h => h hl⟩⟩

end Small

/-- Companion Proposition 16 `prop:lowDegree`.
Cayley graphs of degree at most two have both suprema equal to their degree. -/
theorem lowDegree {V G : Type} [Countable V] [Group G] (R : V → V → Prop)
    (e : G ≃ V) (S : Finset G) (he : cayley R e S) (hd : S.card ≤ 2) :
    IsLUB (finiteScores R) S.card ∧ IsLUB (bondScores R e S) S.card := by
  rcases finite_or_infinite V with hf|hi
  · exact Small.finite_case he
  have h₂ := Small.infinite_bound he he.score_le
  have hS : S.card = 2 := Nat.le_antisymm hd (by exact_mod_cast h₂)
  have hs : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨a,b,ha,hb,_,ha',hb',hl,_⟩ := universal R e S he hs
  have hu := Small.infinite_bound he ha.1
  rw [hS] at ha' hl ⊢
  norm_num at ha' hl ⊢
  have ae : a = 2 := le_antisymm ha' hu
  rw [ae] at hl
  norm_num at hl
  have be : b = 2 := by linarith
  rw [ae] at ha
  rw [be] at hb
  exact ⟨ha,bond_lub he hb⟩

end Cubic

end FiberBound
