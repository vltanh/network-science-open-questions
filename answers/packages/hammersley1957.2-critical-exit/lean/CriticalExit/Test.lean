module

public import CriticalExit.Prices
public import CriticalExit.Medium

@[expose] public section

open Finset
open scoped Classical
namespace CriticalExit

open Filter
variable {V I : Type*}

lemma prob_origin (s : Finset I) (A : Finset I → Prop) (ha : A ∅) : prob 0 s A = 1 := by
  induction s using Finset.induction_on with
  | empty => simp only [prob, powerset_empty, sum_singleton, ite_eq_left ha, mass, prod_empty]
  | @insert i s hi ih => rw [prob_insert hi, ih]; ring

lemma wet_empty {g : I → Bond V} {B : Finset V} {x y : V}
    (hw : Wet g ∅ B x y) : y = x := by
  cases hw with
  | start => rfl
  | step _ _ hi _ => exact (notMem_empty _ hi).elim

theorem limit_test (u : ℕ → EReal) :
    liminf u atTop = 1 ↔
      (∀ t : ℝ, 1 < t → ∀ N : ℕ, ∃ n ≥ N, u n ≤ t) ∧
      (∀ t : ℝ, t < 1 → ∃ N : ℕ, ∀ n ≥ N, (t : EReal) < u n) := by
  rw [liminf_eq_iSup_iInf_of_nat]
  constructor
  · intro h
    constructor
    · intro t ht N
      have e : (⨅ n ≥ N, u n) < (t : EReal) := by
        refine lt_of_le_of_lt (le_iSup (fun k : ℕ => ⨅ n ≥ k, u n) N) ?_
        rw [h]
        exact_mod_cast ht
      obtain ⟨n,hn⟩ := iInf_lt_iff.mp e
      obtain ⟨hN,hu⟩ := iInf_lt_iff.mp hn
      exact ⟨n,hN,hu.le⟩
    · intro t ht
      have e : (t : EReal) < ⨆ k : ℕ, ⨅ n ≥ k, u n := by rw [h]; exact_mod_cast ht
      obtain ⟨k,hk⟩ := lt_iSup_iff.mp e
      exact ⟨k, fun n hn => hk.trans_le (iInf₂_le n hn)⟩
  · rintro ⟨upper,lower⟩
    apply le_antisymm
    · by_contra! h
      obtain ⟨t,ht,hu⟩ := EReal.exists_between_coe_real h
      obtain ⟨N,hN⟩ := lt_iSup_iff.mp hu
      obtain ⟨n,hn,e⟩ := upper t (by exact_mod_cast ht) N
      exact e.not_gt (hN.trans_le (iInf₂_le n hn))
    · by_contra! h
      obtain ⟨t,hu,ht⟩ := EReal.exists_between_coe_real h
      obtain ⟨N,hN⟩ := lower t (by exact_mod_cast ht)
      exact hu.not_ge (le_iSup_of_le N (le_iInf₂ fun n hn => (hN n hn).le))

namespace Medium

variable (G : Medium V I) (x : V)

lemma center (n : ℕ) : x ∈ G.ball x n := by
  induction n with
  | zero => simp [ball]
  | succ n ih => exact mem_union_left _ ih

lemma layer_sep (n : ℕ) : Disjoint (G.ball x n) (G.layer x n) :=
  disjoint_left.mpr fun _ h hl => (mem_sdiff.mp hl).2 h

theorem ball_step (n : ℕ) (y : V) : y ∈ G.ball x (n+1) ↔ y ∈ G.ball x n ∨
    ∃ z ∈ G.ball x n, ∃ i : I, (G.edge i).allows z y := by
  rw [ball, mem_union]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    obtain ⟨i, hi, hy⟩ := mem_biUnion.mp h
    obtain ⟨z, hz, ho⟩ := mem_biUnion.mp hi
    obtain ⟨w,hw⟩ := (G.lists z i).mp ho
    by_cases e : y = z
    · exact Or.inl (e ▸ hz)
    refine Or.inr ⟨z,hz,i,?_⟩
    simp only [mem_insert, mem_singleton] at hy
    unfold Bond.allows at *
    rcases hw with ⟨r,s⟩ | ⟨a,r,s⟩
    · exact Or.inl ⟨r,(hy.resolve_left (fun h => e (h.trans r))).symm⟩
    · exact Or.inr ⟨a,(hy.resolve_right (fun h => e (h.trans s))).symm,s⟩
  · rintro (h|⟨z,hz,i,hi⟩)
    · exact Or.inl h
    refine Or.inr (mem_biUnion.mpr ⟨i,mem_biUnion.mpr ⟨z,hz,
      (G.lists z i).mpr ⟨y,hi⟩⟩, ?_⟩)
    simp only [mem_insert, mem_singleton]
    exact hi.elim (fun h => .inr h.2.symm) (fun h => .inl h.2.1.symm)

theorem critical_range : G.critical x ∈ Set.Icc (0 : ℝ) 1 := by
  let S := {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ t : ℝ, t < 1 → ∃ n, t < G.stay x p n}
  have h0 : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, zero_le_one⟩,fun t ht => ⟨0,?_⟩⟩
    rw [stay, miss, prob_origin]
    · exact ht
    · intro y hy hw
      exact disjoint_left.mp (G.layer_sep x 0) (wet_empty hw ▸ G.center x 0) hy
  have h : ∀ z ∈ S, z ≤ 1 := fun _ hz => hz.1.2
  exact ⟨le_csSup (show BddAbove S from ⟨1,h⟩) h0, csSup_le ⟨0,h0⟩ h⟩

theorem cut_point : G.cutPoint x = G.critical x := by
  unfold cutPoint critical
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun hp => ?_
  simp_rw [stay, confined _ _ hp (G.center x _) (G.layer_sep x _)]
  rfl

theorem criterion : liminf (G.response (G.critical x)) atTop = 1 ↔ G.passes (G.cutPoint x) := by
  rw [cut_point, limit_test]
  have hp := G.critical_range x
  simp only [passes, response, iSup_le_iff, lt_iSup_iff, EReal.coe_le_coe_iff,
    EReal.coe_lt_coe_iff, majorant _ _ hp (G.center _ _) (G.layer_sep _ _),
    minorant _ _ hp (G.center _ _) (G.layer_sep _ _), K]

end Medium
end CriticalExit
