module

public import MayerRatios.BreakPlan

@[expose] public section

namespace MayerRatios.Break

open Filter Topology Finset MeasureTheory MayerRatios.Tree MayerRatios.Graft
open scoped Classical
noncomputable section

variable {ι : Type} {d : ℕ} {f : Space d → ℝ}

variable {t : Tree ι} {v : ι} {l : ℕ} {U : Finset ι}

lemma cut_level (hv : t.depth v = l) (hp : ∀ i, t.depth i = l+1 → t.parent i = some v)
    (hU : ∀ i, i ∈ U ↔ l < t.depth i) : Cut t (some v) U := by
  refine ⟨fun i hi => ?_,fun i hi => ?_,fun i hi j hj => ?_⟩
  · rw [level_some,hv]
    exact (hU i).mp hi
  · have hl := (hU i).mp hi
    have he := t.level_step i
    by_cases h : t.depth i = l+1
    · exact Or.inl (hp i h)
    cases e : t.parent i with
    | none =>
      rw [e,level_none] at he
      omega
    | some j =>
      rw [e,level_some] at he
      exact Or.inr ⟨j,(hU j).mpr (by omega),rfl⟩
  · have hl := (hU i).mp hi
    rw [hU,t.level_step j,hj,level_some]
    omega

variable [Fintype ι] {z : ι → Draw d} {n : ℕ}

lemma tag_unique (hw : t.weight f z ≠ 0) {i j : ι} (h : t.depth i = t.depth j)
    (he : (z i).2 = (z j).2) : i = j := by
  by_contra hne
  apply hw
  refine prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ j) ?_)
  exact ite_eq_left ⟨hne,h,he⟩

/-- In a tree of nonzero weight the cut uniquely determines the grafting vertex. -/
lemma recover_tip (hw : t.weight f z ≠ 0) (hv : t.depth v = l)
    (hz : ∀ i, t.depth i = l → (z i).2 ≤ (z v).2)
    (hU : ∀ i, i ∈ U ↔ l < t.depth i) (h : Cut t (some v) U)
    {r : Option (Trunk U)} (hr : last U h.trunk z r) :
    r = outside U (some v) ∧ h.trunk.level r = l := by
  have hv' : v ∉ U := h.unselected rfl
  let w : Trunk U := ⟨v,hv'⟩
  have hm : l ≤ h.trunk.level r := hv ▸ (hr w).1
  cases r with
  | none =>
    rw [level_none] at hm
    have := t.depth_pos v
    omega
  | some j =>
    have hl : t.depth j.val = l :=
      le_antisymm (le_of_not_gt fun he => j.property ((hU j.val).mpr he)) hm
    have hd := hv.trans hl.symm
    have he : (z v).2 ≤ (z j.val).2 := (hr w).2 hd
    have eq := tag_unique hw hd (le_antisymm he (hz j.val hl))
    refine ⟨?_,hl⟩
    rw [outside,dite_eq_right hv']
    exact congrArg some (Subtype.ext eq.symm)

lemma joined_cover (hn : Fintype.card ι = n+1) (hw : t.weight f z ≠ 0) :
    ∃ p : Plan ι n, suitable z p ∧ joined z p = t := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by rw [hn]; omega)
  obtain ⟨l,hl⟩ := first_exists t z
  obtain ⟨v,⟨hv,hp⟩,hz⟩ := hl.1
  let W := univ.filter (fun i => l < t.depth i)
  have hW (i : ι) : i ∈ W ↔ l < t.depth i := by simp [W]
  have h := cut_level hv hp hW
  have hk : W.card ∈ range (n+1) := by
    rw [mem_range,← hn,← card_univ]
    exact card_lt_card ⟨subset_univ _,fun hsub => h.unselected rfl (hsub (mem_univ _))⟩
  let V : Labels ι W.card := ⟨W,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  let p : Plan ι n := ⟨⟨W.card,hk⟩,V,h.branch,h.trunk⟩
  obtain ⟨hr,hg⟩ := recover_tip hw hv hz hW h (tip_last z p.2)
  have he : joined z p = t := by
    change glue W h.branch h.trunk (tip z p.2) = t
    rw [hr,h.restore]
  refine ⟨p,(first_joined hn z p).mp ?_,he⟩
  rw [he,show grade z p.2 = l from hg]
  exact hl

end
end MayerRatios.Break
