module

public import MayerRatios.GraphGas
public import MayerRatios.TreeBase

@[expose] public section

namespace MayerRatios

open Finset
open scoped Classical
noncomputable section

variable {d : ℕ} {ι : Type}

/-- The signed pair factor has the stated value under either orientation. -/
theorem bondFactor_mk {f : Space d → ℝ} (he : ∀ y, f (-y) = f y)
    (x : ι → Space d) (u v : Option ι) :
    bondFactor f x (Sym2.mk u v) = -f (pinned x u - pinned x v) := by
  unfold bondFactor
  rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out (Sym2.mk u v)) with
    ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rw [ha,hb]
  · rw [ha,hb,← neg_sub,he]

namespace Tree

variable {t : Tree ι} {p : ι → ℝ} {i j : ι}

/-- Strict orientation of an optional edge by its levels and priorities. -/
def extraPair (t : Tree ι) (p : ι → ℝ) (i j : ι) : Prop :=
  (t.depth i = t.depth j ∧ p i < p j) ∨
  (t.depth i = t.depth j + 1 ∧ (t.parent i).elim 0 p < p j)

lemma level_zero_iff (t : Tree ι) (v : Option ι) : t.level v = 0 ↔ v = none := by
  cases v with
  | none => simp
  | some i => simp [Nat.ne_of_gt (t.depth_pos i)]

lemma parent_label_ne (t : Tree ι) (i : ι) : t.parent i ≠ some i := by
  intro he
  have h := t.level_step i
  rw [he,level_some] at h
  omega

lemma parentBond_inj (t : Tree ι) :
    Function.Injective (fun i => Sym2.mk (some i) (t.parent i)) := by
  intro i j h
  rcases Sym2.eq_iff.mp h with ⟨a,_⟩ | ⟨a,b⟩
  · exact Option.some.inj a
  · have hi := t.level_step i
    have hj := t.level_step j
    rw [b,level_some] at hi
    rw [← a,level_some] at hj
    omega

lemma extraPair_asymm (h : t.extraPair p i j) : ¬ t.extraPair p j i := by
  rintro (⟨he,hj⟩ | ⟨he,_⟩)
  · rcases h with ⟨_,hi⟩ | ⟨hi,_⟩
    · exact not_lt.mpr hj.le hi
    · omega
  · rcases h with ⟨hi,_⟩ | ⟨hi,_⟩ <;> omega

lemma extraPair_not_parent (h : t.extraPair p i j) : t.parent i ≠ some j := by
  intro e
  have hs := t.level_step i
  rw [e,level_some] at hs
  rcases h with ⟨a,_⟩ | ⟨_,b⟩
  · omega
  · simp [e] at b

variable [Fintype ι] {v w : Option ι}

lemma mem_mandatory (t : Tree ι) (i : ι) :
    Sym2.mk (some i) (t.parent i) ∈ t.mandatory :=
  mem_image.mpr ⟨i,mem_univ _,rfl⟩

lemma mem_optional (h : t.extraPair p i j) : Sym2.mk (some i) (some j) ∈ t.optional p :=
  mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

lemma optional_iff {e : Sym2 (Option ι)} :
    e ∈ t.optional p ↔ ∃ i j, t.extraPair p i j ∧ Sym2.mk (some i) (some j) = e := by
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,a,b⟩ := mem_image.mp h
    exact ⟨i,j,(mem_filter.mp a).2,b⟩
  · rintro ⟨i,j,h,rfl⟩
    exact mem_optional h

lemma mandatory_disjoint_optional (t : Tree ι) (p : ι → ℝ) :
    Disjoint t.mandatory (t.optional p) := by
  refine disjoint_left.mpr fun e hm ho => ?_
  obtain ⟨k,_,rfl⟩ := mem_image.mp hm
  obtain ⟨i,j,h,hk⟩ := optional_iff.mp ho
  rcases Sym2.eq_iff.mp hk with ⟨a,b⟩ | ⟨a,b⟩
  · cases Option.some.inj a
    exact extraPair_not_parent h b.symm
  · cases Option.some.inj b
    have hs := t.level_step k
    rw [← a,level_some] at hs
    rcases h with ⟨he,_⟩ | ⟨he,_⟩ <;> omega

lemma admissible_nondiagonal {e : Sym2 (Option ι)}
    (h : e ∈ t.mandatory ∪ t.optional p) : ¬ e.IsDiag := by
  rcases mem_union.mp h with hm | ho
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hm
    exact fun he => parent_label_ne t i (Sym2.mk_isDiag_iff.mp he).symm
  · obtain ⟨i,j,hij,rfl⟩ := optional_iff.mp ho
    intro he
    cases Option.some.inj (Sym2.mk_isDiag_iff.mp he)
    exact extraPair_asymm hij hij

lemma level_bound (h : Sym2.mk v w ∈ t.mandatory ∪ t.optional p) :
    t.level w ≤ t.level v + 1 := by
  rcases mem_union.mp h with hm | ho
  · obtain ⟨i,_,e⟩ := mem_image.mp hm
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [level_some,t.level_step]
      omega
    · exact (t.level_step i).le
  · obtain ⟨i,j,hij,e⟩ := optional_iff.mp ho
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rw [level_some,level_some] <;>
      rcases hij with ⟨hij,_⟩ | ⟨hij,_⟩ <;> omega

lemma parent_priority (h : Sym2.mk (some i) v ∈ t.mandatory ∪ t.optional p)
    (hv : t.depth i = t.level v + 1) :
    t.parent i = v ∨ (t.parent i).elim 0 p < v.elim 0 p := by
  rcases mem_union.mp h with hm | ho
  · obtain ⟨j,_,e⟩ := mem_image.mp hm
    rcases Sym2.eq_iff.mp e with ⟨a,b⟩ | ⟨a,b⟩
    · cases Option.some.inj a
      exact .inl b
    · have hj := t.level_step j
      rw [b,level_some] at hj
      rw [← a,level_some] at hv
      omega
  · obtain ⟨j,k,hjk,e⟩ := optional_iff.mp ho
    rcases Sym2.eq_iff.mp e with ⟨a,b⟩ | ⟨a,b⟩
    · cases Option.some.inj a
      rw [← b,level_some] at hv
      rcases hjk with ⟨he,_⟩ | ⟨_,hp⟩
      · omega
      · rw [← b]
        exact .inr hp
    · cases Option.some.inj b
      rw [← a,level_some] at hv
      rcases hjk with ⟨he,_⟩ | ⟨he,_⟩ <;> omega

end Tree

end
end MayerRatios
