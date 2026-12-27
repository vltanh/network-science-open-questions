module

public import DimerLimit.LadderBalancedWeights

@[expose] public section

open Finset

namespace DimerLimit.Ladder

variable {H i : ℕ} {s t : Bool} {M N : Edges ℕ} {A B C : Finset (Edges ℕ)}

noncomputable def total (H i : ℕ) (A : Finset (Edges ℕ)) := ∑ M ∈ A, wt H i M

noncomputable def Z (H i : ℕ) := total H i (ensemble (graph i))

noncomputable def tips (i : ℕ) (s : Bool) := event (graph i) fun M => free M (tip i s)

noncomputable def U (H i : ℕ) (s : Bool) := total H i (tips i s)

noncomputable def rungs (i : ℕ) := (ensemble (graph i)).image fun M => insert (rung i) M

noncomputable def rails (i : ℕ) (s : Bool) := (tips i s).image fun M => insert (rail i s) M

noncomputable def dominos : ℕ → Finset (Edges ℕ)
  | 0 => ∅
  | i+1 => (ensemble (graph i)).image (double (i+1))

theorem mem_tips : M ∈ tips i s ↔ M ∈ ensemble (graph i) ∧ free M (tip i s) := by
  rw [tips,mem_event,mem_ensemble]

theorem total_mono (H i : ℕ) (sub : A ⊆ B) : total H i A ≤ total H i B :=
  sum_le_sum_of_subset_of_nonneg sub fun M _ _ => wt_nonneg_all H i M

theorem total_union (H i : ℕ) (A B : Finset (Edges ℕ)) :
    total H i (A ∪ B) ≤ total H i A + total H i B := by
  unfold total
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun M _ => wt_nonneg_all H i M)

theorem total_cover (H i : ℕ) (sub : A ⊆ B ∪ C) :
    total H i A ≤ total H i B + total H i C :=
  (total_mono H i sub).trans (total_union _ _ _ _)

theorem idle_total (H i : ℕ) :
    total H (i+1) (ensemble (graph i)) = eps H i * Z H i := by
  simp only [Z,total,wt_idle H i,← mul_sum]

theorem rung_total (lt : i < H) : total H (i+1) (rungs i) = Z H i / 2 := by
  rw [rungs,total,sum_image (insert_inj (rung_mem _)),Z,total,sum_div]
  exact sum_congr rfl fun M hm => wt_rung lt hm

theorem rail_total (lt : i < H) (s : Bool) : total H (i+1) (rails i s) = U H i s := by
  have sub : tips i s ⊆ ensemble (graph i) := fun _ h => (mem_tips.mp h).1
  rw [rails,total,sum_image ((insert_inj (rail_mem i s)).mono sub),U,total]
  exact sum_congr rfl fun M hm => wt_rail lt (sub hm) _

theorem domino_total (lt : i+1 < H) : total H (i+2) (dominos (i+1)) = Z H i / 2 := by
  rw [dominos,total,sum_image (double_inj _),Z,total,sum_div]
  exact sum_congr rfl fun M hm => wt_double lt hm

theorem prior_free (hn : N ∈ ensemble (graph (i+1))) (en : rail i s ∈ N) :
    free (prev i N) (tip i s) := by
  intro e he xe
  have eq := (mem_ensemble.mp hn).2 _ (prev_sub _ _ he) _ en _ xe (by simp [rail])
  exact fresh_edge (rail_mem i s) (mem_ensemble.mp (old hn)).1 (eq ▸ he)

theorem in_rails (hn : N ∈ ensemble (graph (i+1))) (eq : N = insert (rail i s) (prev i N)) :
    N ∈ rails i s := by
  have en : rail i s ∈ N := by rw [eq]; simp
  exact mem_image.mpr ⟨_,mem_tips.mpr ⟨old hn,prior_free hn en⟩,eq.symm⟩

theorem in_dominos (hn : N ∈ ensemble (graph (i+1))) (eq : N = double i (prev i N)) :
    N ∈ dominos i := by
  have hm := old hn
  cases i with
  | zero =>
    have c := congrArg Finset.card eq
    rw [double_size hm] at c
    have le := card_le hn
    omega
  | succ i =>
    have no (s) : free (prev (i+1) N) (tip (i+1) s) :=
      prior_free hn (by rw [eq]; cases s <;> simp [double])
    have sub : prev (i+1) N ⊆ graph i := by
      intro e he
      have g := (mem_ensemble.mp hm).1 he
      rw [graph_next,mem_union] at g
      refine g.resolve_right ?_
      intro t
      rcases stage_cases t with rfl|⟨s,rfl⟩
      · exact no false _ he (rung_tip _ _)
      · exact no s _ he (by simp [rail])
    rw [dominos]
    exact mem_image.mpr ⟨_,mem_ensemble.mpr ⟨sub,(mem_ensemble.mp hm).2⟩,eq.symm⟩

theorem transfer_cover (i : ℕ) : ensemble (graph (i+1)) ⊆
    ((ensemble (graph i) ∪ rungs i) ∪ (rails i false ∪ rails i true)) ∪ dominos i := by
  intro N hn
  have hm := old hn
  simp only [mem_union]
  rcases extension_cases hn with eq|eq|⟨s,eq⟩|eq
  · exact Or.inl (Or.inl (Or.inl (eq.symm ▸ hm)))
  · exact Or.inl (Or.inl (Or.inr (mem_image.mpr ⟨_,hm,eq.symm⟩)))
  · refine Or.inl (Or.inr ?_)
    cases s
    · exact Or.inl (in_rails hn eq)
    · exact Or.inr (in_rails hn eq)
  · exact Or.inr (in_dominos hn eq)

theorem tips_cover (i : ℕ) (s : Bool) :
    tips (i+1) s ⊆ ensemble (graph i) ∪ rails i (!s) := by
  intro N hn
  obtain ⟨hn,hole⟩ := mem_tips.mp hn
  have hm := old hn
  rw [mem_union]
  have no : rail i s ∉ N := fun e => hole _ e (by simp [rail])
  rcases extension_cases hn with eq|eq|⟨t,eq⟩|eq
  · exact Or.inl (eq.symm ▸ hm)
  · exact (hole (rung i) (by rw [eq]; simp) (rung_tip _ s)).elim
  · have ne : t ≠ s := by rintro rfl; exact no (by rw [eq]; simp)
    have ts : t = !s := by cases t <;> cases s <;> trivial
    subst t
    exact Or.inr (in_rails hn eq)
  · apply (no _).elim
    rw [eq]
    cases s <;> simp [double]

theorem tip_step (lt : i < H) (s : Bool) :
    U H (i+1) s ≤ eps H i * Z H i + U H i (!s) := by
  have b := total_cover H (i+1) (tips_cover i s)
  rw [idle_total,rail_total lt] at b
  exact b

theorem partition_step (lt : i < H) :
    Z H (i+1) ≤ (1/2 + eps H i) * Z H i + U H i false + U H i true +
      total H (i+1) (dominos i) := by
  have a := total_cover H (i+1) (transfer_cover i)
  have b := total_union H (i+1) (ensemble (graph i) ∪ rungs i) (rails i false ∪ rails i true)
  have c := total_union H (i+1) (ensemble (graph i)) (rungs i)
  have d := total_union H (i+1) (rails i false) (rails i true)
  rw [idle_total,rung_total lt] at c
  rw [rail_total lt,rail_total lt] at d
  unfold Z at c ⊢
  linarith only [a,b,c,d]

end DimerLimit.Ladder
