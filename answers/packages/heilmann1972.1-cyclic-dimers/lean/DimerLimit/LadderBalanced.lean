module

public import DimerLimit.LadderBalancedCover

public section

open Finset

namespace DimerLimit.Ladder

variable {H i x y : ℕ} {M : Edges ℕ} {S : Finset ℕ}

theorem sum_holes {r : ℝ} (H : ℕ) (sub : S ⊆ block i) (F : ℕ → Finset (Edges ℕ))
    (valid : ∀ x ∈ S, F x ⊆ walk i x ∅)
    (size : ∀ x ∈ S, r ≤ total H i (F x)) :
    (#S : ℝ) * r ≤ total H i (S.biUnion F) := by
  have sep : (↑S : Set ℕ).PairwiseDisjoint F := by
    intro x hx y hy ne
    apply disjoint_left.mpr
    intro M a b
    obtain ⟨p,c,u,_⟩ := mem_walk.mp (valid x hx a)
    obtain ⟨_,_,v,_⟩ := mem_walk.mp (valid y hy b)
    exact ne (only_hole p c (sub hx) (sub hy) u v)
  rw [total,sum_biUnion sep]
  have z := sum_le_sum size
  simpa [total,nsmul_eq_mul] using z

theorem passing_gap (odd : #S % 2 = 1) (xs : x ∈ S) (hm : M ∈ through H S x) :
    2 * #(inside M S) + 3 ≤ #S := by
  obtain ⟨p,_,free,⟨e,he,⟨y,ye,ys⟩,out⟩⟩ := mem_through.mp hm
  obtain ⟨sub,m⟩ := mem_ensemble.mp p
  have fx : x ∉ covered (inside M S) :=
    free_iff.mp (fun f hf => free f (mem_inside.mp hf).1)
  have fy : y ∉ covered (inside M S) := by
    intro t
    obtain ⟨f,hf,yf⟩ := mem_biUnion.mp t
    have eq := m _ he _ (mem_inside.mp hf).1 _ ye yf
    exact out (eq.symm ▸ (mem_inside.mp hf).2)
  have ne : x ≠ y := by rintro rfl; exact free _ he ye
  have le : 1 < #(S \ covered (inside M S)) :=
    one_lt_card.mpr ⟨x,mem_sdiff.mpr ⟨xs,fx⟩,y,mem_sdiff.mpr ⟨ys,fy⟩,ne⟩
  have c := card_sdiff_add_card_eq_card (covered_inside (M := M) (S := S))
  rw [twice_inside m ((pairs _).subset sub)] at c
  omega

theorem lower_proper (sub : S ⊆ block H) (odd : #S % 2 = 1) (proper : S ≠ block H)
    (large : 3 ≤ #S) :
    (((#S : ℝ) - 1) / 2) / 8 ≤ total H H ((good H S).biUnion (through H S)) := by
  have lo := proportion sub odd proper large H le_rfl (by intro j a b; omega)
  have low : (#S : ℝ) ≤ 2 * #(good H S) + 1 := by exact_mod_cast lo
  have sub' : good H S ⊆ block H := fun _ h => sub (mem_good.mp h).1
  have into (x : ℕ) (_ : x ∈ good H S) : through H S x ⊆ walk H x ∅ := by
    intro M hm
    obtain ⟨p,c,f,_⟩ := mem_through.mp hm
    exact mem_walk.mpr ⟨p,c,f,empty_subset _⟩
  apply le_trans _ (sum_holes H sub' (through H S) into (fun _ hx => (mem_good.mp hx).2))
  linarith

theorem lower_whole (i : ℕ) :
    (((#(block (i+1)) : ℝ) - 1) / 2) / 8 ≤
      total (i+1) (i+1) ((block i).biUnion fun x => walk i x ∅) := by
  have p := sum_holes (i+1) (Subset.rfl : block i ⊆ block i) (fun x => walk i x ∅)
    (fun _ _ => Subset.rfl) (fun _ hx => holes hx (Nat.le_succ _))
  have ratio : eps (i+1) i = 1/4 := by norm_num [eps,factor]
  have eq (D : Finset (Edges ℕ)) : total (i+1) (i+1) D = 1/4 * total (i+1) i D := by
    simp only [total,wt_idle (i+1) i,ratio,mul_sum]
  rw [eq,card_block]
  rw [card_block] at p
  push_cast at p ⊢
  linarith [Nat.cast_nonneg (α := ℝ) i]

theorem balanced_witnesses (sub : S ⊆ block H) (odd : #S % 2 = 1) :
    ∃ D ⊆ ensemble (graph H), (∀ M ∈ D, 2 * #(inside M S) + 3 ≤ #S) ∧
      (((#S : ℝ) - 1) / 2) / 8 ≤ total H H D := by
  by_cases one : #S = 1
  · exact ⟨∅,empty_subset _,by simp,by simp [total,one]⟩
  have big : 3 ≤ #S := by omega
  by_cases proper : S ≠ block H
  · refine ⟨(good H S).biUnion (through H S),?_,?_,lower_proper sub odd proper big⟩
    · intro M hm
      obtain ⟨x,_,h⟩ := mem_biUnion.mp hm
      exact (mem_through.mp h).1
    · intro M hm
      obtain ⟨x,hx,h⟩ := mem_biUnion.mp hm
      exact passing_gap odd (mem_good.mp hx).1 h
  · have eq := not_not.mp proper
    subst S
    cases H with
    | zero => simp at big
    | succ i =>
      refine ⟨(block i).biUnion fun x => walk i x ∅,?_,?_,lower_whole i⟩
      · intro M hm
        obtain ⟨x,_,h⟩ := mem_biUnion.mp hm
        exact keep (walk_sub _ _ _ h)
      · intro M hm
        obtain ⟨x,_,h⟩ := mem_biUnion.mp hm
        obtain ⟨p,c,_⟩ := mem_walk.mp h
        change 2 * #(prev (i+1) M) + 3 ≤ _
        rw [prev_id (keep p),c,card_block]
        omega

theorem balanced_blossom (sub : S ⊆ block H) (odd : #S % 2 = 1) :
    (∑ e ∈ inside (graph H) S, marginal (graph H) (balanced H) e) ≤
      (1 - reserve H) * ((#S : ℝ) - 1) / 2 := by
  obtain ⟨D,d,gap,w⟩ := balanced_witnesses sub odd
  have h0 : 1 ≤ (#S : ℝ) := by
    exact_mod_cast (show 1 ≤ #S by omega)
  have p := scaled_total (by linarith) w
  have z := odd_excess (pairs H) (fun e _ => (balanced_pos H e).le) odd D d gap
  linarith only [p,z]

theorem balanced_ladder (h : ℕ) (ph : 0 < h) :
    Pairs (graph h) ∧
    (∀ e ∈ graph h, e ⊆ block h ∧ 0 < balanced h e) ∧
    (∀ v, #((graph h).filter fun e => v ∈ e) ≤ 3) ∧
    ({0,1} : Finset ℕ) ∈ graph h ∧ balanced h {0,1} = 2 ^ (h+1) ∧
    0 < reserve h ∧ reserve h < 1 ∧
    (∀ e ∈ graph h, reserve h ≤ marginal (graph h) (balanced h) e) ∧
    (∀ v ∈ block h, reserve h ≤ vacancy (graph h) (balanced h) v) ∧
    (∀ S ⊆ block h, #S % 2 = 1 →
      (∑ e ∈ inside (graph h) S, marginal (graph h) (balanced h) e) ≤
        (1 - reserve h) * ((#S : ℝ) - 1) / 2) := by
  have e : balanced h {0,1} = 2 ^ (h+1) := by
    change balanced h (rail 0 false) = _
    rw [rail_value ph,Nat.sub_zero]
  refine ⟨pairs _,fun f hf => ⟨graph_sub hf,balanced_pos _ _⟩,degree_bound _,origin_edge ph,e,
    ?_,?_,fun _ hf => edge_lower hf,fun _ hx => tip_lower hx,fun _ sub odd => balanced_blossom sub odd⟩
  · unfold reserve
    positivity
  · unfold reserve
    apply (div_lt_iff₀ (by positivity : 0 < 24 * (2 * h + 1 : ℝ))).mpr
    linarith [Nat.cast_nonneg (α := ℝ) h]

end DimerLimit.Ladder
