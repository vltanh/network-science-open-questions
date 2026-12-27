module

public import DimerLimit.LadderBalancedPaths

@[expose] public section

open Finset

namespace DimerLimit.Ladder

variable {H i j k x y : ℕ} {s t : Bool} {e S : Finset ℕ} {M K : Edges ℕ}

theorem extend_lower (hx : x ∈ block i) (le : i ≤ j) (bound : j ≤ H) (K : Edges ℕ) :
    total H i (walk i x K) / 2 ≤ total H j (walk j x K) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases le.eq_or_lt with eq|lt
    · subst j
      have p : 0 ≤ total H i (walk i x K) := sum_nonneg fun M _ => wt_nonneg_all H i M
      linarith
    rcases (show i+1 ≤ j from lt).eq_or_lt with eq|lt
    · subst j
      exact step_lower bound hx K
    obtain ⟨k,rfl⟩ : ∃ k, j = k+2 := ⟨j-2,by omega⟩
    have b := ih k (by omega) (by omega) (by omega)
    have c := ih (k+1) (by omega) (by omega) (by omega)
    have d := walk_lower bound (sub_block (show i ≤ k by omega) hx) K
    linarith

theorem as_tip (hx : x ∈ block i) : ∃ j ≤ i, ∃ s, x = tip j s := by
  induction i with
  | zero => exact ⟨0,le_rfl,true,by simpa using hx⟩
  | succ i ih =>
    rcases mem_next.mp hx with hx|⟨s,hx⟩
    · obtain ⟨j,le,s,rfl⟩ := ih hx
      exact ⟨j,by omega,s,rfl⟩
    · exact ⟨_,le_rfl,s,hx⟩

theorem holes (hx : x ∈ block i) (le : i ≤ H) : 1/2 ≤ total H i (walk i x ∅) := by
  obtain ⟨j,lo,s,rfl⟩ := as_tip hx
  obtain ⟨M,w⟩ := line (lo.trans le) s
  have p := w.mass (empty_subset _)
  have q := extend_lower (tip_mem j s) lo le ∅
  linarith

theorem pin_rung (hx : x ∈ block i) (lt : i < H) :
    1/8 ≤ total H H (walk H x {rung i}) := by
  have ht : x ∈ block (i+1) := sub_block (Nat.le_succ _) hx
  have a := holes hx lt.le
  have b := total_mono H (i+1) (byRung_sub hx ∅)
  rw [byRung_value lt,insert_empty_eq] at b
  have c := extend_lower ht lt le_rfl ({rung i} : Edges ℕ)
  linarith only [a,b,c]

theorem pin_domino (hx : x ∈ block i) (lt : i+1 < H) (s : Bool) :
    1/8 ≤ total H H (walk H x {rail (i+1) s}) := by
  have ht := sub_block (show i ≤ i+2 by omega) hx
  have a := holes hx (show i ≤ H by omega)
  have sub : ({rail (i+1) s} : Edges ℕ) ⊆ double (i+1) ∅ := by
    cases s <;> simp [double]
  have b := total_mono H (i+2) ((byDomino_sub hx ∅).trans (walk_mono sub))
  rw [byDomino_value lt] at b
  have c := extend_lower ht lt le_rfl ({rail (i+1) s} : Edges ℕ)
  linarith only [a,b,c]

theorem pin_rail (lt : i < j) (le : j ≤ H) (s : Bool) :
    ∃ t, 1/8 ≤ total H H (walk H (tip j t) {rail i s}) := by
  obtain ⟨t,M,p,em⟩ := via lt le s
  refine ⟨t,?_⟩
  have b := p.mass (singleton_subset_iff.mpr em)
  have c := extend_lower (tip_mem j t) le le_rfl ({rail i s} : Edges ℕ)
  linarith

theorem edge_lower (he : e ∈ graph H) : reserve H ≤ marginal (graph H) (balanced H) e := by
  have p : ∃ x, 1/8 ≤ total H H (walk H x {e}) := by
    obtain ⟨i,im,a⟩ := mem_biUnion.mp he
    rcases stage_cases a with rfl|⟨s,rfl⟩
    · exact ⟨_,pin_rung (tip_mem i true) (mem_range.mp im)⟩
    · obtain ⟨t,w⟩ := pin_rail (mem_range.mp im) le_rfl s
      exact ⟨_,w⟩
  obtain ⟨x,w⟩ := p
  have sub : walk H x {e} ⊆ event (graph H) (fun M => e ∈ M) := by
    intro M hm
    obtain ⟨a,_,_,b⟩ := mem_walk.mp hm
    exact mem_event.mpr ⟨mem_ensemble.mp a,singleton_subset_iff.mp b⟩
  have q := scaled_total zero_le_one (w.trans (total_mono H H sub))
  rwa [mul_one] at q

theorem tip_lower (hx : x ∈ block H) : reserve H ≤ vacancy (graph H) (balanced H) x := by
  have sub : walk H x ∅ ⊆ event (graph H) (fun M => free M x) := by
    intro M hm
    obtain ⟨a,_,f,_⟩ := mem_walk.mp hm
    exact mem_event.mpr ⟨mem_ensemble.mp a,f⟩
  have p := (holes hx le_rfl).trans (total_mono H H sub)
  have q := scaled_total zero_le_one ((show (1 : ℝ)/8 ≤ 1/2 by norm_num).trans p)
  rwa [mul_one] at q

def Pierces (e S : Finset ℕ) : Prop := (∃ y ∈ e, y ∈ S) ∧ ¬e ⊆ S

noncomputable def through (H : ℕ) (S : Finset ℕ) (x : ℕ) :=
  event (graph H) fun M => #M = H ∧ free M x ∧ ∃ e ∈ M, Pierces e S

noncomputable def good (H : ℕ) (S : Finset ℕ) := S.filter fun x => 1/8 ≤ total H H (through H S x)

theorem mem_good : x ∈ good H S ↔ x ∈ S ∧ 1/8 ≤ total H H (through H S x) := mem_filter

theorem mem_through : M ∈ through H S x ↔ M ∈ ensemble (graph H) ∧ #M = H ∧
    free M x ∧ ∃ e ∈ M, Pierces e S := by
  rw [through,mem_event,mem_ensemble]

theorem forced_good (xs : x ∈ S) (p : Pierces e S) (w : 1/8 ≤ total H H (walk H x {e})) :
    x ∈ good H S := by
  refine mem_good.mpr ⟨xs,w.trans (total_mono _ _ ?_)⟩
  intro M hm
  obtain ⟨a,c,f,k⟩ := mem_walk.mp hm
  exact mem_through.mpr ⟨a,c,f,e,singleton_subset_iff.mp k,p⟩

theorem pierce_rung (p : tip (i+1) s ∈ S) (q : tip (i+1) (!s) ∉ S) : Pierces (rung i) S :=
  ⟨⟨_,rung_tip i s,p⟩,fun sub => q (sub (rung_tip i (!s)))⟩

theorem pierce_up (p : tip i s ∉ S) (q : tip (i+1) s ∈ S) : Pierces (rail i s) S :=
  ⟨⟨_,by simp [rail],q⟩,fun sub => p (sub (by simp [rail]))⟩

theorem pierce_down (p : tip i s ∈ S) (q : tip (i+1) s ∉ S) : Pierces (rail i s) S :=
  ⟨⟨_,by simp [rail],p⟩,fun sub => q (sub (by simp [rail]))⟩

end DimerLimit.Ladder
