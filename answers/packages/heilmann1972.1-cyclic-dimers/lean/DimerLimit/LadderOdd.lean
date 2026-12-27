module

public import DimerLimit.LadderWitness

@[expose] public section

open Finset

namespace DimerLimit.Ladder

variable {h i x y : ℕ} {s : Bool} {M N : Edges ℕ} {e S : Finset ℕ} {a : ℝ}

def Crossing (a : ℝ) (h : ℕ) (S : Finset ℕ) : Prop :=
  ∃ x ∈ S, ∃ M, Opt a h x M ∧ ∃ e ∈ M, (∃ y ∈ e, y ∈ S) ∧ ¬ e ⊆ S

theorem lift_crossing (p : Crossing a h (S ∩ block h)) : Crossing a (h+1) S := by
  obtain ⟨x,hx,M,opt,e,em,⟨y,ye,ys⟩,out⟩ := p
  refine ⟨x,(mem_inter.mp hx).1,_,opt.rise (mem_inter.mp hx).2,e,mem_insert_of_mem em,
    ⟨y,ye,(mem_inter.mp ys).1⟩,?_⟩
  exact fun sub => out (subset_inter sub (graph_sub ((mem_ensemble.mp opt.feasible).1 em)))

theorem cross_one (a : ℝ) (sub : S ⊆ block (h+1)) (big : 1 < #S)
    (present : tip (h+1) s ∈ S) (missing : tip (h+1) (!s) ∉ S) : Crossing a (h+1) S := by
  have some_old : ∃ x ∈ S, x ∈ block h := by
    by_contra! no
    have eq (x) (hx : x ∈ S) : x = tip (h+1) s := by
      obtain ⟨t,rfl⟩ := (mem_next.mp (sub hx)).resolve_left (no x hx)
      have ne : t ≠ !s := fun eq => missing (eq ▸ hx)
      have ts : t = s := by cases t <;> cases s <;> trivial
      rw [ts]
    have le : #S ≤ 1 := card_le_one.mpr (fun x hx y hy => (eq x hx).trans (eq y hy).symm)
    omega
  obtain ⟨x,hx,xo⟩ := some_old
  obtain ⟨M,opt⟩ := expose a xo
  exact ⟨x,hx,_,opt.rise xo,rung h,mem_insert_self _ _,⟨_,rung_tip _ s,present⟩,
    fun inS => missing (inS (rung_tip _ (!s)))⟩

theorem cross_rail (a : ℝ) (both : ∀ s, tip (h+1) s ∈ S) (out : tip h s ∉ S) :
    Crossing a (h+1) S := by
  obtain ⟨M,opt⟩ := expose a (tip_mem h s)
  exact ⟨_,both (!s),_,opt.slide,rail h s,mem_insert_self _ _,
    ⟨_,by simp [rail],both s⟩,fun sub => out (sub (by simp [rail]))⟩

theorem lower_nonblock (sub : S ⊆ block (h+1)) (notblock : ∀ i ≤ h+1, S ≠ block i)
    (both : ∀ s, tip (h+1) s ∈ S) (both_old : ∀ s, tip h s ∈ S) :
    (∀ i ≤ h, S ∩ block h ≠ block i) ∧ 1 < #(S ∩ block h) := by
  have low (i) (le : i ≤ h) (eq : S ∩ block h = block i) : False := by
    have t : tip h true ∈ block i := eq ▸ mem_inter.mpr ⟨both_old true,tip_mem _ _⟩
    simp [tip] at t
    have ih : i = h := by omega
    subst i
    apply notblock (h+1) le_rfl
    refine Subset.antisymm sub ?_
    intro x hx
    rcases mem_next.mp hx with a|⟨s,rfl⟩
    · have c : x ∈ S ∩ block h := by rw [eq]; exact a
      exact (mem_inter.mp c).1
    · exact both s
  refine ⟨low,?_⟩
  cases h with
  | zero =>
    exfalso
    apply low 0 le_rfl
    ext x
    have mem : 0 ∈ S := by simpa using both_old false
    simp
    rintro rfl
    exact mem
  | succ h =>
    exact one_lt_card.mpr ⟨_,mem_inter.mpr ⟨both_old false,tip_mem _ _⟩,
      _,mem_inter.mpr ⟨both_old true,tip_mem _ _⟩,tips_ne h false⟩

theorem nonblock (a : ℝ) (sub : S ⊆ block h) (big : 1 < #S) (nb : ∀ i ≤ h, S ≠ block i) :
    Crossing a h S := by
  induction h generalizing S with
  | zero =>
    have le := card_le_card sub
    rw [card_block] at le
    omega
  | succ h ih =>
    by_cases first : S ⊆ block h
    · apply lift_crossing
      rw [inter_eq_left.mpr first]
      exact ih first big (fun i le => nb i (by omega))
    have present : ∃ s, tip (h+1) s ∈ S := by
      obtain ⟨x,hx,xo⟩ := not_subset.mp first
      obtain ⟨s,rfl⟩ := (mem_next.mp (sub hx)).resolve_left xo
      exact ⟨s,hx⟩
    by_cases both : ∀ s, tip (h+1) s ∈ S
    · by_cases old : ∀ s, tip h s ∈ S
      · obtain ⟨low,sz⟩ := lower_nonblock sub nb both old
        exact lift_crossing (ih inter_subset_right sz low)
      · obtain ⟨s,no⟩ := not_forall.mp old
        exact cross_rail a both no
    · obtain ⟨s,y⟩ := present
      have no : tip (h+1) (!s) ∉ S := by
        intro z
        exact both (by intro t; cases s <;> cases t <;> assumption)
      exact cross_one a sub big y no

theorem crossing_gap (odd : #S % 2 = 1) (p : Crossing a h S) :
    ∃ M ∈ ensemble (graph h), mass (activity a h) M = peak a h ∧
      2 * #(inside M S) + 3 ≤ #S := by
  obtain ⟨x,hx,M,opt,e,he,⟨y,ye,ys⟩,out⟩ := p
  refine ⟨M,opt.feasible,opt.weight,?_⟩
  obtain ⟨sub,m⟩ := mem_ensemble.mp opt.feasible
  have fx : x ∉ covered (inside M S) :=
    free_iff.mp (fun f hf => opt.hole f (mem_inside.mp hf).1)
  have fy : y ∉ covered (inside M S) := by
    intro t
    obtain ⟨f,hf,yf⟩ := mem_biUnion.mp t
    have eq := m _ he _ (mem_inside.mp hf).1 _ ye yf
    exact out (eq.symm ▸ (mem_inside.mp hf).2)
  have ne : x ≠ y := by rintro rfl; exact opt.hole _ he ye
  have le : 1 < #(S \ covered (inside M S)) :=
    one_lt_card.mpr ⟨x,mem_sdiff.mpr ⟨hx,fx⟩,y,mem_sdiff.mpr ⟨ys,fy⟩,ne⟩
  have c := card_sdiff_add_card_eq_card (covered_inside (M := M) (S := S))
  rw [twice_inside m ((pairs _).subset sub)] at c
  omega

end DimerLimit.Ladder
