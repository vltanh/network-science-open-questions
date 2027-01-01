module

public import CliqueSubdivisions.GrowingRegularPowers

@[expose] public section

namespace CliqueSubdivisions.GrowingPivot.Bracket.Window

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Bare Pivot Forest Histogram

variable {n D d : ℕ} {α β γ δ ε z : ℝ}

/-- Constraints checked at the last observation. -/
def Upper (D : ℕ) (α : ℝ) (S : EdgeSet n) : Prop :=
  ¬ hubs (D+1) 1 S ∧
    (supply (host S) D:ℝ) ≤ (n:ℝ)^(7*α/4) ∧
    (supply (host S) 4:ℝ) ≤ (n:ℝ)^fourth D α

lemma Upper.subset {S T : EdgeSet n} (h : Upper D α T) (hs : S ⊆ T) : Upper D α S :=
  ⟨fun h' => h.1 (hubs_mono _ _ hs h'),
    (Nat.cast_le.mpr (supply_mono (host_mono hs) _)).trans h.2.1,
    (Nat.cast_le.mpr (supply_mono (host_mono hs) _)).trans h.2.2⟩

private lemma vertex (hd : d ≤ D) :
    (d-2)*(d+1) ≤ 4*(d-2) + D^2*(if 4 ≤ d then 1 else 0) ∧
    d-2 ≤ (if 3 ≤ d then 1 else 0) + D^2*(if 4 ≤ d then 1 else 0) := by
  by_cases h : 4 ≤ d
  · have h₁ : (d-2)*(d+1) ≤ d^2 := by
      have ht : d-2+2 = d := by omega
      nlinarith only [congrArg (· * (d+1)) ht, ht, h]
    have h₂ := Nat.pow_le_pow_left hd 2
    have h₃ := Nat.le_self_pow (by decide : 2 ≠ 0) d
    rw [ite_eq_left h,mul_one]
    omega
  have : d < 4 := by omega
  interval_cases d <;> norm_num

lemma core_bounds {S : EdgeSet n} (hm : ¬ hubs (D+1) 1 S) :
    (coreCost S:ℝ) ≤ 4*coreSurplus S+(D:ℝ)^2*supply (host S) 4 ∧
    (coreSurplus S:ℝ) ≤ supply (host S) 3+(D:ℝ)^2*supply (host S) 4 := by
  have hv (v : Fin n) (h : v ∈ core (host S)) :
      (nbr (host S) (core (host S)) v).card ≤ D := by
    by_contra! he
    exact hm (card_pos.mpr ⟨v,mem_filter.mpr ⟨h,he⟩⟩)
  have h₁ : coreCost S ≤ 4*coreSurplus S+D^2*supply (host S) 4 := by
    rw [coreCost,coreSurplus,supply,card_filter,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun v h => (vertex (hv v h)).1
  have h₂ : coreSurplus S ≤ supply (host S) 3+D^2*supply (host S) 4 := by
    rw [coreSurplus,supply,supply,card_filter,card_filter,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun v h => (vertex (hv v h)).2
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

lemma regular {S : EdgeSet n} (hδ : 0 < δ) (hδ' : δ ≤ 1/16)
    (hr : Room n D α δ z) (hu : Upper D α S) (hs : AtScale z (δ/200) S) :
    Regular z (δ/100) S := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hs
  obtain ⟨hc,hv⟩ := core_bounds hu.1
  have hq := (mul_le_mul_of_nonneg_left hu.2.2 (sq_nonneg _)).trans hr.cost
  have hp := hr.positive
  have ht := mul_pos hδ hp
  have hz : 0 < z := by
    by_contra! he
    exact hp.not_ge (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n)
      (Odd.pow_nonpos (by decide : Odd 3) he))
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact le_trans (div_le_div_of_nonneg_right (by linarith only [ht]) hz.le) h₁
  · exact h₂.trans (div_le_div_of_nonneg_right (by linarith only [ht]) hz.le)
  · linarith only [h₃,hv,hq]
  · linarith only [h₄,hc,hq,ht]
  · linarith only [h₄,hp,mul_le_mul_of_nonneg_right hδ' hp.le]
  · intro hh
    obtain ⟨v,hv⟩ := card_pos.mp hh
    obtain ⟨hv,he⟩ := mem_filter.mp hv
    exact hu.1 (card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,(Nat.succ_le_succ hr.rank).trans he⟩⟩)

/-- Regularity and the supplies needed at one step of the bracket. -/
def Good (D : ℕ) (α δ z : ℝ) (S : EdgeSet n) : Prop :=
  Regular z (δ/100) S ∧ ¬ hubs (D+1) 1 S ∧
    supply (host S) D ≤ roots n z δ ∧ targets α n ≤ roots n z δ ∧
    targets α n ≤ supply (host S) (D-1)

lemma good {S : EdgeSet n} (hδ : 0 < δ) (hδ' : δ ≤ 1/16) (hr : Room n D α δ z)
    (hl : lower D (targets α n) S) (hu : Upper D α S) (hs : AtScale z (δ/200) S) :
    Good D α δ z S := by
  have h := regular hδ hδ' hr hu hs
  refine ⟨h,hu.1,Nat.le_floor (hu.2.1.trans hr.upper),hr.cutoff,?_⟩
  rcases hl with he|he
  · subst D
    change targets α n ≤ supply (host S) 3
    apply Nat.cast_le (α := ℝ) |>.mp
    exact hr.size.trans (le_trans
      (by linarith only [mul_le_mul_of_nonneg_right hδ' hr.positive.le,hr.positive]) h.heavy)
  exact (by omega : targets α n ≤ 2*targets α n).trans he

def Left (D : ℕ) (α : ℝ) (π : Ordering n) : Prop :=
  observe D (location D (leftShift D α) n) (lower D (targets α n)) π

def Right (D : ℕ) (α : ℝ) (π : Ordering n) : Prop :=
  observe D (location D (rightShift α) n) (Upper D α) π

def Scale (D : ℕ) (α δ : ℝ) (π : Ordering n) : Prop :=
  ∀ m ∈ steps n D (start D α n) (finish D α n),
    AtScale (stepZ n (m.val+1)) (δ/200) (reveal π (m.val+1))

def All (D : ℕ) (α δ : ℝ) (π : Ordering n) : Prop :=
  ∀ m ∈ steps n D (start D α n) (finish D α n),
    Good D α δ (stepZ n (m.val+1)) (reveal π (m.val+1))

lemma simultaneous (h : Bounds D α) (hδ : 0 < δ) (hδ' : δ ≤ 1/16)
    (hα : α*32*(D:ℝ) ≤ (D-3)*δ) :
    ∀ᶠ n in atTop, ∀ π : Ordering n, Left D α π → Right D α π →
      Scale D α δ π → All D α δ π := by
  filter_upwards [eventually_gt_atTop 0,location_gap h,room h hδ hδ' hα]
    with n hn hl hr
  rintro π ⟨i,hi,he⟩ ⟨j,hj,hu⟩ hs m hm
  obtain ⟨ha,hb⟩ := (mem_filter.mp hm).2
  have hi' : i ≤ m.val+1 := by
    apply Nat.cast_le (α := ℝ) |>.mp
    apply (rescaled_strict hn D).le_iff_le.mp
    linarith only [(abs_lt.mp hi).2,hl.1,ha,location_pos hn D (leftShift D α)]
  have hj' : m.val+1 ≤ j := by
    apply Nat.cast_le (α := ℝ) |>.mp
    apply (rescaled_strict hn D).le_iff_le.mp
    linarith only [(abs_lt.mp hj).1,hl.2,hb]
  have he' : lower D (targets α n) (reveal π (m.val+1)) :=
    he.imp_right (hubs_mono _ _ (reveal_mono π hi'))
  have hu' := hu.subset (reveal_mono π hj')
  exact good hδ hδ' (hr _ (stepZ_range hn hm).1.le) he' hu' (hs m hm)

end

end CliqueSubdivisions.GrowingPivot.Bracket.Window
