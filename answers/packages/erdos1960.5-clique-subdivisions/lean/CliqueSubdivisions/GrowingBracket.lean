module

public import CliqueSubdivisions.GrowingObserve
public import CliqueSubdivisions.GrowingPivotDefs

@[expose] public section

namespace CliqueSubdivisions.GrowingPivot.Bracket

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Pivot Forest Histogram

variable {n D : ℕ} {α β γ ε : ℝ}

lemma left_event (h : Bounds D α) (hε : 0 < ε) :
    ∀ᶠ n in atTop, 1-4*ε ≤ prob uniformOrder (observe (n := n) D (start D α n)
      (early D (targets α n) 1 (start D α n))) := by
  filter_upwards [profile_bound h.early hε,lower_good h hε,
    (count_rare h.early h.degree h.small_degree).eventually_le_const hε,
    h.early.deviation hε] with n hx hl hh he
  have hr := complement_bound (weights_nonneg D (-α) n) (weights_sum _ _ _)
    (Box D (start D α n)) (lower D (targets α n)) (fun S => ¬ hubs D 1 S)
  simp only [not_not] at hr
  have hu := prefix_bound D (-α) (start D α n)
    (early (n := n) D (targets α n) 1 (start D α n))
  unfold early at hu ⊢
  unfold start at hu hr ⊢
  linarith only [hr,hu,hx,hl,hh,he]

lemma right_event (h : Bounds D α) (hε : 0 < ε) :
    ∀ᶠ n in atTop, 1-4*ε ≤ prob uniformOrder (observe (n := n) D (finish D α n)
      (late D (targets α n) (finish D α n))) := by
  have hd : 4 ≤ D+1 := h.degree.trans (Nat.le_succ _)
  filter_upwards [profile_bound h.late hε,
    (count_rare h.late hd h.cap).eventually_le_const hε,
    (late_good h).eventually_const_le (sub_lt_self 1 hε),h.late.deviation hε] with n hx hl hh he
  have hr := complement_bound (weights_nonneg D (3*α/2) n) (weights_sum _ _ _)
    (Box D (finish D α n)) (fun S => ¬ hubs (D+1) 1 S) (hubs D (targets α n))
  simp only [not_not,prob_not (weights_sum _ _ _) (hubs D (targets α n))] at hr
  have hu := prefix_bound D (3*α/2) (finish D α n)
    (late (n := n) D (targets α n) (finish D α n))
  unfold late at hu ⊢
  unfold finish at hu hr ⊢
  linarith only [hr,hu,hx,hl,hh,he]

/-- A common pair of prefix observations covers every demand in the window. -/
lemma all_demands {B k : ℕ} {a c : ℝ} {π : Ordering n} (hn : 0 < n)
    (ha : 0 < a) (hc : 0 < c) (hw : Wide n D B k a c)
    (he : observe D a (early D B 1 a) π) (hl : observe D c (late D B c) π) :
    coveredAll D B k (a/2) (2*c) (budget a c) π := by
  obtain ⟨i,hi,hx,he',h₀⟩ := he
  obtain ⟨j,hj,hy,hh,h₁⟩ := hl
  intro b hb hB
  exact bracket hn ha hc hw
    ⟨i,hi,hx,he',fun h => h₀ (Nat.le_trans hb h)⟩ ⟨j,hj,hy,hh,hB.trans h₁⟩

theorem covered_limit {D : ℕ} {α : ℝ} (h : Bounds D α) :
    Tendsto (fun n => prob uniformOrder (coveredAll (n := n) D (targets α n)
      (effort D (targets α n)) (start D α n / 2) (2 * finish D α n)
      (budget (start D α n) (finish D α n)))) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro z hz
    let ε := (1-z)/10
    have hε : 0 < ε := by unfold ε;linarith only [hz]
    filter_upwards [eventually_gt_atTop 0,wide h,left_event h hε,right_event h hε]
      with n hn hw hx hy
    have ha : 0 < start D α n := location_pos hn _ _
    have hc : 0 < finish D α n := location_pos hn _ _
    have ht := prob_add
      (A := observe (n := n) D (start D α n) (early D (targets α n) 1 (start D α n)))
      (B := coveredAll D (targets α n) (effort D (targets α n)) (start D α n / 2)
        (2 * finish D α n) (budget (start D α n) (finish D α n)))
      (C := fun π => ¬ observe D (finish D α n) (late D (targets α n) (finish D α n)) π)
      uniform_nonneg (fun _ he hm hl => hm (all_demands hn ha hc hw he hl))
    rw [prob_not (uniform_sum _)] at ht
    have hs : z < 1-8*ε := by unfold ε;linarith only [hz]
    linarith only [ht,hx,hy,hs]
  intro z hz
  exact Eventually.of_forall fun _ => (prob_one uniform_nonneg (uniform_sum _) _).trans_lt hz


end

end CliqueSubdivisions.GrowingPivot.Bracket
