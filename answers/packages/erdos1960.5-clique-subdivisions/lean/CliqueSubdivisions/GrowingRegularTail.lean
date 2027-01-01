module

public import CliqueSubdivisions.GrowingBracket
public import CliqueSubdivisions.GrowingScaleStep
public import CliqueSubdivisions.BareRegular

@[expose] public section

namespace CliqueSubdivisions.GrowingPivot.Bracket.Window

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Bare Pivot Forest Histogram

variable {n D d : ℕ} {α β γ δ ε z : ℝ}

private def select (d : ℕ) (i : Fin n) : ℝ := if d ≤ i.val+4 then 1 else 0

private lemma select_nonneg (d : ℕ) (i : Fin n) : 0 ≤ select d i := by
  unfold select
  split <;> norm_num

private lemma supply_dot (hd : 4 ≤ d) (S : EdgeSet n) :
    (supply (host S) d:ℝ) = ∑ i : Fin n, select d i * coreCounts S i.val := by
  let A := core (host S)
  let a (v : Fin n) := (nbr (host S) A v).card
  symm
  calc
    _ = ∑ i : Fin n, ∑ v ∈ A, if a v = i.val+4 then select d i else 0 := by
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      rfl
    _ = _ := by
      rw [sum_comm,supply,card_filter,Nat.cast_sum]
      refine sum_congr rfl fun v _ => ?_
      have ha : a v ≤ n := by simpa [a] using card_le_univ (nbr (host S) A v)
      change _ = ((if d ≤ a v then 1 else 0 : ℕ):ℝ)
      by_cases h : 4 ≤ a v
      · let j : Fin n := ⟨a v - 4,by omega⟩
        have hj : a v = j.val+4 := by unfold j; simp only; omega
        rw [sum_eq_single j]
        · rw [ite_eq_left hj,select,← hj]
          split <;> norm_num
        · intro i _ hi
          exact ite_eq_right fun h' => hi (Fin.ext (by omega))
        · simp
      · rw [ite_eq_right (show ¬ d ≤ a v by omega),Nat.cast_zero]
        exact sum_eq_zero fun i _ => ite_eq_right (by omega)

private lemma mean_supply (hd : 4 ≤ d) (n : ℕ) (hz : 0 < z) (hs : z ≤ 1/2) :
    (∑ i : Fin n, select d i * degreeRates n z i.val) ≤ (n:ℝ)*z^d*2 := by
  let f (i : ℕ) := (if d ≤ i+4 then 1 else 0 : ℝ) * degreeRates n z i
  have hf (i : ℕ) : 0 ≤ f i := by unfold f;split <;> simp [degree_nonneg n hz i]
  have hg : HasSum (fun j : ℕ => (1/2:ℝ)^j) 2 := by
    convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) using 1
    norm_num
  change (∑ i : Fin n, f i.val) ≤ _
  rw [Fin.sum_univ_eq_sum_range f]
  refine (sum_le_sum_of_subset_of_nonneg
    (range_mono (show n ≤ d-4+n by omega)) (fun i _ _ => hf i)).trans ?_
  have h₀ : ∑ i ∈ range (d-4), f i = 0 := by
    refine sum_eq_zero fun i hi => ?_
    unfold f
    rw [ite_eq_right (by have := mem_range.mp hi; omega),zero_mul]
  rw [sum_range_add,h₀,zero_add]
  refine (sum_le_sum (g := fun i => n*z^d * (1/2:ℝ)^i) ?_).trans ?_
  · intro i _
    have h : degreeRates n z (d-4+i) ≤ n*z^4*z^(d-4+i) :=
      exact_bound n hz ⟨_,Nat.lt_succ_self _⟩
    rw [mul_assoc,← pow_add,show 4+(d-4+i) = d+i by omega,pow_add,← mul_assoc] at h
    unfold f
    rw [ite_eq_left (by omega),one_mul]
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le hs _) (by positivity))
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    ((hg.summable.sum_le_tsum _ fun _ _ => by positivity).trans_eq hg.tsum_eq) (by positivity)

private lemma prefix_event {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (hs : Summable a)
    (F : Finset (Fin n → ℕ)) :
    HasSum (fun y => if truncate n y ∈ F then poissonSequence a y else 0)
      (∑ x ∈ F, poissonVector (fun i : Fin n => a i.val) x) := by
  have h := hasSum_sum (s:=F) fun x _ => sequence_prefix ha hs n x
  apply h.congr_fun
  intro y
  simp

/-- A first-moment bound for all core vertices of degree at least d. -/
lemma supply_bound (hd : 4 ≤ d) (hz : 0 < z) (hs : z ≤ 1/2)
    (w : EdgeSet n → ℝ) {t : ℝ} (ht : 0 < t) :
    prob w (fun S => t < supply (host S) d) ≤ (n:ℝ)*z^d*2/t +
      2 * variation (graphMass w) (poissonSequence (degreeRates n z)) := by
  let a (i : Fin n) := degreeRates n z i.val
  let T (x : Fin n → ℕ) := ∑ i, select d i * (x i:ℝ)
  let obs (S : EdgeSet n) := truncate n (coreCounts S)
  let F := (univ.image obs).filter fun x => t < T x
  have ha : ∀ i, 0 ≤ a i := fun i => degree_nonneg n hz _
  have he : (fun S : EdgeSet n => t < supply (host S) d) =
      (fun S => truncate n (coreCounts S) ∈ F) := by
    funext S
    change _ = (obs S ∈ F)
    have h : obs S ∈ univ.image obs := mem_image_of_mem _ (mem_univ S)
    simp only [F,mem_filter,h,true_and,supply_dot hd]
    rfl
  have hsum : Summable (degreeRates n z) := degree_summable n z
  have hp := Marginal.event_bound w (fun y => truncate n y ∈ F)
    (sequence_sum (degree_nonneg n hz) hsum).summable
    ((prefix_event (degree_nonneg n hz) hsum F).congr_fun (fun y => by
      by_cases h : truncate n y ∈ F <;> simp [h]))
  have hm := (vector_moments a (select d)).1
  have h₁ : (∑ x ∈ F, poissonVector a x) ≤ (n:ℝ)*z^d*2/t := by
    rw [le_div_iff₀ ht]
    calc
      _ ≤ ∑ x ∈ F, poissonVector a x * T x := by
        rw [sum_mul]
        exact sum_le_sum fun x hx =>
          mul_le_mul_of_nonneg_left (mem_filter.mp hx).2.le (vector_nonneg ha x)
      _ ≤ ∑ i, select d i * a i := by
        refine le_trans ?_ hm.tsum_eq.le
        exact hm.summable.sum_le_tsum F fun x _ => mul_nonneg (vector_nonneg ha x)
          (sum_nonneg fun i _ => mul_nonneg (select_nonneg d i) (Nat.cast_nonneg _))
      _ ≤ _ := mean_supply hd n hz hs
  rw [he]
  exact (sub_le_iff_le_add'.mp (abs_le.mp hp).2).trans (add_le_add_left h₁ _)

/-- Polynomial upper cutoff for a degree supply at an independent saddle. -/
lemma count_upper (h : Admissible D γ) (hd : 4 ≤ d) (ht : exponent D γ d < β) :
    Tendsto (fun n => prob (weights D γ n)
      (fun S => (n:ℝ)^β < supply (host S) d)) atTop (𝓝 0) := by
  have hv := Growth.histogram_limit (saddle D γ) (eventually_pos D γ) h.zero h.fast
  have hu := ((pow_vanish (sub_neg.mpr ht)).mul_const 2).add (hv.const_mul 2)
  rw [zero_mul,mul_zero,add_zero] at hu
  refine squeeze_zero' (Eventually.of_forall fun n => prob_nonneg (weights_nonneg _ _ _) _) ?_ hu
  filter_upwards [eventually_gt_atTop 0,h.zero.eventually_le_const
    (show (0:ℝ) < 1/2 by norm_num)] with n hn hz
  have hp : 0 < (n:ℝ) := by positivity
  have hb := supply_bound hd (saddle_pos hn D γ) hz (weights D γ n)
    (Real.rpow_pos_of_pos hp β)
  rw [power_eq hn,mul_div_right_comm,← Real.rpow_sub hp] at hb
  exact hb

end

end CliqueSubdivisions.GrowingPivot.Bracket.Window
