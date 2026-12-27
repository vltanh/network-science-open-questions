module

public import DimerLimit.LadderBalancedDefs
public import DimerLimit.Ladder
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open Finset

namespace DimerLimit.Ladder

variable {H h k i x y : ℕ} {s t : Bool} {M N : Edges ℕ} {e S : Finset ℕ}

theorem stage_unique (hi : e ∈ stage i) (hk : e ∈ stage k) : i = k := by
  have bound {i k} (hi : e ∈ stage i) (hk : e ∈ stage k) : i ≤ k := by
    by_contra! lt
    exact stage_fresh hi ((stage_sub hk).trans (sub_block lt))
  exact le_antisymm (bound hi hk) (bound hk hi)

theorem act_stage (he : e ∈ stage i) (le : i ≤ H) : activity 2 H e = 2 ^ (H-i) := by
  induction H,le using Nat.le_induction with
  | base => rw [act_out _ (stage_fresh he),Nat.sub_self,pow_zero]
  | succ H le ih =>
    rw [activity,ite_eq_left ((stage_sub he).trans (sub_block (Nat.succ_le_succ le))),ih,
      Nat.succ_sub le,pow_succ,mul_comm]

theorem rung_value (lt : i < H) : balanced H (rung i) = 2 ^ (H-i) := by
  have mem : rung i ∈ (range H).image rung := mem_image.mpr ⟨i,mem_range.mpr lt,rfl⟩
  rw [balanced,ite_eq_left mem]
  push_cast
  rw [act_stage (rung_mem _) lt.le]

theorem rail_value (lt : i < H) (s : Bool) : balanced H (rail i s) = 2 ^ (H-i+1) := by
  have out : rail i s ∉ (range H).image rung := by
    intro h
    obtain ⟨j,_,eq⟩ := mem_image.mp h
    have jr : rail i s ∈ stage j := eq ▸ rung_mem j
    obtain rfl := stage_unique (rail_mem i s) jr
    exact rung_rail_ne i s eq
  rw [balanced,ite_eq_right out]
  push_cast
  rw [act_stage (rail_mem _ _) lt.le,pow_succ,mul_comm]

theorem balanced_pos (H : ℕ) (e : Finset ℕ) : 0 < balanced H e := by
  have a := act_pos (by norm_num : (0 : ℝ) < 2) H e
  unfold balanced
  push_cast
  split <;> positivity

noncomputable def factor (H i : ℕ) := (2 : ℝ) ^ (H-i+1)

noncomputable def scale (H i : ℕ) := ∏ j ∈ range i, factor H j

noncomputable def eps (H i : ℕ) := 1 / factor H i

noncomputable def wt (H i : ℕ) (M : Edges ℕ) := mass (balanced H) M / scale H i

theorem factor_pos (H i : ℕ) : 0 < factor H i := by unfold factor; positivity

theorem scale_pos (H i : ℕ) : 0 < scale H i := prod_pos fun j _ => factor_pos H j

theorem eps_pos (H i : ℕ) : 0 < eps H i := one_div_pos.mpr (factor_pos H i)

theorem factor_step (lt : i < H) : factor H i = 2 * factor H (i+1) := by
  have eq : H-i+1 = (H-(i+1)+1)+1 := by omega
  rw [factor,factor,eq,pow_succ,mul_comm]

theorem eps_step (lt : i < H) : eps H (i+1) = 2 * eps H i := by
  unfold eps
  rw [factor_step lt]
  have := factor_pos H (i+1)
  field_simp

theorem eps_small (lt : i < H) : eps H i ≤ 1/4 := by
  have f : (4 : ℝ) ≤ factor H i := by
    norm_num [factor]
    exact (show (4 : ℝ) = (2 : ℝ)^2 by norm_num).le.trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  unfold eps
  exact one_div_le_one_div_of_le (by norm_num) f

theorem scale_step (H i : ℕ) : scale H (i+1) = scale H i * factor H i :=
  prod_range_succ _ _

theorem wt_nonneg_all (H i : ℕ) (M : Edges ℕ) : 0 ≤ wt H i M :=
  div_nonneg (prod_nonneg fun e _ => (balanced_pos H e).le) (scale_pos H i).le

theorem wt_empty (H : ℕ) : wt H 0 ∅ = 1 := by simp [wt,scale,mass]

theorem wt_idle (H i : ℕ) (M : Edges ℕ) : wt H (i+1) M = eps H i * wt H i M := by
  rw [wt,wt,eps,scale_step]
  have := scale_pos H i
  have := factor_pos H i
  field_simp

theorem wt_rung (lt : i < H) (hm : M ∈ ensemble (graph i)) :
    wt H (i+1) (insert (rung i) M) = wt H i M / 2 := by
  rw [wt,wt,scale_step,mass,prod_insert (fresh_edge (rung_mem _) (mem_ensemble.mp hm).1),
    rung_value lt,mass,factor,pow_succ]
  have := scale_pos H i
  field_simp

theorem wt_rail (lt : i < H) (hm : M ∈ ensemble (graph i)) (s : Bool) :
    wt H (i+1) (insert (rail i s) M) = wt H i M := by
  rw [wt,wt,scale_step,mass,prod_insert (fresh_edge (rail_mem _ _) (mem_ensemble.mp hm).1),
    rail_value lt,mass,factor]
  have := scale_pos H i
  field_simp

theorem wt_double (lt : i+1 < H) (hm : M ∈ ensemble (graph i)) :
    wt H (i+2) (double (i+1) M) = wt H i M / 2 := by
  have n (s : Bool) := fresh_edge (rail_mem (i+1) s) (mem_ensemble.mp (keep hm)).1
  have f : rail (i+1) true ∉ insert (rail (i+1) false) M := by
    simp only [mem_insert]
    exact not_or.mpr ⟨rail_ne _ true,n true⟩
  rw [wt,wt,scale_step,scale_step,factor_step (by omega : i < H),mass,double,prod_insert f,
    prod_insert (n false),rail_value lt,rail_value lt,mass,factor]
  have := scale_pos H i
  field_simp

theorem insert_inj (he : e ∈ stage h) : Set.InjOn (fun M : Edges ℕ => insert e M) (ensemble (graph h)) := by
  intro M hm N hn eq
  have w := congrArg (prev h) eq
  rwa [prev_insert he,prev_insert he,prev_id hm,prev_id hn] at w

theorem prev_double (hm : M ∈ ensemble (graph i)) : prev (i+1) (double (i+1) M) = M := by
  rw [double,prev_insert (rail_mem _ _),prev_insert (rail_mem _ _),prev_id (keep hm)]

theorem double_inj (i : ℕ) : Set.InjOn (double (i+1)) (ensemble (graph i)) := by
  intro M hm N hn eq
  have w := congrArg (prev (i+1)) eq
  rwa [prev_double hm,prev_double hn] at w

theorem double_ok (hm : M ∈ ensemble (graph i)) :
    double (i+1) M ∈ ensemble (graph (i+2)) :=
  add_double (keep hm) (Nat.succ_pos i) (tip_free (mem_ensemble.mp hm).1)

end DimerLimit.Ladder
