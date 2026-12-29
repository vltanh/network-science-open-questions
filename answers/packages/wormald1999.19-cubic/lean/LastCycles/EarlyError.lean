module

public import LastCycles.WeightedTravel

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {A V : Type} [Fintype A] [Fintype V]
  {d n k M i t : ℕ} {x h S : ℝ}
  {E H : Finset (A × A)} {q : A → ℕ} {f : A ↪ V} {G J : Graph V}
  {a b : A} {u v : V} {e : A × A} {R : Profile A}
variable {m η c C : ℝ}

open Filter Topology

def base (k n : ℕ) := n/k+1

def duration (d k n : ℕ) := d*n/2-base k n

structure Horizon (d k : ℕ) (S : ℝ) : Prop where
  degree : 1 ≤ d
  pos : 0 ≤ S
  scale : 1 ≤ k
  mass : 80 ≤ k * poisson d S

lemma horizon_exists (hd : 1 ≤ d) (hs : 0 ≤ S) : ∃ k, Horizon d k S := by
  obtain ⟨k,hk⟩ := exists_nat_gt (80 / poisson d S)
  have he := (div_lt_iff₀ (poisson_pos hd hs)).mp hk
  refine ⟨k,hd,hs,?_,he.le⟩
  by_contra! h
  rw [show k = 0 by omega,Nat.cast_zero,zero_mul] at he
  norm_num at he

lemma scale_horizon (hk : 1 ≤ k) (n : ℕ) : n ≤ k * base k n := by
  rw [mul_comm]; exact (Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hk).le

lemma base_grows (hk : 1 ≤ k) : Tendsto (base k) atTop atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [eventually_ge_atTop (a*k)] with n hn
  exact (Nat.le_div_iff_mul_le hk).mpr hn |>.trans (Nat.le_succ _)

lemma Horizon.threshold (hh : Horizon d k S) (hn : k ≤ n) :
    40*(base k n:ℝ) ≤ n*poisson d S := by
  have hx : 1 ≤ (↑(n/k):ℝ) := by
    exact_mod_cast (Nat.le_div_iff_mul_le hh.scale).mpr (by simpa)
  have hf := mul_le_mul_of_nonneg_left hh.mass (Nat.cast_nonneg (n/k))
  have he := mul_le_mul_of_nonneg_right
    (show (↑(n/k):ℝ)*k ≤ n by exact_mod_cast Nat.div_mul_le_self n k)
    (poisson_nonneg d hh.pos)
  rw [base,Nat.cast_add,Nat.cast_one]
  linarith

lemma Horizon.time (hh : Horizon d k S) (hn : k ≤ n) :
    duration d k n + base k n = d*n/2 := by
  have hm : 40*base k n ≤ n := by
    exact_mod_cast (hh.threshold hn).trans (mul_le_of_le_one_right
      (Nat.cast_nonneg _) (poisson_le _ hh.pos))
  have := Nat.le_mul_of_pos_left n hh.degree
  exact Nat.sub_add_cancel (by omega)

lemma Horizon.stage (hh : Horizon d k S) (hn : k ≤ n)
    (hm : 100*d^2 ≤ base k n) :
    Stage d (base k n + duration d k n) (emptyGraph : Graph (Fin n)) :=
  starting_stage (Fin n) hh.degree hm (by rw [Fintype.card_fin,hh.time hn])

lemma Horizon.floor (hh : Horizon d k S) (hn : k ≤ n)
    (hm : 100*d^2 ≤ base k n) :
    track d early (duration d k n) (emptyGraph : Graph (Fin n)) S ≤
      exp (-(base k n:ℝ)) := by
  have ht := rapidExposure (V:=Fin n) d (base k n) (duration d k n)
    hh.degree hm (by rw [Fintype.card_fin,hh.time hn]) S (1/2) hh.pos (by norm_num) le_rfl
  rw [Fintype.card_fin] at ht
  refine ht.trans ?_
  rw [Real.exp_le_exp]
  linarith [hh.threshold hn,show (1:ℝ) ≤ base k n by exact_mod_cast (Nat.le_add_left 1 (n/k))]

lemma poly_early (hk : 1 ≤ k) (n a : ℕ) :
    (n:ℝ)^a * exp (-(base k n:ℝ)) ≤
      ((k:ℝ)^a * (a+1).factorial) / (base k n) := by
  have hb : 0 < (base k n:ℝ) := by unfold base; positivity
  have hf : 0 < ((a+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have he := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp _ hb.le (a+1))
  have hn : (n:ℝ) ≤ k * (base k n:ℝ) := by exact_mod_cast scale_horizon hk n
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) hb]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hn a) hb.le).trans ?_
  rw [mul_pow]
  rw [pow_succ] at he
  linarith [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (k:ℝ)^a)]

lemma Horizon.early_vanishes (hh : Horizon d k S) (a : ℕ) (C : ℝ) :
    Tendsto (fun n : ℕ => C * (n:ℝ)^a *
      track d early (duration d k n) (emptyGraph : Graph (Fin n)) S) atTop (𝓝 0) := by
  have hb : Tendsto (fun n => (base k n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (base_grows hh.scale)
  have hs := hb.const_div_atTop ((k:ℝ)^a * (a+1).factorial)
  simp_rw [mul_assoc C]
  suffices ht : Tendsto (fun n : ℕ => (n:ℝ)^a *
      track d early (duration d k n) (emptyGraph : Graph (Fin n)) S) atTop (𝓝 0) by
    simpa using ht.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs ?_ ?_
  · exact .of_forall fun n => mul_nonneg (by positivity)
      (track_nonneg _ _ _ _ fun _ _ => by unfold early; split <;> norm_num)
  filter_upwards [eventually_ge_atTop k,(base_grows hh.scale).eventually_ge_atTop
    (100*d^2)] with n hn hm
  exact (mul_le_mul_of_nonneg_left (hh.floor hn hm) (by positivity)).trans
    (poly_early hh.scale n a)

end LastCycles
