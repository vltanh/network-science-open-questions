module

public import LastCycles.Falling
public import LastCycles.Bonferroni

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {V : Type} [Fintype V] {n d l r t i I y : ℕ} {G J : Graph V}
  {x h : ℝ} {v w : V}
variable {L : List ℕ} {S : ℝ} {p : Fin l ↪ V}
open Filter Topology

variable {a : Fin r ↪ ℕ} {z : Fin r → ℕ} {m k j : ℕ} {T : Finset (Fin r)}

variable {u : Fin r}

def reps (a : Fin r ↪ ℕ) (z : Fin r → ℕ) (u : Fin r) (L : List ℕ) (j : ℕ) :=
  List.replicate (z u+j) (a u) ++ L

lemma slice_error (T : Finset (Fin r)) (z : Fin r → ℕ) (hg : Simple G)
    (hl : validList L) (hu : 3 ≤ a u) (h : a u ∉ L) (j : ℕ) :
    |slice (insert u T) a z L G -
      ∑ i ∈ range j, sieveCoeff (z u) i * slice T a z (reps a z u L i) G| ≤
        sieveBound (z u) j * slice T a z (reps a z u L j) G := by
  obtain ⟨m,hm⟩ := cycles_natural hg hu
  have hp := slice_nonneg T a z hg hl
  have he := mul_le_mul_of_nonneg_right (sieve_error m (z u) j) hp
  rw [← abs_of_nonneg hp,← abs_mul,abs_of_nonneg hp] at he
  simp only [slice_insert T a z L u hm,reps,slice_replicate _ _ _ _ _ hm h,← mul_assoc,
    ← sum_mul,← sub_mul]
  exact he

def sliceAvg (d n : ℕ) (T : Finset (Fin r)) (a : Fin r ↪ ℕ)
    (z : Fin r → ℕ) (L : List ℕ) :=
  run d (V:=Fin n) (slice T a z L) (d*n/2) emptyGraph

lemma sieve_avg (d n : ℕ) (T : Finset (Fin r)) (z : Fin r → ℕ)
    (hl : validList L) (hu : 3 ≤ a u) (h : a u ∉ L) (j : ℕ) :
    |sliceAvg d n (insert u T) a z L -
      ∑ i ∈ range j, sieveCoeff (z u) i * sliceAvg d n T a z (reps a z u L i)| ≤
        sieveBound (z u) j * sliceAvg d n T a z (reps a z u L j) := by
  have hh := run_upper (empty_valid d (univ : Finset (Fin n)))
    (f:=fun G => |slice (insert u T) a z L G -
      ∑ i ∈ range j, sieveCoeff (z u) i * slice T a z (reps a z u L i) G|)
    (g:=fun G => sieveBound (z u) j * slice T a z (reps a z u L j) G)
    (fun _ hg _ => slice_error T z hg.simple hl hu h j) (d*n/2)
  have hm := (run_abs d (d*n/2) (emptyGraph (V:=Fin n))
    (fun G => slice (insert u T) a z L G -
      ∑ i ∈ range j, sieveCoeff (z u) i * slice T a z (reps a z u L i) G)).trans hh
  simp only [run_sub,run_sum,run_scale] at hm
  exact hm

lemma signed_sum (x c : ℝ) (k : ℕ) :
    Tendsto (fun j => ∑ i ∈ range j, sieveCoeff k i * (x^(k+i)*c))
      atTop (𝓝 (exp (-x)*x^k/k.factorial*c)) := by
  have he := ((NormedSpace.expSeries_div_hasSum_exp (-x)).tendsto_sum_nat).mul_const
    (x^k/k.factorial*c)
  rw [← Real.exp_eq_exp_ℝ,← mul_assoc,← mul_div_assoc] at he
  refine he.congr' (Eventually.of_forall fun j => ?_)
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sieveCoeff,pow_add,neg_pow]
  ring

lemma vanishing_term (x c : ℝ) (k : ℕ) :
    Tendsto (fun j => sieveBound k j * (x^(k+j)*c)) atTop (𝓝 0) := by
  have he := (NormedSpace.expSeries_div_hasSum_exp x).summable.tendsto_atTop_zero.mul_const
    (x^k/k.factorial*c)
  rw [zero_mul] at he
  refine he.congr' (Eventually.of_forall fun j => ?_)
  simp only [sieveBound,pow_add]
  ring

lemma poisson_sieve {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ} {c x : ℝ}
    (hg : ∀ j, Tendsto (g j) atTop (𝓝 (x^(k+j)*c)))
    (he : ∀ n j, |f n - ∑ i ∈ range j, sieveCoeff k i * g i n| ≤ sieveBound k j * g j n) :
    Tendsto f atTop (𝓝 (exp (-x)*x^k/k.factorial*c)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp : 0 < ε/4 := by positivity
  obtain ⟨j,hj,hb⟩ := ((Metric.tendsto_nhds.mp (signed_sum x c k) _ hp).and
    ((vanishing_term x c k).eventually (gt_mem_nhds hp))).exists
  have hi : Tendsto (fun n => ∑ i ∈ range j, sieveCoeff k i * g i n) atTop
      (𝓝 (∑ i ∈ range j, sieveCoeff k i * (x^(k+i)*c))) :=
    tendsto_finsetSum _ (fun i _ => (hg i).const_mul _)
  have hh := (hg j).const_mul (sieveBound k j)
  filter_upwards [Metric.tendsto_nhds.mp hi _ hp,
    hh.eventually (gt_mem_nhds (show sieveBound k j * (x^(k+j)*c) < ε/2 by linarith))]
    with n hn hh
  have hx := he n j
  rw [← Real.dist_eq] at hx
  have ht := dist_triangle (f n) (∑ i ∈ range j, sieveCoeff k i * g i n)
    (exp (-x)*x^k/k.factorial*c)
  have hu := dist_triangle (∑ i ∈ range j, sieveCoeff k i * g i n)
    (∑ i ∈ range j, sieveCoeff k i * (x^(k+i)*c)) (exp (-x)*x^k/k.factorial*c)
  linarith

end LastCycles
