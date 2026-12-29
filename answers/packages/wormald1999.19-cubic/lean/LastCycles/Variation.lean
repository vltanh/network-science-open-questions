module

public import LastCycles.MassMoment
public import LateClique.OutsideConditional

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

variable {U : Finset (Fin r → ℕ)} {s : ℕ} {C : ℝ}
variable {q : (Fin r → ℕ) → ℝ} {P : ℕ → (Fin r → ℕ) → ℝ}
variable {u : Filter ℕ}

lemma variation_nonneg (s : ℕ) (p q : (Fin r → ℕ) → ℝ) (z : Fin r → ℕ) :
    0 ≤ level z ^ s * |p z - q z| :=
  mul_nonneg (pow_nonneg (level_pos z).le _) (abs_nonneg _)

def cube (r m : ℕ) := Fintype.piFinset (fun _ : Fin r => range m)

lemma outside_level (h : z ∉ cube r m) : (m:ℝ) ≤ level z := by
  unfold cube at h
  rw [Fintype.mem_piFinset] at h
  obtain ⟨i,hi⟩ := not_forall.mp h
  have hh : (m:ℝ) ≤ z i := by exact_mod_cast le_of_not_gt (fun t => hi (mem_range.mpr t))
  exact hh.trans ((single_le_sum (f:=fun j => (z j:ℝ)) (fun _ _ => by positivity)
    (mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))

lemma variation_split (s m : ℕ) (U : Finset (Fin r → ℕ)) (p q : (Fin r → ℕ) → ℝ) :
    variation s U p q ≤
      variation s (cube r m) p q + variation s (U.filter fun z => z ∉ cube r m) p q := by
  simp only [variation]
  rw [← sum_filter_add_sum_filter_not U (fun z => z ∈ cube r m)]
  exact add_le_add (sum_le_sum_of_subset_of_nonneg (fun z h => (mem_filter.mp h).2)
    (fun z _ _ => variation_nonneg s p q z)) le_rfl

lemma variation_tail (m : ℕ) {p : (Fin r → ℕ) → ℝ} (h : ∀ z ∈ U, z ∉ cube r m)
    (hp : ∑ z ∈ U, level z ^ (s+1) * |p z| ≤ C)
    (hq : ∑ z ∈ U, level z ^ (s+1) * |q z| ≤ C) :
    m * variation s U p q ≤ 2*C := by
  rw [two_mul]
  refine le_trans ?_ (add_le_add hp hq)
  rw [variation,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun z hz => ?_
  change (m:ℝ) * (level z ^ s * _) ≤ _
  rw [← mul_add,pow_succ',mul_assoc]
  exact mul_le_mul (outside_level (h z hz)) (mul_le_mul_of_nonneg_left (abs_sub _ _)
    (pow_nonneg (level_pos z).le _)) (variation_nonneg s p q z) (level_pos z).le

lemma finite_variation (h : ∀ z, Tendsto (fun n => P n z) u (𝓝 (q z)))
    (s : ℕ) (U : Finset (Fin r → ℕ)) :
    Tendsto (fun n => variation s U (P n) q) u (𝓝 0) := by
  have ht (z : Fin r → ℕ) :=
    ((h z).sub_const (q z)).abs.const_mul (level z ^ s)
  have hh := tendsto_finsetSum U (fun z _ => ht z)
  simp only [sub_self,abs_zero,mul_zero,sum_const_zero] at hh
  exact hh

lemma variation_uniform [u.NeBot] (h : ∀ z, Tendsto (fun n => P n z) u (𝓝 (q z)))
    (hc : controls u P (s+1)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in u, ∀ U, variation s U (P n) q ≤ ε := by
  obtain ⟨C,hC,hb⟩ := hc
  have hq (U : Finset (Fin r → ℕ)) : ∑ z ∈ U, level z ^ (s+1) * |q z| ≤ C :=
    le_of_tendsto (tendsto_finsetSum U (fun z _ => (h z).abs.const_mul _))
      (hb.mono fun _ ha => ha U)
  obtain ⟨m,hm⟩ := exists_nat_gt (4*C/ε)
  have hm' := (div_lt_iff₀ hε).mp hm
  filter_upwards [hb,(finite_variation h s (cube r m)).eventually
    (ge_mem_nhds (show 0 < ε/2 by positivity))] with n hn hh
  intro U
  refine (variation_split _ m _ _ _).trans ?_
  have ht := variation_tail m (fun _ hz => (mem_filter.mp hz).2) (hn (U.filter
    fun z => z ∉ cube r m)) (hq _)
  have ho : (0:ℝ) < m := lt_trans (by positivity) hm
  have hs : variation s (U.filter fun z => z ∉ cube r m) (P n) q ≤ ε / 2 :=
    le_of_mul_le_mul_left (by linarith) ho
  linarith

/-- Joint convergence in polynomially weighted variation, including regularity conditioning. See `thm:variation`. -/
theorem poissonLaw (d : ℕ) (hd : 2 ≤ d) :
    ∃ μ : ℕ → ℝ,
      (∀ l : ℕ, 3 ≤ l → 0 < μ l ∧ ∀ R : Profile (Fin l), flow d R →
        Filter.Tendsto (cycleRate l R) Filter.atTop (nhds (μ l))) ∧
      ∀ (r : ℕ) (a : Fin r ↪ ℕ), (∀ i, 3 ≤ a i) → ∀ s : ℕ, ∀ ε : ℝ, 0 < ε →
        (∀ᶠ n in Filter.atTop, ∀ T, variation s T (countMass d n a) (independent μ a) ≤ ε) ∧
        (∀ᶠ n in evenOrders d, ∀ T,
          variation s T (countMassRegular d n a) (independent μ a) ≤ ε) := by
  refine ⟨intensity d,fun _ h => ⟨intensity_pos hd h,intensity_limit hd h⟩,?_⟩
  intro r a ha s ε hε
  have : (evenOrders d).NeBot := evenOrders_nontrivial d
  obtain ⟨h,h'⟩ := uniform_mass hd ha (s+1)
  exact ⟨variation_uniform (count_limit hd ha) h hε,
    variation_uniform (regular_count_limit hd ha) h' hε⟩

end LastCycles
