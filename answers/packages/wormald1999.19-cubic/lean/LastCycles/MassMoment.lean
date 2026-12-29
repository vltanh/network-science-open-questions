module

public import LastCycles.ConditionalMass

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

def level (z : Fin r → ℕ) := 1 + ∑ i, (z i:ℝ)

lemma level_pos (z : Fin r → ℕ) : 0 < level z := by unfold level; positivity

def lengths (a : Fin r ↪ ℕ) := univ.toList.map a

lemma lengths_valid (ha : ∀ i, 3 ≤ a i) : validList (lengths a) := by
  intro l hl
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
  exact ha i

lemma count_unique {y : Fin r → ℕ} (hz : countEvent a z G) (hy : countEvent a y G) :
    y = z := funext fun i => Nat.cast_injective (R:=ℝ) ((hy i).symm.trans (hz i))

lemma level_total (h : countEvent a z G) :
    level z ≤ totalSize G (lengths a) := by
  have hh (I : List (Fin r)) :
      1 + (I.map fun i => (z i:ℝ)).sum ≤ totalSize G (I.map a) := by
    induction I with
    | nil => simp [totalSize]
    | cons i I ih =>
      rw [List.map_cons,List.sum_cons,List.map_cons,total_cons,h i]
      linarith
  simpa only [sum_map_toList,level,lengths] using hh univ.toList

variable {U : Finset (Fin r → ℕ)} {s : ℕ}

lemma mass_product (G : Graph V) (a : Fin r ↪ ℕ) (s : ℕ) (U : Finset (Fin r → ℕ)) :
    ∑ z ∈ U, level z ^ s * indicator (countEvent a z) G ≤ totalSize G (lengths a) ^ s := by
  by_cases h : ∃ z ∈ U, countEvent a z G
  · obtain ⟨z,hz,he⟩ := h
    rw [sum_eq_single_of_mem z hz]
    · rw [indicator,ite_eq_left he,mul_one]
      exact pow_le_pow_left₀ (level_pos z).le (level_total he) _
    intro y _ hy
    rw [indicator,ite_eq_right (fun h => hy (count_unique he h)),mul_zero]
  rw [sum_eq_zero]
  · exact pow_nonneg (total_pos _ _).le _
  intro y hy
  rw [indicator,ite_eq_right (fun he => h ⟨y,hy,he⟩),mul_zero]

lemma mass_expectation (d n : ℕ) (a : Fin r ↪ ℕ) (s : ℕ) (U : Finset (Fin r → ℕ)) :
    ∑ z ∈ U, level z ^ s * countMass d n a z ≤ sizeMoment d n s (lengths a) := by
  have h := run_mono (fun G : Graph (Fin n) => mass_product G a s U) d (d*n/2) emptyGraph
  simp only [run_sum,run_scale] at h
  exact h

def controls (u : Filter ℕ) (p : ℕ → (Fin r → ℕ) → ℝ) (s : ℕ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in u, ∀ U : Finset (Fin r → ℕ), ∑ z ∈ U, level z ^ s * |p n z| ≤ C

lemma uniform_mass (hd : 2 ≤ d) (ha : ∀ i, 3 ≤ a i) (s : ℕ) :
    controls atTop (fun n => countMass d n a) s ∧
      controls (evenOrders d) (fun n => countMassRegular d n a) s := by
  obtain ⟨C,hC,hb⟩ := total_bound hd (lengths_valid ha) s
  constructor
  · refine ⟨C,hC,Eventually.of_forall fun n U => ?_⟩
    have hp (z : Fin r → ℕ) : 0 ≤ countMass d n a z := (prob_bounds _ _ _ _).1
    simp only [abs_of_nonneg (hp _)]
    exact (mass_expectation _ _ _ _ _).trans (hb n)
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [(finishLaw d hd).eventually (le_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))]
    with n hn
  intro U
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((mass_expectation d n a s U).trans (hb n)) (show (0:ℝ) ≤ 2 by norm_num))
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  obtain ⟨h,h'⟩ := reg_mass_bound hn a z
  rw [abs_of_nonneg h,mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left h' (pow_nonneg (level_pos z).le _)

end LastCycles
