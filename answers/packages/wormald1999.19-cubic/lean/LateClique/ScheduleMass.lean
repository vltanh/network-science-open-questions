module

public import LateClique.ScheduleAtoms
public import LateClique.TailLaw

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {k d j i r : ℕ} {E U : EdgeSet k} {σ : Schedule k}

open Filter

def scheduleAtom (σ τ : Schedule k) : ℝ := if τ = σ then 1 else 0

lemma scheduleAtom_nonneg (σ τ : Schedule k) : 0 ≤ scheduleAtom σ τ := by
  unfold scheduleAtom
  split <;> norm_num

lemma schedule_atoms (E U : EdgeSet k) (j : ℕ) (f : Schedule k → ℝ) :
    HasSum (fun σ => scheduleMean E U j (scheduleAtom σ) * f σ)
      (scheduleMean E U j f) := by
  apply (schedule_sum E U j (fun σ τ => f σ * scheduleAtom σ τ) f ?_).congr_fun
  · intro σ
    rw [schedule_scale,mul_comm]
  intro τ
  apply (hasSum_ite_eq' τ (f τ)).congr_fun
  intro σ
  by_cases h : τ = σ <;> simp [scheduleAtom,h]

lemma schedule_atom_pos (he : Target d E) (hu : U ⊆ E) (σ : Schedule k) (j : ℕ) :
    0 < scheduleMean E U j (scheduleAtom σ) ↔ admissible U j σ := by
  rw [schedule_hit he hu j (scheduleAtom_nonneg σ)]
  have h (τ : Schedule k) : 0 < scheduleAtom σ τ ↔ τ = σ := by
    by_cases h : τ = σ <;> simp [scheduleAtom,h]
  simp [h]

lemma schedule_vanish (he : Target d E) (hu : U ⊆ E) (σ : Schedule k)
    (hj : j < firstRank σ) : scheduleMean E U j (scheduleAtom σ) = 0 := by
  apply le_antisymm _ (schedule_nonneg he hu j (scheduleAtom_nonneg σ))
  apply not_lt.mp
  rw [schedule_atom_pos he hu]
  exact fun h => hj.not_ge (admissible_rank h)

/-- Once the observation horizon exceeds the first rank, extension can occur
only through exterior steps. The rising factorial cancels their cost exactly. -/
lemma schedule_stable (hk : 1 ≤ k) (hd : 1 ≤ d) (he : Target d E)
    (σ : Schedule k) (hj : firstRank σ ≤ j) :
    rising 0 j k * scheduleMean E E j (scheduleAtom σ) =
      rising 0 (firstRank σ) k * scheduleMean E E (firstRank σ) (scheduleAtom σ) := by
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    have hz (p : Fin k × Fin k) :
        scheduleMean E (E.erase p) (j+1) (scheduleAtom σ ∘ stamp (j+1) p) = 0 := by
      have heq : scheduleAtom σ ∘ stamp (j+1) p = fun _ => (0:ℝ) * 1 := by
        funext τ
        have hne : stamp (j+1) p τ ≠ σ := by
          intro heq
          rw [← heq] at hj
          exact (Nat.not_succ_le_self j) hj
        simp [scheduleAtom,hne]
      rw [heq,schedule_scale,zero_mul]
    rw [schedule_step E E (j+1) _ (by omega),sum_eq_zero (fun p _ => hz p),add_zero,
      ← mul_div_assoc,← mul_assoc,rising_top hk hd he (by omega),Nat.add_sub_cancel,
      mul_right_comm,mul_div_cancel_right₀ _ (pair_pos (by omega) E E).ne',ih]

lemma schedule_partial (hk : 1 ≤ k) (hd : 1 ≤ d) (he : Target d E)
    (j : ℕ) (f : Schedule k → ℝ) :
    HasSum (fun σ => if firstRank σ ≤ j then scheduleProb E σ * f σ else 0)
      (rising 0 j k * scheduleMean E E j f / normalizer E) := by
  apply (((schedule_atoms E E j f).mul_left _).div_const _).congr_fun
  intro σ
  rw [← mul_assoc]
  split
  · rename_i h
    rw [schedule_stable hk hd he _ h,← div_mul_eq_mul_div]
    rfl
  rename_i h
  rw [schedule_vanish he (Subset.refl _) _ (lt_of_not_ge h),mul_zero,zero_mul,zero_div]

lemma schedule_cdf (hk : 1 ≤ k) (hd : 1 ≤ d) (he : Target d E) (j : ℕ) :
    HasSum (fun σ => if firstRank σ ≤ j then scheduleProb E σ else 0)
      (scaled E j / normalizer E) := by
  simpa only [mul_one,schedule_one,scaled] using schedule_partial hk hd he j (fun _ => 1)

lemma scaled_bdd (hk : 1 ≤ k) (hd : 3 ≤ d) (he : Target d E) :
    BddAbove (Set.range (scaled E)) := by
  obtain ⟨L,_,_,h,_⟩ := tailLaw hk hd E he
  refine ⟨2^k * L, ?_⟩
  rintro _ ⟨j,rfl⟩
  exact ((scaled_strict hk (by omega) he).monotone (Nat.le_succ j)).trans
    (h (j+1) (by omega)).1.le

lemma normalizer_limit (hk : 1 ≤ k) (hd : 3 ≤ d) (he : Target d E) :
    Tendsto (scaled E) atTop (nhds (normalizer E)) :=
  tendsto_atTop_ciSup (scaled_strict hk (by omega) he).monotone (scaled_bdd hk hd he)

lemma normalizer_pos (hk : 1 ≤ k) (hd : 3 ≤ d) (he : Target d E) :
    0 < normalizer E :=
  lt_of_lt_of_le (show 0 < scaled E 0 from
    mul_pos (rising_pos _ _ _) (tail_pos he (Subset.refl _) _))
    (le_ciSup (scaled_bdd hk hd he) 0)

lemma cdf_limit (hk : 1 ≤ k) (hd : 3 ≤ d) (he : Target d E) :
    Tendsto (fun j => scaled E j / normalizer E) atTop (nhds 1) := by
  simpa only [div_self (normalizer_pos hk hd he).ne'] using
    (normalizer_limit hk hd he).div_const (normalizer E)

lemma scheduleProb_nonneg (hk : 1 ≤ k) (hd : 3 ≤ d) (he : Target d E) (σ : Schedule k) :
    0 ≤ scheduleProb E σ :=
  div_nonneg (mul_nonneg (rising_pos _ _ _).le
    (schedule_nonneg he (Subset.refl _) _ (scheduleAtom_nonneg σ))) (normalizer_pos hk hd he).le

lemma scheduleProb_pos (hk : 1 ≤ k) (hd : 3 ≤ d) (he : Target d E) (σ : Schedule k) :
    0 < scheduleProb E σ ↔ admissible E (firstRank σ) σ := by
  rw [scheduleProb,div_pos_iff_of_pos_right (normalizer_pos hk hd he),
    mul_pos_iff_of_pos_left (rising_pos _ _ _)]
  exact schedule_atom_pos he (Subset.refl _) _ _

lemma schedule_total (hk : 1 ≤ k) (hd : 3 ≤ d) (he : Target d E) :
    HasSum (scheduleProb E) 1 := by
  have hc := schedule_cdf hk (show 1 ≤ d by omega) he
  have hn := scheduleProb_nonneg hk hd he
  have hb (s : Finset (Schedule k)) : ∑ σ ∈ s, scheduleProb E σ ≤ 1 := by
    let j := s.sup firstRank
    have ht := hc j
    calc
      _ = ∑ σ ∈ s, if firstRank σ ≤ j then scheduleProb E σ else 0 :=
        sum_congr rfl (fun σ hσ => (ite_eq_left (show firstRank σ ≤ j from le_sup hσ)).symm)
      _ ≤ scaled E j / normalizer E := by
        rw [← ht.tsum_eq]
        exact ht.summable.sum_le_tsum s fun σ _ => by split; exact hn _; exact le_rfl
      _ ≤ 1 := (div_le_one (normalizer_pos hk hd he)).mpr (le_ciSup (scaled_bdd hk hd he) j)
  have hs := (summable_of_sum_le hn hb).hasSum
  have h1 : ∑' σ, scheduleProb E σ = 1 := by
    apply le_antisymm (hasSum_le_of_sum_le hs hb)
    apply le_of_tendsto (cdf_limit hk hd he)
    exact Eventually.of_forall fun j =>
      hasSum_le (fun σ => by split; exact le_rfl; exact hn σ) (hc j) hs
  exact h1 ▸ hs

/-- The schedule probabilities are positive precisely on the admissible schedules.
Their first rank has distribution function given by the finite terminal recurrence. See `prop:schedule`. -/
theorem scheduleLaw {k d : ℕ} (hk : 1 ≤ k) (hd : 3 ≤ d) (E : EdgeSet k) (he : Target d E) :
    0 < normalizer E ∧
    Filter.Tendsto (scaled E) Filter.atTop (nhds (normalizer E)) ∧
    HasSum (scheduleProb E) 1 ∧
    (∀ σ, 0 ≤ scheduleProb E σ) ∧
    (∀ σ, 0 < scheduleProb E σ ↔ admissible E (firstRank σ) σ) ∧
    ∀ j : ℕ, HasSum (fun σ => if firstRank σ ≤ j then scheduleProb E σ else 0)
      (scaled E j / normalizer E) := by
  exact ⟨normalizer_pos hk hd he,normalizer_limit hk hd he,schedule_total hk hd he,
    scheduleProb_nonneg hk hd he,scheduleProb_pos hk hd he,schedule_cdf hk (by omega) he⟩

end LateClique
