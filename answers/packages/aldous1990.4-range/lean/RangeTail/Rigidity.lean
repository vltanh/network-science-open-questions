module

public import RangeTail.Stability

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RangeTail

namespace Fast

variable {V Ω : Type} [Fintype V] [Fintype Ω] {μ : Ω → ℝ} {X : ℕ → Ω → V}
    {π : V → ℝ} {P : V → V → ℝ} {m : ℕ}

lemma path_positive (h : Walk μ X m π P (fun _ => False))
    {ω : Ω} (hω : 0 < μ ω) {i : ℕ} (hi : i+1 < m) :
    0 < π (X i ω) * P (X i ω) (X (i+1) ω) := by
  have hp := h.pair_mass hi (X i ω) (X (i+1) ω)
  simp only [trans,Nat.succ_ne_zero,or_self,ite_false] at hp
  rw [← hp]
  apply sum_pos'
  · exact fun η _ => mul_nonneg (mul_nonneg (h.nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · exact ⟨ω,mem_univ _,by simp [hit,hω]⟩

lemma positive_marginal (h : Walk μ X m π P (fun _ => False))
    {ω : Ω} (hω : 0 < μ ω) (hc : discovered X m ω = Fintype.card V) (v : V) : 0 < π v := by
  have he : seen X m ω = univ := eq_univ_of_card _ hc
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (show v ∈ seen X m ω by rw [he]; exact mem_univ _)
  rw [← h.marginal (mem_range.mp hi)]
  exact sum_pos' (fun η _ => mul_nonneg (h.nonneg _) (Nat.cast_nonneg _))
    ⟨ω,mem_univ _,by simp [hit,hω]⟩

lemma support (h : Walk μ X m π P (fun _ => False))
    {ω : Ω} (hω : 0 < μ ω) (hc : discovered X m ω = Fintype.card V)
    (half : ∀ v w, 0 < P v w → v ≠ w ∧ P v w = 1/2) :
    (∀ v w, π v = π w) ∧ ∀ v w, Relation.ReflTransGen (fun v w => 0 < P v w) v w := by
  let R (v w : V) := 0 < P v w
  have hr (i : ℕ) (hi : i < m) :
      π (X 0 ω) = π (X i ω) ∧ Relation.ReflTransGen R (X 0 ω) (X i ω) ∧
        Relation.ReflTransGen R (X i ω) (X 0 ω) := by
    induction i with
    | zero => exact ⟨rfl,.refl,.refl⟩
    | succ i ih =>
      obtain ⟨h0,h1,h2⟩ := ih (by omega)
      have hpos := path_positive h hω hi
      have hbal := h.balance (X i ω) (X (i+1) ω)
      have hp : 0 < P (X i ω) (X (i+1) ω) :=
        pos_of_mul_pos_right hpos (h.stationaryLaw.nonneg _)
      rw [hbal] at hpos
      have hq : 0 < P (X (i+1) ω) (X i ω) :=
        pos_of_mul_pos_right hpos (h.stationaryLaw.nonneg _)
      rw [(half _ _ hp).2,(half _ _ hq).2] at hbal
      exact ⟨h0.trans (mul_right_cancel₀ (by norm_num : (1:ℝ)/2 ≠ 0) hbal),
        h1.tail hp, .head hq h2⟩
  have hh (v : V) : π (X 0 ω) = π v ∧ Relation.ReflTransGen R (X 0 ω) v ∧
      Relation.ReflTransGen R v (X 0 ω) := by
    have he : seen X m ω = univ := eq_univ_of_card _ hc
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (show v ∈ seen X m ω by rw [he]; exact mem_univ _)
    exact hr i (mem_range.mp hi)
  exact ⟨fun v w => (hh v).1.symm.trans (hh w).1,
    fun v w => (hh v).2.2.trans (hh w).2.1⟩

end Fast

open Fast

/-- Equality forces a uniform law and connected, loopless support with half-weights.
See `cor:rigidity`. -/
theorem coverRigidity {V Ω : Type} [Fintype V] [Fintype Ω] {μ : Ω → ℝ} {X : ℕ → Ω → V}
    {π : V → ℝ} {P : V → V → ℝ} (h : Walk μ X (Fintype.card V) π P (fun _ => False))
    (hn : 3 ≤ Fintype.card V)
    (he : prob μ (fun ω => discovered X (Fintype.card V) ω = Fintype.card V) =
      (1/2:ℝ)^(Fintype.card V-2)) :
    (∀ v, 0 < π v) ∧ (∀ v w, 0 < P v w → v ≠ w ∧ P v w = 1/2) ∧
    (∀ v w, π v = π w) ∧ ∀ v w, Relation.ReflTransGen (fun v w => 0 < P v w) v w := by
  have he0 : (1/2:ℝ)^(Fintype.card V-2) > 0 := by positivity
  have hp := coverStability h hn
  rw [he] at hp
  have hu : ∑ ω, μ ω * balanceScore X P ω = ∑ ω, μ ω := by
    refine le_antisymm (sum_le_sum fun ω _ => mul_le_of_le_one_right (h.nonneg ω) score_le) ?_
    rw [h.total]
    exact le_of_mul_le_mul_left (by rw [mul_one]; exact hp) (pow_pos he0 2)
  have hsat (ω : Ω) (hw : μ ω ≠ 0) : balanceScore X P ω = 1 := by
    have hh := (sum_eq_sum_iff_of_le (fun η _ =>
      mul_le_of_le_one_right (h.nonneg η) (score_le (X := X) (P := P) (ω := η)))).mp hu
    exact mul_left_cancel₀ hw ((hh ω (mem_univ _)).trans (mul_one _).symm)
  have he' : prob μ (fun ω => discovered X (Fintype.card V) ω = Fintype.card V) ≠ 0 :=
    he.symm ▸ he0.ne'
  unfold prob at he'
  obtain ⟨ω,hc,hω⟩ := exists_ne_zero_of_sum_ne_zero he'
  have hω' := lt_of_le_of_ne (h.nonneg ω) (Ne.symm hω)
  have hh := ((@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hc).2
  have hπ := positive_marginal h hω' hh
  have half (v w : V) (hv : 0 < P v w) : v ≠ w ∧ P v w = 1/2 := by
    have hmass := h.pair_mass (i := 0) (by omega) w v
    simp only [trans,Nat.succ_ne_zero,or_self,ite_false,h.balance w v] at hmass
    obtain ⟨z,_,hz⟩ := exists_ne_zero_of_sum_ne_zero
      (hmass.symm ▸ (mul_pos (hπ v) hv).ne' : (∑ z, μ z * (hit (X 0 z) w : ℝ) *
        (hit (X 1 z) v : ℝ)) ≠ 0)
    have h₀ : X 0 z = w := by by_contra hne; simp [hit,hne] at hz
    have h₁ : X 1 z = v := by by_contra hne; simp [hit,hne] at hz
    have hμ : μ z ≠ 0 := by simpa [hit,h₀,h₁] using hz
    have eq := hsat z hμ
    rw [balanceScore,h₀,h₁] at eq
    split at eq
    · norm_num at eq
    · rename_i hne
      exact ⟨Ne.symm hne, by
        have hsq : (2 * P v w - 1)^2 = 0 := by linarith
        linarith [sq_eq_zero_iff.mp hsq]⟩
  exact ⟨hπ,half,support h hω' hh half⟩

end RangeTail
