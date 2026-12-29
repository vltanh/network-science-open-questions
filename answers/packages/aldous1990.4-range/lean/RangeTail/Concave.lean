module

public import RangeTail.Independent

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace RangeTail

lemma cap_layers (m k : ℕ) (hk : k ≤ m) (s : ℝ) :
    ∑ j ∈ range m, (((min k (j+1) : ℕ) : ℝ) - (min k j : ℕ)) * (1-cdf (j+1) s) =
      poissonCap k s := by
  have he (j : ℕ) : (((min k (j+1) : ℕ) : ℝ) - (min k j : ℕ)) * (1-cdf (j+1) s) =
      if j < k then 1-cdf (j+1) s else 0 := by
    split
    · rw [min_eq_right (by omega),min_eq_right (by omega),Nat.cast_succ]
      ring
    · rw [min_eq_left (by omega),min_eq_left (by omega),sub_self,zero_mul]
  have hf : (range m).filter (fun j => j < k) = range k := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  simp_rw [he]
  rw [← sum_filter,hf,sum_sub_distrib]
  simp [poissonCap,shortage]

lemma concave_value {m : ℕ} (s : ℝ) {f : ℕ → ℝ} {w : Fin m → ℝ}
    (he : ∀ x : ℕ, f (min m x) = ∑ j, w j * (min (j.val+1) x : ℕ)) :
    (∑ i ∈ range m, (f (i+1) - f i) * (1-cdf (i+1) s)) =
      ∑ j, w j * poissonCap (j.val+1) s := by
  have h1 (i : ℕ) (hi : i ∈ range m) :
      (f (i+1) - f i) * (1-cdf (i+1) s) =
        ∑ j : Fin m, w j * ((((min (j.val+1) (i+1) : ℕ) : ℝ) -
          (min (j.val+1) i : ℕ)) * (1-cdf (i+1) s)) := by
    have h := mem_range.mp hi
    have h2 := he (i+1)
    have h3 := he i
    rw [min_eq_right h] at h2
    rw [min_eq_right h.le] at h3
    rw [h2,h3,← sum_sub_distrib,sum_mul]
    exact sum_congr rfl fun j _ => by ring
  rw [sum_congr rfl h1,sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← mul_sum,cap_layers m (j.val+1) j.isLt]

/-- A single event controls every nondecreasing concave reward on every prefix.
See `thm:concavity`. -/
theorem concaveRange (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V Ω : Type) [Fintype V] [Fintype Ω],
    ∀ (μ : Ω → ℝ) (X : ℕ → Ω → V) (T : ℕ) (π : V → ℝ)
      (P : V → V → ℝ) (R : ℕ → Prop), Walk μ X T π P R →
      n₀ ≤ Fintype.card V →
      prob μ (fun ω => ∃ m ≤ T, ∃ f : ℕ → ℝ, f 0 = 0 ∧
        (∀ i, f i ≤ f (i+1)) ∧ (∀ i, f (i+2) - f (i+1) ≤ f (i+1) - f i) ∧
        (1 + ε) * Fintype.card V * (∑ j ∈ range m,
          (f (j+1) - f j) * (1 - cdf (j+1) ((m : ℝ) / Fintype.card V))) <
          ∑ v, f (visits X m ω v)) ≤ Real.exp (-c * Fintype.card V) := by
  obtain ⟨c,hc,N,hT⟩ := relativeCaps ε hε
  refine ⟨c,hc,N,?_⟩
  intro V Ω _ _ μ X T π P R h hn
  apply le_trans _ (hT V Ω μ X T π P R h hn)
  apply h.toLaw.prob_mono
  rintro ω ⟨m,hm,f,h0,hinc,hdec,hbad⟩
  refine ⟨m,hm,?_⟩
  by_contra! h'
  obtain ⟨w,hw,_,he⟩ := capWeights f m h0 hinc hdec
  have h1 (v : V) : f (visits X m ω v) =
      ∑ j, w j * (min (j.val+1) (visits X m ω v) : ℕ) := by
    simpa only [min_eq_right (visits_le X m ω v)] using he (visits X m ω v)
  rw [concave_value _ he,sum_congr (s₁ := univ) rfl (fun v _ => h1 v)] at hbad
  apply not_le_of_gt hbad
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro j _
  rw [← mul_sum, ← Nat.cast_sum, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h' (j.val+1)) (hw j)

end RangeTail
