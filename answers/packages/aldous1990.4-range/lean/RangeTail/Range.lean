module

public import RangeTail.Tangent

@[expose] public section
open Finset
open Real (exp exp_pos exp_neg exp_add add_one_le_exp)
open scoped Classical
noncomputable section

namespace RangeTail

variable {V Ω : Type} [Fintype V] (X : ℕ → Ω → V)

lemma poissonCap_mono {s : ℝ} (hs : 0 ≤ s) {k l : ℕ} (hkl : k ≤ l) :
    poissonCap k s ≤ poissonCap l s := by
  induction l, hkl using Nat.le_induction with
  | base => exact le_rfl
  | succ l _ ih =>
    unfold poissonCap at *
    rw [shortage_succ, Nat.cast_succ]
    linarith [cdf_le_one (l+1) hs]

@[simp] lemma poissonCap_one (s : ℝ) : poissonCap 1 s = 1 - exp (-s) := by
  simp [poissonCap,shortage_succ]

lemma common_excess (hn : (0 : ℝ) < Fintype.card V) (i k : ℕ) (ω : Ω) :
    excess X i (fun _ => k) (fun _ => (i : ℝ)/Fintype.card V) (fun _ => 1) ω =
      (∑ v, (min k (visits X i ω v) : ℕ) : ℕ) -
        Fintype.card V * poissonCap k ((i : ℝ)/Fintype.card V) := by
  have h : (Fintype.card V : ℝ) * (i / (Fintype.card V : ℝ)) = i := by field_simp
  simp only [excess,gap,one_mul,sum_sub_distrib,sum_add_distrib, ← mul_sum,
    visits_sum_real, sum_const,card_univ,nsmul_eq_mul,h,sub_self,mul_zero,add_zero,Nat.cast_sum]

lemma visits_le (i : ℕ) (ω : Ω) (v : V) : visits X i ω v ≤ i :=
  (single_le_sum (f := visits X i ω) (fun _ _ => Nat.zero_le _) (mem_univ v)).trans_eq
    (visits_sum X i ω)

lemma absorb_square {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → (A*n + 1)^2 ≤ exp (c*n) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (6*(A+1)^2 / c^3)
  have hp : 0 < N := by
    exact_mod_cast lt_trans (show (0:ℝ) < 6*(A+1)^2 / c^3 by positivity) hN
  refine ⟨N,hp,?_⟩
  intro n hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hp.trans_le hn
  have h1 : 6*(A+1)^2 ≤ (n:ℝ)*c^3 :=
    (div_le_iff₀ (by positivity)).mp (hN.le.trans (Nat.cast_le.mpr hn))
  have h2 : (c*n)^3 / (Nat.factorial 3 : ℝ) ≤ exp (c*n) := by
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by positivity) 4)
    exact single_le_sum (f := fun i => (c*n)^i / (Nat.factorial i : ℝ))
      (fun _ _ => by positivity) (mem_range.mpr (by omega))
  norm_num [Nat.factorial] at h2
  calc
    _ ≤ ((A+1)*n)^2 := by gcongr; linarith
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (n : ℝ))]

/-- Simultaneous comparison for every observation prefix and every common cap. See `cor:cap`. -/
theorem commonCap (A ε : ℝ) (hA : 1 ≤ A) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V Ω : Type) [Fintype V] [Fintype Ω],
    ∀ (μ : Ω → ℝ) (X : ℕ → Ω → V) (m : ℕ) (π : V → ℝ)
      (P : V → V → ℝ) (R : ℕ → Prop), Walk μ X m π P R →
      n₀ ≤ Fintype.card V → (m : ℝ) ≤ A * Fintype.card V →
      prob μ (fun ω => ∃ i ≤ m, ∃ k : ℕ,
        Fintype.card V * poissonCap k ((i : ℝ) / Fintype.card V) + ε * Fintype.card V <
          ∑ v, (min k (visits X i ω v) : ℕ)) ≤ Real.exp (-c * Fintype.card V) := by
  obtain ⟨t,ht,N,hT⟩ := poissonTangent A ε hA hε
  obtain ⟨N',hN',hp⟩ := absorb_square (by linarith : 0 ≤ A) (show 0 < t/2 by positivity)
  refine ⟨t/2,by positivity,max N N',?_⟩
  intro V Ω _ _ μ X m π P R h hn hm
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
  let n := (Fintype.card V : ℝ)
  have hn0 : 0 < n := Nat.cast_pos.mpr (lt_of_lt_of_le hN' hn₂)
  let S := range (m+1) ×ˢ range (m+1)
  let E (i : ℕ × ℕ) (ω : Ω) :=
    n * poissonCap i.2 (i.1/n) + ε*n < (∑ v, min i.2 (visits X i.1 ω v) : ℕ)
  have hE (i : ℕ × ℕ) (hi : i ∈ S) : prob μ (E i) ≤ exp (-t*n) := by
    obtain ⟨hi',_⟩ := mem_product.mp hi
    have him := Nat.le_of_lt_succ (mem_range.mp hi')
    have hiA := (Nat.cast_le.mpr him).trans hm
    apply le_trans _ (hT V Ω μ X i.1 π P R (h.shorten him) hn₁ hiA
      (fun _ => i.2) (fun _ => i.1/n) (fun _ => 1) (fun _ => by positivity)
      (fun _ => by simp))
    apply h.toLaw.prob_mono
    intro ω hω
    unfold n E at *
    rw [common_excess X hn0]
    linarith
  apply le_trans (b := prob μ (fun ω => ∃ i ∈ S, E i ω))
  · apply h.toLaw.prob_mono
    rintro ω ⟨i,hi,k,hk⟩
    let l := min k i
    have hl (v : V) : min l (visits X i ω v) = min k (visits X i ω v) := by
      unfold l
      rw [min_assoc,min_eq_right (visits_le X _ _ _)]
    have hlm : l ≤ m := (min_le_right _ _).trans hi
    refine ⟨(i,l),mem_product.mpr ⟨mem_range.mpr (by exact Nat.lt_succ_of_le hi),
      mem_range.mpr (Nat.lt_succ_of_le hlm)⟩,?_⟩
    simp only [E,hl]
    apply lt_of_le_of_lt _ hk
    exact add_le_add (mul_le_mul_of_nonneg_left
      (poissonCap_mono (by positivity) (min_le_left k i)) hn0.le) le_rfl
  · apply (h.toLaw.prob_exists S E).trans
    apply (sum_le_sum hE).trans
    have hS : (S.card : ℝ) ≤ exp (t / 2 * n) := by
      simp only [S,card_product,card_range,Nat.cast_pow,Nat.cast_add,Nat.cast_one,← sq]
      apply le_trans _ (hp _ hn₂)
      gcongr
    rw [sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right hS (exp_pos _).le).trans_eq
    rw [← exp_add]
    congr 1
    unfold n
    ring

lemma discovered_eq (m : ℕ) (ω : Ω) :
    discovered X m ω = ∑ v, min 1 (visits X m ω v) := by
  let S := (range m).image fun i => X i ω
  have hv (v : V) : (if v ∈ S then (1 : ℕ) else 0) = min 1 (visits X m ω v) := by
    by_cases h : v ∈ S
    · obtain ⟨i,hi,he⟩ := mem_image.mp h
      have h1 : 1 ≤ visits X m ω v := by
        have hu := single_le_sum (f := fun j => hit (X j ω) v) (fun _ _ => Nat.zero_le _) hi
        rw [he,hit_self] at hu
        exact hu
      simp [h, min_eq_left h1]
    · have h1 : visits X m ω v = 0 := by
        refine sum_eq_zero fun i hi => ?_
        simp [hit, show X i ω ≠ v by exact fun he => h (mem_image.mpr ⟨i,hi,he⟩)]
      simp [h,h1]
  simp_rw [← hv]
  change S.card = _
  rw [sum_boole]
  simp

omit [Fintype V] in
lemma discovered_le_time (m : ℕ) (ω : Ω) : discovered X m ω ≤ m :=
  card_image_le.trans_eq (card_range _)

lemma discovered_le_states (m : ℕ) (ω : Ω) : discovered X m ω ≤ Fintype.card V :=
  card_le_univ _

lemma profile_linear (x : ℝ) : x ≤ (1+x) * (1-exp (-x)) := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp x) (exp_pos (-x)).le
  rw [← exp_add, add_neg_cancel, Real.exp_zero] at h
  linarith

end RangeTail
