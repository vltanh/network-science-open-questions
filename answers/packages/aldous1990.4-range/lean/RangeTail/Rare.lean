module

public import RangeTail.Starts

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace RangeTail

variable {n : ℕ}

private def advance (x : Fin n) : Fin n := ⟨min (x.val+1) (n-1),by omega⟩
private def retreat (x : Fin n) : Fin n := ⟨x.val-1,by omega⟩

private def biased (q : ℝ) (x y : Fin n) : ℝ :=
  q * hit (advance x) y + (1-q) * hit (retreat x) y

private lemma biased_law {q : ℝ} (hq : 0 < q) (hu : q < 1) (x : Fin n) : Law (biased q x) := by
  constructor
  · intro y
    unfold biased
    have h : 0 < 1-q := by linarith
    positivity
  · simp [biased,sum_add_distrib, ← mul_sum]

private lemma biased_balance_ord {q : ℝ} (hu : q < 1) (x y : Fin n) (h : x.val < y.val) :
    (q/(1-q))^x.val * biased q x y = (q/(1-q))^y.val * biased q y x := by
  have h1 : retreat x ≠ y := by simp only [retreat, ne_eq, Fin.ext_iff]; omega
  have h2 : advance y ≠ x := by simp only [advance, ne_eq, Fin.ext_iff]; omega
  by_cases hxy : y.val = x.val + 1
  · have h3 : advance x = y := by simp only [advance, Fin.ext_iff]; omega
    have h4 : retreat y = x := by simp only [retreat, Fin.ext_iff]; omega
    simp [biased,hit,hxy,h1,h2,h3,h4,pow_succ]
    have h5 : 0 < 1-q := by linarith
    field_simp
  · have h3 : advance x ≠ y := by simp only [advance, ne_eq, Fin.ext_iff]; omega
    have h4 : retreat y ≠ x := by simp only [retreat, ne_eq, Fin.ext_iff]; omega
    simp [biased,hit,h1,h2,h3,h4]

private lemma biased_stationary [NeZero n] {q : ℝ} (hq : 0 < q) (hu : q < 1) :
    ∃ π : Fin n → ℝ, Law π ∧ (∀ x, 0 < π x) ∧
      ∀ x y, π x * biased q x y = π y * biased q y x := by
  let d (x : Fin n) := (q / (1-q))^x.val
  let B := ∑ x, d x
  have hd (x : Fin n) : 0 < d x := pow_pos (div_pos hq (by linarith)) _
  have hB : 0 < B := sum_pos (fun x _ => hd x) univ_nonempty
  refine ⟨fun x => d x / B, ⟨fun x => (div_pos (hd x) hB).le,?_⟩,
    fun x => div_pos (hd x) hB,?_⟩
  · simp only [div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ hB.ne'
  · intro x y
    simp only [div_mul_eq_mul_div]
    congr 1
    rcases lt_trichotomy x.val y.val with h | h | h
    · exact biased_balance_ord hu x y h
    · rw [Fin.ext h]
    · exact (biased_balance_ord hu y x h).symm

private lemma monotone_range [NeZero n] : discovered (coord (Fin n) n) n id = n := by
  rw [discovered_eq]
  have h (v : Fin n) : min 1 (visits (coord (Fin n) n) n id v) = 1 := by
    apply min_eq_left
    have hu := single_le_sum (f := fun i => hit (coord (Fin n) n i id) v)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr v.isLt)
    simpa [visits,coord] using hu
  simp [h]

private lemma monotone_mass [NeZero n] {q : ℝ} (hu : q < 1) (hq : 0 < q) :
    q^n ≤ wordMass (fun x => (hit (0 : Fin n) x : ℝ)) (biased q) (fun _ => False) n id := by
  calc
    _ = ∏ _ ∈ range n, q := by simp
    _ ≤ _ := by
      apply prod_le_prod₀ (fun i _ => hq.le)
      intro i hi
      have hi' := mem_range.mp hi
      by_cases h : i = 0
      · subst i
        have h0 : coord (Fin n) n 0 id = 0 := by
          simp only [coord,hi',dite_true,id_eq]
          exact Fin.ext rfl
        simp [trans,h0,hu.le]
      · have h1 : i-1 < n := by omega
        have ha : advance (coord (Fin n) n (i-1) id) = coord (Fin n) n i id := by
          simp only [coord,hi',h1,dite_true,id_eq,advance,Fin.ext_iff]
          omega
        simp only [trans,h,or_false,ite_false,biased,ha,hit_self,Nat.cast_one,mul_one]
        exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hu.le) (Nat.cast_nonneg _))

private lemma overshoot : (1+1/4) * (1-exp (-1)) < 1 := by
  have he : exp (1/2) ≤ 2 := by
    exact (Real.exp_bound_div_one_sub_of_interval
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).trans_eq (by norm_num)
  have h1 : exp 1 ≤ 4 := by
    rw [show (1:ℝ) = 1/2 + 1/2 by norm_num,Real.exp_add]
    nlinarith [Real.exp_pos (1/2)]
  have h2 := one_div_le_one_div_of_le (Real.exp_pos 1) h1
  rw [Real.exp_neg]
  rw [one_div (exp 1)] at h2
  linarith

/-- Positive reversibility alone permits a near-certain range excess from a chosen start. See `prop:rare`. -/
theorem rareStart (n : ℕ) (hn : 1 < n) (δ : ℝ) (hδ : 0 < δ) [NeZero n] :
    ∃ (ν π : Fin n → ℝ) (P : Fin n → Fin n → ℝ),
      Law ν ∧ Law π ∧ (∀ x, 0 < π x) ∧ (∀ x, Law (P x)) ∧
      (∀ x y, π x * P x y = π y * P y x) ∧
      1 - δ ≤ prob (wordMass ν P (fun _ => False) n) (fun ω =>
        (1 + 1/4) * n * (1 - Real.exp (-1)) <
          (discovered (coord (Fin n) n) n ω : ℝ)) := by
  let η := min δ (1/2)
  have hη : 0 < η := by unfold η; positivity
  have hη1 : η ≤ 1/2 := min_le_right _ _
  let q := 1 - η/n
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hq : 0 < q := sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by linarith))
  have hu : q < 1 := sub_lt_self _ (by positivity)
  let ν (x : Fin n) := (hit (0 : Fin n) x : ℝ)
  have hv : Law ν := ⟨fun _ => Nat.cast_nonneg _, sum_hit_real _⟩
  obtain ⟨π,hπ,hπ',hb⟩ := biased_stationary (n := n) hq hu
  refine ⟨ν,π,biased q,hv,hπ,hπ',biased_law hq hu,hb,?_⟩
  have h1 : 1 - δ ≤ q^n := by
    have h := one_add_mul_le_pow (show -2 ≤ -(η/n) by unfold q at hq; linarith) n
    rw [mul_neg,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),← sub_eq_add_neg,
      ← sub_eq_add_neg] at h
    exact le_trans (sub_le_sub_left (min_le_left _ _) _) h
  apply (h1.trans (monotone_mass hu hq)).trans
  apply single_le_sum
  · exact fun ω _ => (word_law (fun _ => False) n hv (biased_law hq hu)).nonneg ω
  · apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [monotone_range]
    linarith [mul_lt_mul_of_pos_right overshoot (show (0:ℝ) < n by linarith)]

end RangeTail
