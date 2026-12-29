module

public import RangeTail.Starts
public import RangeTail.Tail

@[expose] public section
open Finset
open Real (exp exp_natCast_mul add_one_le_exp)
open scoped Classical
noncomputable section

namespace RangeTail

variable {V Ω : Type} [Fintype V] (X : ℕ → Ω → V)

private def unseen (i : ℕ) (ω : Ω) (v : V) : ℝ := if visits X i ω v = 0 then 1 else 0

private def missing (i : ℕ) (ω : Ω) : ℝ := ∑ v, unseen X i ω v

private lemma missing_eq (i : ℕ) (ω : Ω) :
    missing X i ω = Fintype.card V - (discovered X i ω : ℝ) := by
  have h1 (v : V) : unseen X i ω v + (min 1 (visits X i ω v) : ℕ) = 1 := by
    by_cases h : visits X i ω v = 0
    · simp [unseen,h]
    · simp [unseen,h,min_eq_left (show 1 ≤ visits X i ω v by omega)]
  have h2 := sum_congr (s₁ := univ) rfl fun v _ => h1 v
  rw [sum_add_distrib,← Nat.cast_sum,← discovered_eq,sum_const,card_univ,nsmul_eq_mul,mul_one] at h2
  exact eq_sub_of_add_eq h2

omit [Fintype V] in
private lemma unseen_known (i : ℕ) (v : V) : Known X i (fun ω => unseen X i ω v) := by
  intro ω η he
  have h : visits X i ω v = visits X i η v :=
    sum_congr rfl fun t ht => by rw [he _ (mem_range.mp ht)]
  simp only [unseen,h]

private lemma missing_known (i : ℕ) : Known X i (missing X i) :=
  fun ω η he => sum_congr rfl fun v _ => unseen_known X i v ω η he

private lemma missing_step (i : ℕ) (ω : Ω) (r : ℝ) :
    missing X (i+1) ω - (1-r)*missing X i ω =
      ∑ v, unseen X i ω v * (r - (hit (X i ω) v : ℝ)) := by
  unfold missing
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro v _
  by_cases hx : X i ω = v
  · simp [unseen,visits_succ,hit,hx]
    split_ifs <;> ring
  · simp [unseen,visits_succ,hit,hx]
    split_ifs <;> ring

private def lowerInc (T i : ℕ) (ω : Ω) : ℝ :=
  let q := 1 - 1 / (Fintype.card V : ℝ)
  q^(T-1-i) * (missing X (i+1) ω - q * missing X i ω)

variable [Nonempty V]

private lemma lower_bound (T i : ℕ) (ω : Ω) : |lowerInc X T i ω| ≤ 1 := by
  let n := (Fintype.card V : ℝ)
  have hn : (1:ℝ) ≤ n := by
    unfold n
    exact_mod_cast (show 1 ≤ Fintype.card V from Fintype.card_pos)
  have hn0 := card_pos_real V
  have hu : 0 ≤ 1-1/n := by rw [sub_nonneg,div_le_iff₀ hn0]; linarith
  have hv : 1-1/n ≤ 1 := sub_le_self _ (by positivity)
  have hD : 0 ≤ ∑ v, unseen X i ω v * (hit (X i ω) v : ℝ) := by
    refine sum_nonneg fun v _ => ?_
    unfold unseen
    split <;> positivity
  have hE : ∑ v, unseen X i ω v * (hit (X i ω) v : ℝ) ≤ 1 := by
    apply le_trans _ (sum_hit_real (X i ω)).le
    refine sum_le_sum fun v _ => ?_
    exact mul_le_of_le_one_left (by positivity) (by unfold unseen; split <;> norm_num)
  have hF : 0 ≤ missing X i ω := sum_nonneg fun v _ => by unfold unseen; split <;> norm_num
  have hG : missing X i ω ≤ n := by rw [missing_eq]; exact sub_le_self _ (Nat.cast_nonneg _)
  have hH := mul_le_mul_of_nonneg_right hG (show 0 ≤ 1/n by positivity)
  rw [mul_one_div n,div_self (show n ≠ 0 by linarith)] at hH
  unfold lowerInc
  dsimp only
  rw [abs_mul,abs_of_nonneg (pow_nonneg hu _)]
  apply (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hu hv)).trans
  rw [missing_step,abs_le]
  simp only [mul_sub (unseen _ _ _ _),sum_sub_distrib,← sum_mul]
  change -1 ≤ missing X i ω * (1/n) - _ ∧ missing X i ω * (1/n) - _ ≤ 1
  constructor <;> linarith [mul_nonneg hF (show 0 ≤ 1/n by positivity)]

private lemma lower_sum (T : ℕ) (ω : Ω) :
    Fintype.card V * (1 - exp (-(T:ℝ)/Fintype.card V)) - discovered X T ω ≤
      ∑ i ∈ range T, lowerInc X T i ω := by
  let n := (Fintype.card V : ℝ)
  let q := 1 - 1/n
  let F (i : ℕ) := q^(T-i) * missing X i ω
  have h (i : ℕ) (hi : i ∈ range T) : lowerInc X T i ω = F (i+1) - F i := by
    have hi' := mem_range.mp hi
    change q^(T-1-i) * (missing X (i+1) ω - q * missing X i ω) = _
    unfold F
    rw [show T-i = T-1-i+1 by omega, show T-(i+1) = T-1-i by omega,pow_succ]
    ring
  rw [sum_congr rfl h,sum_range_sub]
  have h0 : F 0 = q^T*n := by simp [F,missing_eq,discovered,n]
  have h1 : F T = n - (discovered X T ω : ℝ) := by simp [F,missing_eq,n]
  have hn : 1 ≤ n := by unfold n; exact_mod_cast (show 1 ≤ Fintype.card V from Fintype.card_pos)
  have hn0 : 0 < n := card_pos_real V
  have hq : 0 ≤ q := by unfold q; rw [sub_nonneg, div_le_iff₀ hn0]; linarith
  have ht : q^T ≤ exp (-(T : ℝ) / n) := by
    rw [show -(T : ℝ)/n = T * (-(1/n)) by ring, exp_natCast_mul]
    exact pow_le_pow_left₀ hq (by unfold q; linarith [add_one_le_exp (-(1/n))]) _
  rw [h0,h1]
  change n * (1-exp (-(T:ℝ)/n)) - _ ≤ _
  linarith [mul_le_mul_of_nonneg_right ht hn0.le]

omit [Nonempty V] in
private lemma lower_known (T i : ℕ) : Known X (i+1) (lowerInc X T i) := by
  intro ω η he
  simp only [lowerInc,missing_known X (i+1) ω η he,
    (missing_known X i).mono (Nat.le_succ _) ω η he]

omit [Nonempty V] in
private lemma lower_centered [Fintype Ω] {μ : Ω → ℝ} {T : ℕ}
    (h : Walk μ X T (fun _ => 1 / Fintype.card V) (fun _ _ => 1 / Fintype.card V)
      (fun _ => False)) (i : ℕ) (hi : i < T)
    (f : Ω → ℝ) (hf : Known X i f) :
    ∑ ω, μ ω * f ω * lowerInc X T i ω = 0 := by
  let q := 1 - 1 / (Fintype.card V : ℝ)
  let g (v : V) (ω : Ω) := f ω * q^(T-1-i) * unseen X i ω v
  have hg (v : V) : Known X i (g v) := by
    intro ω η he
    simp only [g, hf ω η he,unseen_known X i v ω η he]
  have hv (v : V) : ∑ ω, μ ω * g v ω *
      (1 / Fintype.card V - (hit (X i ω) v : ℝ)) = 0 := by
    have hs := h.step i hi (g v) (hg v) v
    simp only [trans,ite_self] at hs
    simp only [mul_sub (μ _ * g v _),sum_sub_distrib,hs,sub_self]
  simp only [lowerInc,missing_step,mul_sum]
  rw [sum_comm]
  exact sum_eq_zero fun v _ => by simpa only [g,q,mul_assoc] using hv v

/-- Independent uniform sampling attains the exponential range profile on the lower side. -/
theorem iidLowerTail (V : Type) [Fintype V] [Nonempty V] (T : ℕ) (hT : 0 < T)
    (x : ℝ) (hx : 0 ≤ x) :
    prob (wordMass (fun _ : V => 1 / Fintype.card V)
      (fun _ _ => 1 / Fintype.card V) (fun _ => False) T) (fun ω =>
      (discovered (coord V T) T ω : ℝ) ≤
        Fintype.card V * (1 - Real.exp (-(T : ℝ) / Fintype.card V)) - x) ≤
      Real.exp (-(x^2) / (2*T)) := by
  let X := coord V T
  let ν : V → ℝ := fun _ => 1 / Fintype.card V
  let P : V → V → ℝ := fun _ => ν
  let μ := wordMass ν P (fun _ => False) T
  have h : Walk μ X T ν P (fun _ => False) :=
    wordWalk V T ν P _ (uniform_law V) (fun _ => uniform_law V) (fun _ _ => rfl)
  have hs := concentration μ (lowerInc X T) T 1 x hT (by norm_num) hx h.nonneg h.total
    (fun i _ => lower_bound X T i) (fun i hi f _ hf => le_of_eq (lower_centered X h i hi f
      (fun ω η he => hf ω η fun j hj => (lower_known X T j).mono hj ω η he)))
  simp only [one_pow,mul_one] at hs
  apply le_trans _ hs
  apply h.toLaw.prob_mono
  intro ω hω
  exact le_trans (by linarith : x ≤ Fintype.card V *
    (1-exp (-(T:ℝ)/Fintype.card V)) - discovered (coord V T) T ω) (lower_sum X T ω)

end RangeTail
