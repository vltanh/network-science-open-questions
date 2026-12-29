module

public import RangeTail.WordLaw

@[expose] public section
open Finset
open Real (exp exp_add exp_pos exp_neg exp_le_exp exp_zero)
open scoped Classical
noncomputable section

namespace RangeTail

variable {V : Type} [Fintype V] [Nonempty V] {ν π : V → ℝ} {P : V → V → ℝ}

omit [Nonempty V] in
lemma Law.le_one (h : Law ν) (v : V) : ν v ≤ 1 :=
  (single_le_sum (f := ν) (fun x _ => h.nonneg x) (mem_univ v)).trans_eq h.total

lemma uniform_law (V : Type) [Fintype V] [Nonempty V] : Law (fun _ : V => 1 / Fintype.card V) := by
  have hn := card_pos_real V
  constructor
  · intro v; positivity
  · rw [sum_const,card_univ,nsmul_eq_mul,mul_one_div,div_self hn.ne']

lemma word_bound (hp : ∀ v, Law (P v)) (T : ℕ) {C : ℝ} (hC : 1 ≤ C)
    (hd : ∀ v, ν v ≤ C * π v) (ω : Fin T → V) :
    wordMass ν P (fun _ => False) T ω ≤ C * wordMass π P (fun _ => False) T ω := by
  cases T with
  | zero => simpa [wordMass] using hC
  | succ t =>
    unfold wordMass
    rw [prod_range_succ',prod_range_succ']
    simp only [trans,Nat.succ_ne_zero,or_false,ite_false,ite_true]
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hd _) (prod_nonneg fun i _ => (hp _).nonneg _)

/-- An exponentially bounded likelihood ratio at the starting state suffices. See `cor:dominance`. -/
theorem dominatedRange (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [Nonempty V],
    ∀ (T : ℕ) (ν π : V → ℝ) (P : V → V → ℝ),
      Law ν → Law π → (∀ x, Law (P x)) → (∀ x y, π x * P x y = π y * P y x) →
      n₀ ≤ Fintype.card V → (∀ x, ν x ≤ Real.exp (c * Fintype.card V) * π x) →
      prob (wordMass ν P (fun _ => False) T) (fun ω => ∃ m ≤ T,
        (1 + ε) * Fintype.card V * (1 - Real.exp (-(m : ℝ) / Fintype.card V)) <
          discovered (coord V T) m ω) ≤ Real.exp (-c * Fintype.card V) := by
  obtain ⟨t,ht,N,hT⟩ := aldous ε hε
  refine ⟨t/2,by positivity,N,?_⟩
  intro V _ _ T ν π P _ hπ hp hb hn hd
  have hw := wordWalk V T π P (fun _ => False) hπ hp hb
  have h₀ := hT _ _ _ _ _ _ _ _ hw hn
  let C := exp (t/2 * Fintype.card V)
  have hC : 1 ≤ C := by
    unfold C
    exact Real.one_le_exp (by positivity)
  apply le_trans _ ((mul_le_mul_of_nonneg_left h₀ (show 0 ≤ C by unfold C; positivity)).trans_eq
    (show C * exp (-t * Fintype.card V) = exp (-(t/2) * Fintype.card V) by
      unfold C; rw [← exp_add]; congr 1; ring))
  unfold prob
  rw [mul_sum]
  exact sum_le_sum fun ω _ => word_bound hp T hC hd ω

omit [Nonempty V] in
private lemma polynomial_start (hν : Law ν) {c : ℝ}
    (hc : exp (-c * Fintype.card V) ≤ 1 / (Fintype.card V : ℝ)^2)
    (hπ : ∀ v, 1 / (Fintype.card V : ℝ)^2 ≤ π v) (x : V) :
    ν x ≤ exp (c * Fintype.card V) * π x := by
  apply (hν.le_one _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (hc.trans (hπ x)) (exp_pos _).le)
  rw [← exp_add, neg_mul, add_neg_cancel, exp_zero]

/-- A symmetric transition matrix admits any initial distribution in the range estimate. See `cor:symmetric`. -/
theorem symmetricRange (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [Nonempty V],
    ∀ (T : ℕ) (ν : V → ℝ) (P : V → V → ℝ),
      Law ν → (∀ x, Law (P x)) → (∀ x y, P x y = P y x) → n₀ ≤ Fintype.card V →
      prob (wordMass ν P (fun _ => False) T) (fun ω => ∃ m ≤ T,
        (1 + ε) * Fintype.card V * (1 - Real.exp (-(m : ℝ) / Fintype.card V)) <
          discovered (coord V T) m ω) ≤ Real.exp (-c * Fintype.card V) := by
  obtain ⟨c,hc,N,hT⟩ := dominatedRange ε hε
  obtain ⟨N',_,hN'⟩ := polynomial_mass hc
  refine ⟨c,hc,max N N',?_⟩
  intro V _ _ T ν P hν hp hs hn
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
  have h1 := uniform_law V
  apply hT V T ν _ P hν h1 hp (fun x y => by rw [hs x y]) hn₁
  apply polynomial_start hν (hN' _ hn₂)
  intro v
  have hn' : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast (Fintype.card_pos (α := V))
  exact one_div_le_one_div_of_le (card_pos_real V) (by nlinarith)

omit [Nonempty V] in
lemma simple_law (E : V → V → Prop) (x : V) : Law (simpleWalk E x) := by
  by_cases h : (univ.filter (E x)).card = 0
  · constructor
    · intro y
      simp [simpleWalk,h]
    · simp [simpleWalk,h]
  · have hn : ((univ.filter (E x)).card : ℝ) ≠ 0 := by exact_mod_cast h
    constructor
    · intro y
      simp [simpleWalk,h]
      split <;> positivity
    · simp only [simpleWalk,h,ite_false]
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one_div,div_self hn]

omit [Nonempty V] in
private lemma degree_balance (E : V → V → Prop)
    (he : ∀ x y, E x y → E y x) (x y : V) :
    (max 1 (univ.filter (E x)).card : ℕ) * simpleWalk E x y =
      (max 1 (univ.filter (E y)).card : ℕ) * simpleWalk E y x := by
  by_cases hxy : x = y
  · subst y; rfl
  by_cases hx : E x y
  · have hy := he x y hx
    have hx' : 0 < (univ.filter (E x)).card :=
      card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    have hy' : 0 < (univ.filter (E y)).card :=
      card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
    simp only [simpleWalk,hx,hy,ne_of_gt hx',ne_of_gt hy',ite_false,ite_true,
      max_eq_right (Nat.succ_le_of_lt hx'),max_eq_right (Nat.succ_le_of_lt hy'),mul_one_div]
    rw [div_self (by positivity),div_self (by positivity)]
  · have hy : ¬ E y x := mt (he y x) hx
    simp [simpleWalk,hx,hy,hit,hxy,Ne.symm hxy]

lemma simple_stationary (E : V → V → Prop) (he : ∀ x y, E x y → E y x) :
    ∃ π : V → ℝ, Law π ∧
      (∀ x y, π x * simpleWalk E x y = π y * simpleWalk E y x) ∧
      (∀ x, 1 / (Fintype.card V : ℝ)^2 ≤ π x) := by
  let d (x : V) : ℝ := (max 1 (univ.filter (E x)).card : ℕ)
  have hd (x : V) : 1 ≤ d x := by unfold d; exact_mod_cast le_max_left 1 _
  have hu (x : V) : d x ≤ Fintype.card V := by
    apply Nat.cast_le.mpr
    exact max_le Fintype.card_pos (card_le_univ _)
  let B := ∑ x, d x
  have hn := card_pos_real V
  have hB : 0 < B := by
    have h := sum_le_sum (s := univ) fun x _ => hd x
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one] at h
    exact hn.trans_le h
  have hB' : B ≤ (Fintype.card V : ℝ)^2 := by
    exact (sum_le_sum (s := univ) (fun x _ => hu x)).trans_eq (by simp [sq])
  refine ⟨fun x => d x / B,⟨?_,?_⟩,?_,?_⟩
  · exact fun x => div_nonneg (by linarith [hd x]) hB.le
  · simp only [div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ hB.ne'
  · intro x y
    simp only [div_mul_eq_mul_div]
    rw [degree_balance E he]
  · intro x
    exact (one_div_le_one_div_of_le hB hB').trans (div_le_div_of_nonneg_right (hd x) hB.le)

/-- Uniformity over simple graphs, with holding at isolated vertices. See `cor:graph`. -/
theorem graphRange (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [Nonempty V],
    ∀ (T : ℕ) (ν : V → ℝ) (E : V → V → Prop),
      Law ν → (∀ x, ¬ E x x) → (∀ x y, E x y → E y x) → n₀ ≤ Fintype.card V →
      prob (wordMass ν (simpleWalk E) (fun _ => False) T) (fun ω => ∃ m ≤ T,
        (1 + ε) * Fintype.card V * (1 - Real.exp (-(m : ℝ) / Fintype.card V)) <
          discovered (coord V T) m ω) ≤ Real.exp (-c * Fintype.card V) := by
  obtain ⟨c,hc,N,hT⟩ := dominatedRange ε hε
  obtain ⟨N',_,hN'⟩ := polynomial_mass hc
  refine ⟨c,hc,max N N',?_⟩
  intro V _ _ T ν E hν _ he hn
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
  obtain ⟨π,hπ,hb,hw⟩ := simple_stationary E he
  exact hT V T ν π (simpleWalk E) hν hπ (simple_law E) hb hn₁
    (polynomial_start hν (hN' _ hn₂) hw)

end RangeTail
