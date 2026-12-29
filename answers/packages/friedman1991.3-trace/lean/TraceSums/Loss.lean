module

public import TraceSums.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace TraceSums

variable {V : Type}

/-- Positivity and monotonicity of the survival probabilities. See `lem:monotone`. -/
theorem survivalMono {V : Type} [Fintype V] (P : V → V → ℝ)
    (hp : ∀ x y, 0 ≤ P x y) (hs : ∀ x, ∑ y, P x y ≤ 1)
    (x : V) : (∀ n, 0 ≤ survival P n x) ∧ Antitone (fun n => survival P n x) := by
  constructor
  · intro n
    induction n generalizing x with
    | zero => simp [survival]
    | succ n ih =>
      rw [survival]
      exact sum_nonneg fun i _ => mul_nonneg (hp x i) (ih i)
  · refine antitone_nat_of_succ_le ?_
    intro n
    induction n generalizing x with
    | zero => simpa [survival] using hs x
    | succ n ih =>
      simp only [survival]
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp x i)
      exact ih i

private theorem le_one {V : Type} [Fintype V] (P : V → V → ℝ)
    (hp : ∀ x y, 0 ≤ P x y) (hs : ∀ x, ∑ y, P x y ≤ 1)
    (n : ℕ) (x : V) : survival P n x ≤ 1 :=
  (survivalMono P hp hs x).2 (Nat.zero_le n)

private theorem eventual_loss {V : Type} [Fintype V] (P : V → V → ℝ)
    (hp : ∀ x y, 0 ≤ P x y) (hs : ∀ x, ∑ y, P x y ≤ 1)
    (x y : V) (h : Relation.ReflTransGen (fun a b => 0 < P a b) x y)
    (hc : ∑ z, P y z < 1) : ∃ n, survival P n x < 1 := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨1, by simpa [survival] using hc⟩
  | @head a b h _ ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨n+1, ?_⟩
    rw [survival]
    refine lt_of_lt_of_le ?_ (hs a)
    apply sum_lt_sum
    · exact fun i _ => mul_le_of_le_one_right (hp a i) (le_one P hp hs n i)
    · exact ⟨b, mem_univ _, mul_lt_of_lt_one_right h hn⟩

private theorem block {V : Type} [Fintype V] (P : V → V → ℝ)
    (hp : ∀ x y, 0 ≤ P x y) (m n : ℕ) (c : ℝ)
    (h : ∀ y, survival P n y ≤ c) (x : V) :
    survival P (m+n) x ≤ survival P m x * c := by
  induction m generalizing x with
  | zero => simpa [survival] using h x
  | succ m ih =>
    rw [Nat.succ_add, survival, survival, sum_mul]
    apply sum_le_sum
    intro y _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih y) (hp x y)

/-- A geometric bound whenever every state reaches a deficient row. See `thm:loss`. -/
theorem loss {V : Type} [Fintype V] [Nonempty V] (P : V → V → ℝ)
    (hp : ∀ x y, 0 ≤ P x y) (hs : ∀ x, ∑ y, P x y ≤ 1)
    (h : ∀ x, ∃ y, Relation.ReflTransGen (fun a b => 0 < P a b) x y ∧
      ∑ z, P y z < 1) :
    ∃ L : ℕ, 0 < L ∧ ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ j n x, survival P (L*j+n) x ≤ r^j := by
  have hall : ∀ x, ∃ n, survival P n x < 1 := by
    intro x
    obtain ⟨y,hy,hc⟩ := h x
    exact eventual_loss P hp hs x y hy hc
  choose N hN using hall
  let L := (univ.sup N) + 1
  obtain ⟨a,_,ha⟩ := exists_max_image univ (survival P L) univ_nonempty
  let r := survival P L a
  have hr : 0 ≤ r := (survivalMono P hp hs a).1 L
  have ht : r < 1 := by
    apply lt_of_le_of_lt _ (hN a)
    apply (survivalMono P hp hs a).2
    exact (le_sup (f := N) (mem_univ a)).trans (Nat.le_succ _)
  refine ⟨L, Nat.succ_pos _,r,hr,ht,?_⟩
  intro j
  induction j with
  | zero =>
    intro n x
    simpa using le_one P hp hs n x
  | succ j ih =>
    intro n x
    rw [Nat.mul_succ, Nat.add_comm (L*j) L, Nat.add_assoc, pow_succ']
    exact (block P hp L (L*j+n) (r^j) (ih n) x).trans
      (mul_le_mul_of_nonneg_right (ha x (mem_univ _)) (pow_nonneg hr _))

end TraceSums
