module

public import SparseColours.OverlapBound

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} {n m k l : ℕ} {S T U : Pattern V} {z : Word V}
variable [NeZero l] {f g : ZMod l ↪ V}

lemma no_alternation (ho : Odd l) (c : ZMod l → Fin 2) : ∃ i, c i = c (i+1) := by
  by_contra! h
  have hh (a b d : Fin 2) (h₁ : a ≠ b) (h₂ : b ≠ d) : a = d := by omega
  have he (j : ℕ) : c (↑(2*j+1:ℕ)) = c 1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      let t : ZMod l := ↑(2*j+1:ℕ)
      have he' : (↑(2*(j+1)+1:ℕ) : ZMod l) = t+1+1 := by unfold t; push_cast; ring
      rw [he',← hh _ _ _ (h t) (h (t+1))]
      exact ih
  obtain ⟨j,hj⟩ := ho
  specialize he j
  rw [← hj,ZMod.natCast_self] at he
  exact h 0 (by simpa)

variable [Fintype V]

lemma proper_excludes (ho : Odd l) {x : Graph V} (hx : opt 2 x ≤ 0) :
    polygonCount l (x.map key) = 0 := by
  obtain ⟨c,hc⟩ := (feasible_iff x).mp hx
  apply sum_eq_zero
  intro g _
  obtain ⟨i,hi⟩ := no_alternation ho (c ∘ g)
  apply prod_eq_zero (in_side g i)
  rw [Nat.cast_eq_zero,Multiset.count_eq_zero]
  intro hs
  obtain ⟨b,hb,he⟩ := Multiset.mem_map.mp hs
  have ha : b.val.1 ∈ side g i := by rw [← he]; simp [key]
  have ha' : b.val.2 ∈ side g i := by rw [← he]; simp [key]
  simp only [side,mem_insert,mem_singleton] at ha ha'
  simp only [Function.comp_apply] at hi
  apply hc b hb
  rcases ha with h|h <;> rcases ha' with h'|h' <;> rw [h,h'] <;> simp [hi]

lemma odd_count_bound (hl : 3 ≤ l) (ho : Odd l) (hn : 2 ≤ Fintype.card V) (hm : 2*l ≤ m)
    {C : ℝ} (hC : 1 ≤ C) (hp : m/(lengthAll V:ℝ) ≤ C/Fintype.card V)
    (hs : 2^l * overlapCap l C ≤ Fintype.card V) :
    polygonMean V m l ^ 2 * draws (feasible 2 0) m (0:Graph V) ≤
      polygonMean V m l * ((l:ℝ)^2+1) := by
  refine le_trans ?_ (count_variance hl hn hm (extension_sum hl hn hC hp hs))
  rw [← draws_mul]
  apply draws_le
  intro x
  unfold feasible
  split
  · next h => simp [proper_excludes ho h]
  · simpa only [mul_zero] using sq_nonneg (polygonCount l (x.map key) - polygonMean V m l)

lemma large_mean (l : ℕ) (hn : 2 ≤ n) (hn' : l ≤ n) (hm : l ≤ m) :
    (2 * (1-(l:ℝ)/n) * (m/(n:ℝ)-l/n))^l ≤ polygonMean (Fin n) m l := by
  have hp : 0 < (n:ℝ) := by positivity
  have ht : 1 < (n:ℝ) := by exact_mod_cast hn
  have hh (k : ℕ) : ((k+1-l:ℕ):ℝ)^l ≤ k.descFactorial l := by
    exact_mod_cast Nat.pow_sub_le_descFactorial _ _
  simp only [polygonMean,edgeMean,lengthAll,Fintype.card_fin,Nat.cast_choose_two]
  refine le_trans ?_ (mul_le_mul (hh n) (mul_le_mul_of_nonneg_right (hh m)
    (by positivity)) (by positivity) (by positivity))
  rw [← mul_pow,← mul_pow]
  have h₁ : (l:ℝ) ≤ n := by exact_mod_cast hn'
  have h₂ : (l:ℝ) ≤ m := by exact_mod_cast hm
  have h₃ : 0 ≤ 1-(l:ℝ)/n := sub_nonneg.mpr ((div_le_one hp).mpr h₁)
  have h₄ : 0 ≤ m/(n:ℝ)-l/n := sub_nonneg.mpr (div_le_div_of_nonneg_right h₂ hp.le)
  apply pow_le_pow_left₀ (by positivity)
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_add,Nat.cast_one]
  rw [one_sub_div hp.ne',← sub_div]
  have he : 0 < (n:ℝ)-1 := sub_pos.mpr ht
  field_simp
  rw [mul_assoc (n:ℝ),mul_comm (n:ℝ)]
  apply mul_le_mul _ (by linarith) he.le (by exact mul_nonneg (by linarith) (by linarith))
  exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)

end SparseColours.Occ
