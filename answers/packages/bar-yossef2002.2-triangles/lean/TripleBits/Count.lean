module

public import TripleBits.Decode

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace TripleBits


open scoped BigOperators

private lemma layer {I A : Type} [Fintype I] [Fintype A] (d : A → A → ℕ) (b : ℝ)
    (h : ∀ y, (∑ x : A, (64/125:ℝ)^(d x y)) = b) (Y : I → A) :
    (∑ X : I → A, (64/125:ℝ)^(∑ i, d (X i) (Y i))) = b^Fintype.card I := by
  simp only [← prod_pow_eq_pow_sum]
  rw [← Fintype.prod_sum (κ:=fun _ : I => A) (fun i x => (64/125:ℝ)^(d x (Y i)))]
  simp [h]

/-- The weighted Hamming ball has exponentially small mean under the uniform distribution. See `lem:weight`. -/
theorem weight {B I : Type} [Fintype B] [Fintype I] (Y : Table B I) :
    (𝔼 X, ballWeight X Y) = (189/200 : ℝ) ^ volume B I := by
  have bit : ∀ y, (∑ x, (64/125:ℝ)^gap x y) = 189/125 := by
    intro y
    cases y <;> norm_num [gap,Fintype.sum_bool]
  have row := layer (I:=I) gap _ bit
  have blk : ∀ y : Block I, (∑ x, (64/125:ℝ)^dist x y) =
      ((189/125:ℝ)^Fintype.card I)^Fintype.card I :=
    layer (I:=I) (A:=Signs I) (fun x y => ∑ j, gap (x j) (y j)) _ row
  have tab : (∑ x, (64/125:ℝ)^ham x Y) = (189/125:ℝ)^volume B I := by
    unfold ham
    rw [layer (I:=B) (A:=Block I) dist _ blk,← pow_mul,← pow_mul]
    unfold volume
    congr 1
    ring
  have card : Fintype.card (Table B I) = 2 ^ volume B I := by
    simp only [Table,Block,Signs,Fintype.card_fun,Fintype.card_bool,←pow_mul,volume]
    congr 1
    ring
  rw [Fintype.expect_eq_sum_div_card]
  simp only [ballWeight, ← mul_sum,tab,card, Nat.cast_pow, Nat.cast_ofNat,← mul_pow,← div_pow]
  norm_num

private lemma cover {B I : Type} [Fintype B] [Fintype I] (X Y : Table B I) :
    (volume B I : ℝ) - 3 * ham X Y ≤ volume B I * ballWeight X Y := by
  rcases le_total (3 * ham X Y) (volume B I) with near | far
  · have enough : 1 ≤ ballWeight X Y := by
      unfold ballWeight
      apply le_trans _ (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5/4) near) (by positivity))
      rw [pow_mul,← mul_pow]
      norm_num
    exact (sub_le_self _ (by positivity)).trans (le_mul_of_one_le_right (by positivity) enough)
  · have f : (volume B I:ℝ) ≤ 3 * ham X Y := by exact_mod_cast far
    unfold ballWeight
    exact (sub_nonpos.mpr f).trans (by positivity)

/-- Accurate one-way decoding requires exponentially many messages. See `thm:states`. -/
theorem states {B I M : Type} [Fintype B] [Fintype I] [Fintype M]
    [Nonempty B] [Nonempty I] (send : Table B I → M) (read : M → B → Query I → ℝ)
    (good : (𝔼 X, loss X (read (send X))) ≤ 1/100) :
    (17/80 : ℝ) ≤ Fintype.card M * (189/200 : ℝ) ^ volume B I := by
  obtain ⟨center,rep⟩ := representative send read good
  have point : ∀ X, (volume B I : ℝ) - 3 * ham X (center (send X)) ≤
      volume B I * ∑ m, ballWeight X (center m) := by
    intro X
    apply (cover X (center (send X))).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact single_le_sum (f:=fun m => ballWeight X (center m)) (fun m _ => by unfold ballWeight; positivity) (mem_univ (send X))
  have avg := expect_le_expect (s:=univ) fun X _ => point X
  simp only [expect_sub_distrib,← mul_expect,Fintype.expect_const,expect_sum_comm,
    weight,sum_const,card_univ,nsmul_eq_mul] at avg
  have pos : 0 < (volume B I : ℝ) := by unfold volume; positivity
  apply le_of_mul_le_mul_left _ pos
  linarith

end TripleBits
