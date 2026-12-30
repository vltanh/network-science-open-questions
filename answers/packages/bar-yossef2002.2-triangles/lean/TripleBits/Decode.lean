module

public import TripleBits.Moments

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace TripleBits


open scoped BigOperators

/-- Query differences are bilinear forms with squared norm equal to Hamming distance. See `lem:identity`. -/
theorem identity {I : Type} [Fintype I] (X Y : Block I) (q : Query I) :
    form (delta X Y) q = (hits X q : ℝ) - hits Y q ∧
    normSq (delta X Y) = dist X Y := by
  constructor
  · unfold form linear hits
    simp only [Nat.cast_sum,sum_mul,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold delta
    cases X i j <;> cases Y i j <;> cases q.1 i <;> cases q.2 j <;> norm_num [sign,entry]
  · unfold normSq dist
    simp only [Nat.cast_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold delta
    cases X i j <;> cases Y i j <;> norm_num [sign,gap]

/-- A fourth moment bound forces a positive fraction of large deviations. See `lem:tail`. -/
theorem smallBall {Q : Type} [Fintype Q] [Nonempty Q] (z f : Q → ℝ) (h : ℝ)
    (hp : 0 < h) (m2 : (𝔼 q, z q ^ 2) = h) (m4 : (𝔼 q, z q ^ 4) ≤ 9*h^2)
    (pos : ∀ q, 0 ≤ f q) (bad : ∀ q, h/64 < z q ^ 2 → 1 ≤ f q) :
    1/10 ≤ 𝔼 q, f q := by
  have bound : (𝔼 q, 18*h*z q ^ 2) ≤
      𝔼 q, (z q ^ 4 + 18*h*(h/64) + 81*h^2 * f q) := by
    refine expect_le_expect fun q _ => ?_
    rcases lt_or_ge (h/64) (z q ^ 2) with big | little
    · linarith [sq_nonneg (z q ^ 2 - 9*h),
        mul_le_mul_of_nonneg_left (bad q big) (show 0 ≤ 81*h^2 by positivity), sq_nonneg h]
    · linarith [mul_le_mul_of_nonneg_left little (show 0 ≤ 18*h by positivity),
        mul_le_mul_of_nonneg_left (pos q) (show 0 ≤ 81*h^2 by positivity),
        show 0 ≤ z q ^ 4 by positivity]
  simp only [expect_add_distrib, ← mul_expect, Fintype.expect_const,m2] at bound
  apply le_of_mul_le_mul_left _ (show 0 < h^2 by positivity)
  linarith [sq_pos_of_pos hp]

private lemma nonneg {I : Type} [Fintype I] (X : Block I) (f : Query I → ℝ) (q : Query I) :
    0 ≤ miss X f q := by unfold miss; split <;> norm_num

/-- A decoder shared by two blocks bounds their Hamming distance by its combined error. See `thm:block`. -/
theorem block {I : Type} [Fintype I] [Nonempty I] (X Y : Block I) (f : Query I → ℝ) :
    (dist X Y : ℝ) ≤ (Fintype.card I : ℝ)^2 * (1/16 + 10 * (risk X f + risk Y f)) := by
  have ceiling : (dist X Y : ℝ) ≤ (Fintype.card I:ℝ)^2 := by
    have hf : dist X Y ≤ Fintype.card I ^ 2 := by
      calc
        _ ≤ ∑ _i : I, ∑ _j : I, (1:ℕ) :=
          sum_le_sum fun _ _ => sum_le_sum fun _ _ => by unfold gap; split <;> omega
        _ = _ := by simp [sq]
    exact_mod_cast hf
  have base : 0 ≤ risk X f + risk Y f :=
    add_nonneg (expect_nonneg fun q _ => nonneg X f q) (expect_nonneg fun q _ => nonneg Y f q)
  rcases le_or_gt (dist X Y : ℝ) ((Fintype.card I:ℝ)^2/16) with small | large
  · linarith [mul_nonneg (sq_nonneg (Fintype.card I:ℝ)) base]
  have m := moments (delta X Y)
  rw [(identity X Y (Classical.arbitrary (Query I))).2] at m
  have err : 1/10 ≤ 𝔼 q, (miss X f q + miss Y f q) := by
    apply smallBall (form (delta X Y)) _ _ (lt_of_le_of_lt (by positivity) large) m.1 m.2
      (fun q => add_nonneg (nonneg X f q) (nonneg Y f q))
    intro q hq
    rw [(identity X Y q).1] at hq
    unfold miss
    split <;> split
    · rename_i hx hy
      have near : |(hits X q : ℝ) - hits Y q| ≤ Fintype.card I / (32:ℝ) := by
        rw [abs_le] at hx hy ⊢
        constructor <;> linarith
      have joined := pow_le_pow_left₀ (abs_nonneg _) near 2
      rw [sq_abs] at joined
      linarith
    all_goals norm_num
  rw [expect_add_distrib] at err
  unfold risk
  exact ceiling.trans (le_mul_of_one_le_right (by positivity) (by linarith))

/-- A minimum loss table per message approximates the average input. See `thm:representative`. -/
theorem representative {B I M : Type} [Fintype B] [Fintype I] [Nonempty I]
    (send : Table B I → M) (read : M → B → Query I → ℝ)
    (good : (𝔼 X, loss X (read (send X))) ≤ 1/100) :
    ∃ center : M → Table B I,
      (𝔼 X, (ham X (center (send X)) : ℝ)) ≤ 21/80 * volume B I := by
  have sel : ∀ m : M, ∃ Y : Table B I, ∀ X, loss Y (read m) ≤ loss X (read m) := by
    intro m
    obtain ⟨Y,_,hl⟩ := exists_min_image univ (fun Y => loss Y (read m)) univ_nonempty
    exact ⟨Y,fun X => hl X (mem_univ _)⟩
  let center := fun m => Classical.choose (sel m)
  refine ⟨center, ?_⟩
  have point : ∀ X, (ham X (center (send X)) : ℝ) ≤
      (volume B I : ℝ) * (1/16 + 20 * loss X (read (send X))) := by
    intro X
    have hm : loss (center (send X)) (read (send X)) ≤ loss X (read (send X)) :=
      (Classical.choose_spec (sel (send X))) X
    have h := sum_le_sum (s:=univ) (fun b _ =>
      block (X b) (center (send X) b) (read (send X) b))
    rw [← mul_sum,sum_add_distrib,sum_const,← mul_sum,sum_add_distrib,
        ← Fintype.card_mul_expect (fun b => risk (X b) (read (send X) b)),
        ← Fintype.card_mul_expect (fun b => risk (center (send X) b) (read (send X) b))] at h
    simp only [card_univ,nsmul_eq_mul] at h
    unfold ham volume loss
    unfold loss at hm
    push_cast
    linarith [mul_le_mul_of_nonneg_left hm
      (show 0 ≤ (Fintype.card B:ℝ) * (Fintype.card I:ℝ)^2 by positivity)]
  have avg := expect_le_expect (s:=univ) fun X _ => point X
  simp only [← mul_expect,expect_add_distrib,Fintype.expect_const] at avg
  linarith [mul_le_mul_of_nonneg_left good (show 0 ≤ (volume B I:ℝ) by positivity)]

end TripleBits
