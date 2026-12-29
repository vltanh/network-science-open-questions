module

public import DyadProfile.Pool

@[expose] public section
open Finset Real
open scoped Classical
noncomputable section

namespace DyadProfile


private theorem gn {S : Type} [Fintype S] (p q : S → ℝ) : 0 ≤ gap p q :=
  sum_nonneg fun _ _ => sq_nonneg _

private theorem gs {S : Type} [Fintype S] (p q : S → ℝ) : gap p q = gap q p :=
  sum_congr rfl fun _ _ => by ring

/-- Compare laws through an intermediate distribution. See `lem:triangle`. -/
theorem triangle {S : Type} [Fintype S] (p q r : S → ℝ) :
    gap p q ≤ 2 * (gap p r + gap q r) := by
  unfold gap
  rw [← sum_add_distrib, mul_sum]
  exact sum_le_sum fun a _ => by nlinarith [sq_nonneg (√(p a) + √(q a) - 2 * √(r a))]

/-- A common fitted row forces a loss on separated actors. See `lem:separated`. -/
theorem separated {I S : Type} [Fintype I] [Fintype S]
    (p q : I → I → S → ℝ) (i j : I)
    (he : ∀ t, t ≠ i → t ≠ j → q i t = q j t) :
    spread p i j ≤ 2 * (row p q i + row p q j) := by
  unfold spread row
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun t _ => ?_
  split
  · exact mul_nonneg (by norm_num) (add_nonneg (gn _ _) (gn _ _))
  · rename_i h
    rw [he t (fun h1 => h (.inl h1)) (fun h2 => h (.inr h2))]
    exact triangle _ _ _

/-- The number of actors outside a largest true category controls the total loss. See `thm:minority`. -/
theorem minority {I S C : Type} [Fintype I] [Fintype S]
    (p q : I → I → S → ℝ) (a : I → C) (B : Finset I) (s : ℝ) (e : ℕ)
    (hb : B.Nonempty) (hs : 0 ≤ s)
    (hm : ∀ c, e ≤ (B.filter fun i => a i ≠ c).card)
    (hd : ∀ i ∈ B, ∀ j ∈ B, a i ≠ a j → s ≤ spread p i j)
    (he : ∀ i ∈ B, ∀ j ∈ B, ∀ t, t ≠ i → t ≠ j → q i t = q j t) :
    e * s / 4 ≤ ∑ i ∈ B, row p q i := by
  have h0 : ∀ i, 0 ≤ row p q i := fun _ => sum_nonneg fun _ _ => gn _ _
  obtain ⟨c,hc⟩ : ∃ c, ∀ i ∈ B, a i ≠ c → s/4 ≤ row p q i := by
    by_cases h : ∃ i ∈ B, row p q i < s/4
    · obtain ⟨i,hi,hl⟩ := h
      refine ⟨a i,fun j hj hjc => ?_⟩
      linarith [hd j hj i hi hjc, separated p q j i (he j hj i hi)]
    · obtain ⟨i,_⟩ := hb
      exact ⟨a i,fun j hj _ => le_of_not_gt fun h1 => h ⟨j,hj,h1⟩⟩
  let T := B.filter fun i => a i ≠ c
  calc
    _ = (e:ℝ) * (s/4) := by ring
    _ ≤ (T.card:ℝ) * (s/4) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hm c)) (by positivity)
    _ = ∑ _i ∈ T, s/4 := by simp
    _ ≤ ∑ i ∈ T, row p q i := sum_le_sum fun i hi =>
      hc i (mem_filter.mp hi).1 (mem_filter.mp hi).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => h0 i

/-- Pooling unequal cells forces empirical loss or sampling error. See `thm:collision`. -/
theorem collision {I S : Type} [Fintype I] [Fintype S]
    (w : I → ℝ) (f p q : I → S → ℝ) (i j : I) (b : ℝ)
    (hw : ∀ t, 0 ≤ w t) (hi : b ≤ w i) (hj : b ≤ w j)
    (hne : i ≠ j) (he : q i = q j)
    (hf : ∀ t, Law (f t)) (hp : ∀ t, Law (p t)) (hq : ∀ t, Law (q t))
    (hfp : ∀ t, Covers (f t) (p t)) (hfq : ∀ t, Covers (f t) (q t)) :
    b * gap (p i) (p j) ≤ 4 * (loss w f p + loss w f q) := by
  let fcost (t : I) := w t * kl (f t) (p t) + w t * kl (f t) (q t)
  have hx (t : I) : w t * gap (p t) (q t) ≤ 2 * fcost t := by
    have ht := triangle (p t) (q t) (f t)
    rw [gs (p t) (f t), gs (q t) (f t)] at ht
    have hu := divergence _ _ (hf t) (hp t) (hfp t)
    have hv := divergence _ _ (hf t) (hq t) (hfq t)
    unfold fcost
    rw [← mul_add, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (hw t)
  have h0 (t : I) : 0 ≤ fcost t := by
    linarith [hx t, mul_nonneg (hw t) (gn (p t) (q t))]
  have hb : fcost i + fcost j ≤ loss w f p + loss w f q := by
    have hsum := sum_le_sum_of_subset_of_nonneg (f := fcost) (subset_univ ({i,j} : Finset I))
      (fun t _ _ => h0 t)
    rw [sum_pair hne] at hsum
    unfold loss
    rw [← sum_add_distrib]
    exact hsum
  have ht := triangle (p i) (p j) (q i)
  have hw' := mul_le_mul_of_nonneg_left ht (show 0 ≤ max b 0 from le_max_right _ _)
  have hi' := mul_le_mul_of_nonneg_right (max_le hi (hw i)) (gn (p i) (q i))
  have hj' := mul_le_mul_of_nonneg_right (max_le hj (hw j)) (gn (p j) (q j))
  have hla := mul_le_mul_of_nonneg_right (le_max_left b 0) (gn (p i) (p j))
  rw [he] at hw' hi'
  have hu := hx i
  rw [he] at hu
  linarith only [hw', hi', hj', hu, hx j, hla, hb]

end DyadProfile
