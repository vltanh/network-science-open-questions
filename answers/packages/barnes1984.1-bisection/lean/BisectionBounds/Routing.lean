module

public import BisectionBounds.Geometry

@[expose] public section
open Finset
noncomputable section

namespace BisectionBounds

private lemma weighted (s : Finset ℕ) (w d : Vec) (r L : ℝ)
    (hL : 0 < L) (hs : ∑ e ∈ s, w e * d e = r) (hw : ∑ e ∈ s, |w e| ≤ L) :
    r ^ 2 ≤ L * ∑ e ∈ s, |w e| * d e ^ 2 := by
  have h : 2 * L * r * (∑ e ∈ s, w e * d e) ≤
      (∑ e ∈ s, |w e|) * r ^ 2 + L ^ 2 * (∑ e ∈ s, |w e| * d e ^ 2) := by
    rw [mul_sum, sum_mul, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro e _
    rcases le_total 0 (w e) with hp | hn
    · rw [abs_of_nonneg hp]
      linarith [mul_nonneg hp (sq_nonneg (r - L * d e))]
    · rw [abs_of_nonpos hn]
      linarith [mul_nonneg (neg_nonneg.mpr hn) (sq_nonneg (r + L * d e))]
  rw [hs] at h
  apply le_of_mul_le_mul_left _ hL
  linarith [mul_le_mul_of_nonneg_right hw (sq_nonneg r)]

private lemma transfer (n : ℕ) (G : Edges) (C : ℝ) (hn : 1 < n)
    (hr : Routed n G C) (x : Vec) :
    clique (range n) x ≤ ((n : ℝ) - 1) * C * energy G x := by
  obtain ⟨w, hflow, hlen, hload⟩ := hr
  let d : Vec := fun e => x (G.src e) - x (G.dst e)
  let L := (n : ℝ) - 1
  have hL : 0 < L := sub_pos.mpr (by exact_mod_cast hn)
  have hpair (i : ℕ) (hi : i ∈ range n) (j : ℕ) (hj : j ∈ range n) :
      (x i - x j) ^ 2 ≤ ∑ e ∈ range G.t, (L * d e ^ 2) * |w i j e| := by
    have h := weighted (range G.t) (w i j) d (x i - x j) L hL
      (hflow i (mem_range.mp hi) j (mem_range.mp hj) x)
      (hlen i (mem_range.mp hi) j (mem_range.mp hj))
    rw [mul_sum] at h
    exact h.trans_eq (sum_congr rfl fun _ _ => by ring)
  have h := sum_le_sum (s := range n) fun i hi =>
    sum_le_sum (s := range n) fun j hj => hpair i hi j hj
  have horder (i : ℕ) :
      (∑ j ∈ range n, ∑ e ∈ range G.t, (L * d e ^ 2) * |w i j e|) =
      ∑ e ∈ range G.t, ∑ j ∈ range n, (L * d e ^ 2) * |w i j e| := sum_comm
  simp only [horder] at h
  rw [sum_comm (s := range n) (t := range G.t)] at h
  unfold clique
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  apply h.trans
  unfold energy
  rw [mul_sum, sum_mul]
  apply sum_le_sum
  intro e he
  simp only [← mul_sum]
  have he' := hload e (mem_range.mp he)
  change L * d e ^ 2 * _ ≤ L * C * d e ^ 2 * 2
  linarith [mul_le_mul_of_nonneg_left he' (mul_nonneg hL.le (sq_nonneg (d e)))]

/-- Short unit flows give a lower bound for the variational pair. See `thm:routing`. -/
theorem congestion (n : ℕ) (G : Edges) (C B : ℝ) (hn : 1 < n)
    (hp : 0 < C) (hr : Routed n G C) (hb : AbovePair n (energy G) B) :
    (n : ℝ) ^ 2 ≤ 4 * (n - 1 : ℝ) * C * B := by
  let K := ((n : ℝ) - 1) * C
  have hK : 0 < K := mul_pos (sub_pos.mpr (by exact_mod_cast hn)) hp
  have hpair (x y : Vec) (hx : len n x = 1) (hy : len n y = 1) (hxy : inn n x y = 0) :
      (n : ℝ) / K ≤ energy G x + diagonal n 0 x + (energy G y + diagonal n 0 y) := by
    have h := bessel n x y 1 1 (by norm_num) hx hy hxy
    simp only [inn, len, Pi.one_apply, one_mul, one_pow, sum_const, card_range,
      nsmul_eq_mul, mul_one] at h
    have he (f : Vec) (hf : len n f = 1) :
        n - (∑ j ∈ range n, f j) ^ 2 ≤ K * energy G f := by
      have hd := transfer n G C hn hr f
      unfold len at hf
      rw [cliqueIdentity, card_range, hf, mul_one] at hd
      exact hd
    simp only [diagonal, Pi.zero_apply, zero_mul, sum_const_zero, add_zero]
    rw [div_le_iff₀ hK]
    linarith [he x hx, he y hy]
  have h := hb 0 _ (by simp) hpair
  rw [← mul_div_assoc, div_le_iff₀ hK] at h
  unfold K at h
  linarith

end BisectionBounds
