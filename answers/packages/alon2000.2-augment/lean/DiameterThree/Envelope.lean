module

public import DiameterThree.Mixed

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DiameterThree

open Matrix

variable {V : Type} [Fintype V]

private lemma energy_coeff {d : ℝ} (hd : 7 ≤ d) :
    4*(4*d) ≤ 3*d^2-6*d+7 ∧
    2*penalty d ≤ volume d - d*(4*d) ∧
    2*(d+1)^2 ≤ volume d - d^2 := by
  obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le hd
  unfold volume penalty
  refine ⟨?_,?_,?_⟩ <;> rw [← sub_nonneg] <;> ring_nf <;> positivity

private lemma cancel {p e M c : ℝ} (he : 0 ≤ e) (h0 : 0 ≤ c) (hc : c ≤ M)
    (hp : p^2 ≤ M*p+c*e) : p-e ≤ M := by
  by_contra! a
  have t : M < p := by linarith
  nlinarith only [hp, mul_le_mul_of_nonneg_right hc he, mul_lt_mul_of_pos_left a
    (show 0 < p from by linarith),mul_le_mul_of_nonneg_right t.le he]

variable {G H : SimpleGraph V} {A : Kernel V} {d : ℝ}

lemma Model.first (h : Model G A d) (hd : 7 ≤ d) (hr : Three (G ⊔ H)) :
    (Fintype.card V : ℝ) ≤ #H.edgeFinset + volume d := by
  have ⟨a,b,c⟩ := energy_coeff hd
  have t := h.toFlat.energy_bound (wt H) (4*d) a
  have u := h.master hr (wt H) (wtpos H)
  have v := h.toFlat.mix_bound hd H
  have r := mul_le_mul_of_nonneg_left (qt H) (show 0 ≤ penalty d by
    unfold penalty
    have : 0 ≤ d := by linarith
    positivity)
  have l := mul_le_mul_of_nonneg_right b (dotPos (wtpos H)
    (show 0 ≤ 1-wt H from fun i => sub_nonneg.mpr (wtone H i)))
  have w : total (wt H)^2 ≤ volume d * total (wt H) + 2*(d+1)^2*slack H := by
    linarith only [t,u,v,r,l]
  have j := cancel (slack_pos H) (by positivity) (by linarith [sq_nonneg d] : 2*(d+1)^2 ≤ volume d) w
  unfold slack at j
  linarith

private lemma combine {d u p q b z r : ℝ} (hd : 12 ≤ d) (hb : 0 ≤ b)
    (hr : r ≤ 2*q) (hq : 0 ≤ q) (hz : 0 ≤ z)
    (hu : d^2/2*b + (volume d-d*(d^2/2))*q ≤ u)
    (hv : d^2*(p-z-r) - 2*d*b - d*q ≤ u) :
    (d^2-12*d)*p - d^2*z + 4*d*b + penalty d * r ≤ u := by
  have hp : 0 ≤ d := by linarith
  have c : 0 ≤ d * (penalty d + d^2 - 12*d) := by
    have t : 0 ≤ d^2 - 12*d := by nlinarith
    rw [add_sub_assoc]
    unfold penalty
    positivity
  have k : 2 * (d * (penalty d + d^2 - 12*d)) ≤
      12 * (volume d-d*(d^2/2)) - (d-12)*d := by
    obtain ⟨v,hv',rfl⟩ := exists_nonneg_add_of_le hd
    rw [← sub_nonneg]
    unfold penalty volume
    ring_nf
    positivity
  apply le_of_mul_le_mul_left _ (show 0 < d by linarith)
  linarith only [hu,mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hd),
    mul_le_mul_of_nonneg_left hr c, mul_le_mul_of_nonneg_right k hq,
    mul_nonneg hp hb,mul_nonneg (sq_nonneg d) hz]

lemma Model.second (h : Model G A d) (hd : 12 ≤ d) (hr : Three (G ⊔ H)) :
    let p := total (wt H)
    let Z := total (residual H A (wt H))
    p^2 ≤ (volume d - d^2 + 12*d)*p + d^2*Z + 2*(d+1)^2*slack H := by
  have hy : 0 ≤ 1 - wt H := fun i => sub_nonneg.mpr (wtone H i)
  have ha : 4*(d^2/2) ≤ 3*d^2-6*d+7 := by nlinarith
  have q := combine hd (dotPos (wtpos H) (h.pos.pos hy)) (qt H) (dotPos (wtpos H) hy)
    (show 0 ≤ total (residual H A (wt H)) from sum_nonneg fun i _ => residual_pos _ _ _ i)
    (h.toFlat.energy_bound (wt H) _ ha) (h.toFlat.lower_residual H)
  dsimp only
  linarith only [h.master hr (wt H) (wtpos H), h.toFlat.mix_bound (by linarith) H, q]

private lemma bound_excess {n m p d z : ℝ} (hd : 7 ≤ d) (hn : volume d ≤ n)
    (hm : 0 ≤ m) (h0 : n ≤ m + volume d) (he : 0 ≤ m + p - n)
    (hu : 12 ≤ d → p^2 ≤ (volume d - d^2 + 12*d)*p + d^2*z + 2*(d+1)^2*(m+p-n))
    (hz : (n-volume d)*z ≤ d*(3*(d+1)*m)) :
    (n-volume d)*d^2 ≤ (n-volume d+4*d)*(m+volume d-n) + 16*d*(n-volume d) := by
  have t := sub_nonneg.mpr hn
  have g := sub_nonneg.mpr h0
  have h : 0 ≤ d := by linarith
  by_cases b : d ≤ 16
  · linarith only [mul_le_mul_of_nonneg_left (show d^2 ≤ 16*d by nlinarith) t,
      mul_nonneg (show 0 ≤ n-volume d+4*d by positivity) g]
  by_cases l : p ≤ volume d - d^2
  · have q : d^2 ≤ m + volume d - n := by linarith
    linarith only [mul_le_mul_of_nonneg_left q t,mul_nonneg h g,mul_nonneg h t]
  have v : 2*(d+1)^2 ≤ p := (energy_coeff hd).2.2.trans (le_of_not_ge l)
  have hp : 0 < p := lt_of_lt_of_le (by positivity) v
  have k : 3*d^2*(d+1) ≤ 4*p := by
    have y : 3*d^2*(d+1) ≤ 4*(volume d-d^2) := by
      unfold volume
      nlinarith [mul_nonneg (sq_nonneg d) (show 0 ≤ d - 11 by linarith)]
    linarith
  have q : p*(d^2-12*d-(m+volume d-n)) ≤ d^2*z := by
    linarith only [hu (by linarith),mul_le_mul_of_nonneg_right v he]
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_left q t, mul_le_mul_of_nonneg_left hz (sq_nonneg d),
    mul_le_mul_of_nonneg_right k (mul_nonneg h hm)]

lemma volume_cast (D : ℕ) (h : 1 ≤ D) : (moore D : ℝ) = volume D := by
  simp [moore,volume,Nat.cast_sub h]
  ring

/-- The saving is at most the ordinary Moore bound at degree bound at least seven. See `thm:moore`. -/
theorem mooreBound (V : Type) [Fintype V] (G H : SimpleGraph V) (D : ℕ)
    (hD : 7 ≤ D) (hd : Bounded G D) (hr : Three (G ⊔ H)) :
    Fintype.card V ≤ #H.edgeFinset + moore D := by
  have k := (padded_model G D hd).first (by exact_mod_cast hD) hr
  rw [← volume_cast D (by omega)] at k
  exact_mod_cast k

/-- Quantitative penalty for order above the Moore bound. See `thm:excess`. -/
theorem excessBound (V : Type) [Fintype V] (G H : SimpleGraph V) (D : ℕ)
    (hD : 7 ≤ D) (hd : Bounded G D) (hr : Three (G ⊔ H)) :
    let t := Fintype.card V - moore D
    t * D^2 ≤ (t + 4*D) * (#H.edgeFinset + moore D - Fintype.card V) + 16*D*t := by
  dsimp only
  by_cases hn : Fintype.card V ≤ moore D
  · simp [Nat.sub_eq_zero_of_le hn]
  have h := padded_model G D hd
  have u : (7:ℝ) ≤ D := by exact_mod_cast hD
  have z := (h.deficit hr _ (wtpos H) (wtone H)).trans
    (mul_le_mul_of_nonneg_left (h.toFlat.begin_bound u H) (Nat.cast_nonneg _))
  have p : volume D ≤ Fintype.card V := by
    rw [← volume_cast D (by omega)]
    exact_mod_cast le_of_not_ge hn
  have b := bound_excess u p (Nat.cast_nonneg _) (h.first u hr) (slack_pos H)
    (fun he => h.second he hr) z
  rw [← volume_cast D (by omega), ← Nat.cast_sub (le_of_not_ge hn), ← Nat.cast_add,
    ← Nat.cast_sub (mooreBound V G H D hD hd hr)] at b
  exact_mod_cast b

end DiameterThree
