module

public import SparseColours.VectorTransfer
public import SparseColours.VectorEarly
public import SparseColours.VectorSharpDefs

/-! Common random translation of all the first failure times and parity given the gaps. -/

@[expose] public section

open Finset Filter
open scoped Classical
noncomputable section

namespace SparseColours
open Occ

namespace VectorLaw

variable {n p Q R b L t : ℕ} [NeZero p] {I : Type}

theorem finite_shift (hp : 3 ≤ p) {ε δ : ℝ} (ht : t ≤ L) (hb : b ≤ t) (hL : L+t ≤ n.choose 2)
    (hs : PathShift n t L b ε)
    (hδ : avg (fun ω : Full n => miss t L (observed p Q R t L ω)) ≤ δ) :
    ∃ (M : ℕ) (Z : Fin M → HitIndex p Q R n → ℕ), 0 < M ∧
      ∀ f : (HitIndex p Q R n → ℕ) → ℝ, (∀ a, |f a| ≤ 1) →
        |avg (fun ω => f (hitTimes p Q R n ω)) -
          avg (fun s => fairMean b (fun j => f (fun i => Z s i + j)))| ≤ ε + 2*δ := by
  obtain ⟨x,hx,hd⟩ := shift_full p Q R hp hs hL
  let Z (s : Experiment n t L) := base p Q R t b (x s)
  have h : close (ε + 2*δ) (hitTimes p Q R n)
      (fun s : Experiment n t L × (Fin b → Bool) => fun i => Z s.1 i + (b-heads s.2)) := by
    refine transfer hd ?_ ?_ hδ
    · intro ω hg
      exact decode_eq ht hg _ (fun i _ h₁ h₂ => observed_iff ω i (by omega) h₁ h₂)
    · intro s hg
      exact decode_shifted ht hb (heads_le s.2) (hx s.1) hg
  have : Nonempty (Fresh (Fin n) (L+t)) :=
    fresh_exists (by simpa only [lengthAll,Fintype.card_fin] using hL)
  let e := (Fintype.equivFin (Experiment n t L)).symm
  refine ⟨_, fun s => Z (e s), Fintype.card_pos, ?_⟩
  intro f hf
  have he := h f hf
  rw [avg_product, avg_equiv (fun s => avg (fun σ : Fin b → Bool =>
    f (fun i => Z s i + (b-heads σ)))) e] at he
  have hr (s) := reverse_binomial (b:=b) (fun j => f (fun i => Z (e s) i + j))
  simpa only [hr] using he

theorem cons_heads (u : Bool) (σ : Fin b → Bool) :
    heads (Fin.cons (α:=fun _ : Fin (b+1) => Bool) u σ) =
      (if u then 1 else 0) + heads σ := by
  have he {a : ℕ} (τ : Fin a → Bool) : heads τ =
      ∑ i, if τ i then 1 else 0 := by simp [heads, sum_boole]
  rw [he,he,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]

private theorem diff_invariant (x : I → ℕ) (j : ℕ) :
    hitDiff (fun i => x i + j) = hitDiff x := by
  funext i k
  simp only [hitDiff,Nat.cast_add]
  omega

/-- Conditioning on the hidden vector, switching the first coin preserves all
differences and reverses the sign of every parity. -/
theorem parity_zero (hb : 0 < b) (x : I → ℕ) (i : I) (g : (I → I → ℤ) → ℝ) :
    fairMean b (fun j => (-1 : ℝ) ^ (x i+j) * g (hitDiff (fun k => x k + j))) = 0 := by
  cases b with
  | zero => omega
  | succ b =>
    rw [fairMean, avg_prepend, avg_comm]
    refine Eq.trans ?_ (avg_zero (A:=Fin b → Bool))
    congr 1
    funext σ
    simp only [avg, Fintype.sum_bool, Fin.consEquiv_apply, cons_heads, diff_invariant,
      Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [add_comm 1, ← add_assoc, pow_succ]
    ring

private theorem sharp_localization (p Q R : ℕ) [NeZero p] (hp : 3 ≤ p) (hQ : p ≤ Q) :
    ∃ (Γ : ℕ) (K : ℝ), 0 < Γ ∧ 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      avg (fun ω : Full n => miss (n/128) (Γ*n) (observed p Q R (n/128) (Γ*n) ω)) ≤
        K/(n:ℝ)^paletteExcess p := by
  have hq : 0 < Q := by omega
  have : NeZero Q := ⟨hq.ne'⟩
  let Γ := horizon Q R
  have hΓ : 0 < Γ := by unfold Γ horizon; positivity
  have h₁ : 0 < penalty 1 := Real.exp_pos _
  have h₂ : 0 < penalty Γ := Real.exp_pos _
  let C := ((paletteExcess p).factorial:ℝ)
  refine ⟨Γ, penalty 1 * (2*C) + penalty Γ * C, hΓ, by unfold C; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2*Γ+2*Q+2)] with n hn
  have ht : n/128 ≤ Γ*n := (Nat.div_le_self n _).trans (Nat.le_mul_of_pos_left n hΓ)
  have hL : Γ*n ≤ n.choose 2 := (many_edges (by omega)).le
  refine (miss_avg ht hL).trans ?_
  rw [add_div]
  apply add_le_add
  · simpa only [Fintype.card_fin] using early_simple (V:=Fin n) (m:=n/128) hp
      (by rw [Fintype.card_fin]; omega)
      (by rw [Fintype.card_fin]; exact Nat.mul_div_le _ _)
      (by rw [lengthAll,Fintype.card_fin]; exact ht.trans hL)
  · have h := late_simple (V:=Fin n) (q:=Q) (R:=R)
      (by rw [Fintype.card_fin]; omega)
      (by rw [lengthAll,Fintype.card_fin]; exact hL)
    rw [Fintype.card_fin] at h
    rw [mul_div_assoc]
    refine h.trans (mul_le_mul_of_nonneg_left ?_ h₂.le)
    simpa [C] using exp_power (paletteExcess p) (c:=1) one_pos (n:=n) (by omega)

end VectorLaw

open VectorLaw

/-- Theorem `thm:joint-shift`. An independent common binomial shift for
every palette and budget in the rectangle. -/
theorem joint_shift (hs : BinomialShift) : SharpJointShift := by
  intro p Q R _ hp hQ
  let A := paletteExcess p
  obtain ⟨Γ,K,hΓ,hK,hloc⟩ := sharp_localization p Q R hp hQ
  obtain ⟨c,hc,hshift⟩ := hs 256 Γ
  refine ⟨c,A.factorial/c^A + 2*K,hc,by positivity,?_⟩
  filter_upwards [hloc,hshift,eventually_ge_atTop (2*(Γ+1)+256)] with n hδ h hn
  have hn' : 0 < n := by omega
  have ht : n/128 ≤ Γ*n := (Nat.div_le_self n _).trans (Nat.le_mul_of_pos_left n hΓ)
  have hL : Γ*n + n/128 ≤ n.choose 2 := by
    have he := many_edges (Γ:=Γ+1) (n:=n) (by omega)
    rw [Nat.succ_mul] at he
    omega
  obtain ⟨b,hcb,hb,hpath⟩ := h (n/128) (by omega) ht
  have hb' : 0 < b := by
    have : (0:ℝ) < b := lt_of_lt_of_le (by positivity) hcb
    exact_mod_cast this
  obtain ⟨M,Z,hM,hf⟩ := finite_shift hp ht hb hL hpath hδ
  have herr : Real.exp (-c*n) + 2 * (K/(n:ℝ)^A) ≤ (A.factorial/c^A + 2*K)/(n:ℝ)^A := by
    rw [add_div,mul_div_assoc,neg_mul]
    exact add_le_add (exp_power A hc hn') le_rfl
  refine ⟨b,M,Z,hcb,hM,fun f h₁ => (hf f h₁).trans herr,?_⟩
  intro i g hg
  let f (x : HitIndex p Q R n → ℕ) := (-1 : ℝ) ^ x i * g (hitDiff x)
  have h₁ (x) : |f x| ≤ 1 := by simpa [f,abs_mul] using hg (hitDiff x)
  have he := (hf f h₁).trans herr
  have hz (s) : fairMean b (fun j => f (fun k => Z s k + j)) = 0 :=
    parity_zero hb' (Z s) i g
  simp only [hz,avg_zero,sub_zero] at he
  exact he

end SparseColours
