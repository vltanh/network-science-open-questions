module

public import MayerRatios.ConcaveLevel

@[expose] public section

namespace MayerRatios.Concave

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {n : ℕ} {w d : ℕ → ℝ} {y v : ℝ}

def squareSum (n : ℕ) (w : ℕ → ℝ) := ∑ i ∈ range n, w i ^ 2

lemma wave_plus (n : ℕ) (w d : ℕ → ℝ) (y : ℝ) :
    wave n (w+d) y = wave n w y + wave n d y := by
  simp [wave,add_mul,sum_add_distrib]

lemma wave_minus (n : ℕ) (w d : ℕ → ℝ) (y : ℝ) :
    wave n (w-d) y = wave n w y - wave n d y := by
  simp [wave,sub_mul,sum_sub_distrib]

lemma both_max {a b : ℂ} (h₁ : ‖a+b‖ ≤ ‖a‖) (h₂ : ‖a-b‖ ≤ ‖a‖) :
    ‖a+b‖ = ‖a‖ ∧ ‖a-b‖ = ‖a‖ := by
  have hn := norm_add_le (a+b) (a-b)
  rw [show a+b+(a-b) = (2:ℂ)*a by ring,norm_mul,Complex.norm_ofNat] at hn
  constructor <;> linarith

lemma square_strict (hd : ∃ i < n, d i ≠ 0) (w : ℕ → ℝ) :
    squareSum n w + squareSum n w < squareSum n (w+d) + squareSum n (w-d) := by
  unfold squareSum
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_lt_sum (fun i _ => ?_) ?_
  · simp only [Pi.add_apply,Pi.sub_apply]
    nlinarith [sq_nonneg (d i)]
  obtain ⟨i,hi,he⟩ := hd
  refine ⟨i,mem_range.mpr hi,?_⟩
  simp only [Pi.add_apply,Pi.sub_apply]
  nlinarith [sq_pos_of_ne_zero he]

/-- Among maximizers of the other Fourier modulus choose the one of largest square sum. -/
lemma extremal (hw : Weights n w) (hy : 0 < y) (hp : n*y ≤ Real.pi) (v : ℝ) :
    ∃ a, Weights n a ∧ wave n a y = wave n w y ∧ ‖wave n w v‖ ≤ ‖wave n a v‖ ∧
      ¬ ∃ d : ℕ → ℝ, (∃ i < n, d i ≠ 0) ∧ wave n d y = 0 ∧
          Weights n (a+d) ∧ Weights n (a-d) := by
  let S := level n y (wave n w y)
  let f (u : ℕ → ℝ) := ‖wave n u v‖
  have hc : IsCompact S := compact_level _ hy hp
  have hn : w ∈ S := ⟨hw,rfl⟩
  have hf : Continuous f := (continuous_wave n v).norm
  obtain ⟨b,hb,hm⟩ := hc.exists_isMaxOn ⟨w,hn⟩ hf.continuousOn
  have ht := hc.inter_right (isClosed_eq hf (continuous_const (y := f b)))
  have hq : Continuous (squareSum n) := by unfold squareSum; fun_prop
  obtain ⟨a,⟨⟨ha,he⟩,ht'⟩,hs⟩ := ht.exists_isMaxOn ⟨b,hb,rfl⟩ hq.continuousOn
  change f a = f b at ht'
  refine ⟨a,ha,he,(hm hn).trans_eq ht'.symm,?_⟩
  rintro ⟨d,hd,hw',hl,hr⟩
  have h₁ : a+d ∈ S := ⟨hl,by rw [wave_plus,hw',add_zero,he]⟩
  have h₂ : a-d ∈ S := ⟨hr,by rw [wave_minus,hw',sub_zero,he]⟩
  have hm₁ := (hm h₁).trans_eq ht'.symm
  have hm₂ := (hm h₂).trans_eq ht'.symm
  unfold f at hm₁ hm₂
  rw [wave_plus] at hm₁
  rw [wave_minus] at hm₂
  obtain ⟨he₁,he₂⟩ := both_max hm₁ hm₂
  rw [← wave_plus] at he₁
  rw [← wave_minus] at he₂
  exact (square_strict hd a).not_ge (add_le_add
    (hs (a := a+d) ⟨h₁,he₁.trans ht'⟩) (hs (a := a-d) ⟨h₂,he₂.trans ht'⟩))

end
end MayerRatios.Concave
