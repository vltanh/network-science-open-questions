module

public import RankTilt.Gram

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

variable {V : Type} [Fintype V] [DecidableEq V]
variable {M B : V → V → ℝ} {A D K p b a : ℝ}

def energyMoment (M B : V → V → ℝ) (p K a : ℝ) (I : Finset V) : ℝ :=
  bern p I fun S => if tame M p K I S then Real.exp (a*energy B I (bit p S)) else 0

private theorem diagonal (hm : boundedMatrix M A D) (hb : ∀ i j, |B i j| ≤ M i j)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (ha : 0 ≤ a) (hs : 2*a*(A*D) ≤ 1) (I : Finset V) :
    bern p I (fun S => Real.exp (2*a*∑ i ∈ I, gram B i i * (bit p S i)^2)) ≤
      Real.exp (4*a*p*A*D*Fintype.card V) := by
  let w (i : V) := 2*a*gram B i i
  have h₁ (i : V) : 0 ≤ w i ∧ w i ≤ 2*a*(A*D) :=
    ⟨mul_nonneg (by positivity) (gram_diag hm hb i).1,
     mul_le_mul_of_nonneg_left (gram_diag hm hb i).2 (by positivity)⟩
  have h₂ := bern_square hp I w fun i _ => ⟨(h₁ i).1,(h₁ i).2.trans hs⟩
  have h₃ : (∑ i ∈ I, w i) ≤ Fintype.card V * (2*a*(A*D)) := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ I) fun i _ _ => (h₁ i).1)
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      sum_le_sum (s:=univ) fun i _ => (h₁ i).2
  simp only [mul_sum,←mul_assoc]
  apply h₂.trans
  apply Real.exp_le_exp.mpr
  have := hp.1
  linear_combination 2*p*h₃

omit [DecidableEq V] in
private theorem gram_parameters (hm : boundedMatrix M A D) (hr : quadRegime A D K p b) :
    let a := 64*b^2*p
    0 ≤ a ∧ 2*a*(A*D) ≤ 1 ∧ 8*a*(D*K) ≤ 1 ∧ 128*p*a*D^2 ≤ 1 := by
  obtain ⟨hk,hp,h₁,h₂,h₃⟩ := hr
  have hp' := hp.1
  have hD := hm.2.1
  have h₄ := mul_le_mul h₁ h₂ (by positivity) (by norm_num)
  have h₅ := pow_le_pow_left₀ (by positivity) h₂ 2
  rw [mul_mul_mul_comm,←mul_assoc |b| |b| p,←sq |b|,sq_abs] at h₄
  rw [mul_pow,mul_pow,sq_abs] at h₅
  exact ⟨by positivity,by linarith,by linarith,by linarith⟩

private theorem double_exp (u v a : ℝ) :
    2 * Real.exp (a*(u+v)) ≤ Real.exp (2*a*u) + Real.exp (2*a*v) := by
  rw [mul_add,Real.exp_add,show 2*a*u = a*u+a*u by ring,Real.exp_add,
    show 2*a*v = a*v+a*v by ring,Real.exp_add]
  nlinarith [sq_nonneg (Real.exp (a*u)-Real.exp (a*v))]

private theorem gram_off (hm : boundedMatrix M A D) (hb : ∀ i j, |B i j| ≤ M i j)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hk : 0 ≤ K) (ha : 0 ≤ a)
    (hr : 8*a*(D*K) ≤ 1) (hs : 128*p*a*D^2 ≤ 1)
    (I : Finset V) (hmax : ∀ J ⊆ I, energyMoment M B p K a J ≤ energyMoment M B p K a I) :
    bern p I (fun S => if tame M p K I S then Real.exp (2*a*quadForm (gram B) p I S)
      else 0) ≤ energyMoment M B p K a I := by
  refine quad_reduce (fun i j => (hm.2.2.1 i j).1) hp (gram B) _ I
    (fun J X => a*energy B J (bit p X)) hmax (fun J _ X _ h => ?_)
  constructor
  · intro i _
    rw [abs_mul,abs_of_nonneg (show 0 ≤ 4*(2*a) by positivity)]
    apply le_trans (mul_le_mul_of_nonneg_left (gram_of_tame hm hb hk h i) (by positivity))
    linarith
  have hv := gram_bound hm hb J (bit p X)
  have he := energy_subset (gram B) p (2*a) (I \ J) J X
  have hp' := hp.1
  apply le_trans (mul_le_mul_of_nonneg_left he (by positivity))
  have ht := energy_nonneg B J (bit p X)
  linear_combination 128*p*a^2*hv + a*energy B J (bit p X)*hs

theorem energy_bound (hm : boundedMatrix M A D) (hb : ∀ i j, |B i j| ≤ M i j)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hk : 0 ≤ K) (ha : 0 ≤ a) (hd : 2*a*(A*D) ≤ 1)
    (hr : 8*a*(D*K) ≤ 1) (hs : 128*p*a*D^2 ≤ 1)
    (J : Finset V) :
    energyMoment M B p K a J ≤ Real.exp (4*a*p*A*D*Fintype.card V) := by
  obtain ⟨I,_,hmax⟩ := exists_max_image univ (energyMoment M B p K a)
    (univ_nonempty (α:=Finset V))
  apply (hmax J (mem_univ J)).trans
  let f (S : Finset V) := ∑ i ∈ I, gram B i i * (bit p S i)^2
  let r (S : Finset V) := quadForm (gram B) p I S
  have he :
      2*energyMoment M B p K a I ≤ bern p I (fun S => Real.exp (2*a*f S)) +
        bern p I (fun S => if tame M p K I S then Real.exp (2*a*r S) else 0) := by
    rw [energyMoment,←bern_scale,←bern_add]
    refine bern_mono hp (fun S _ => ?_)
    split
    · rw [energy_split]
      exact double_exp _ _ _
    simp [le_of_lt (Real.exp_pos _)]
  have h₁ := diagonal hm hb hp ha hd I
  have h₂ := gram_off hm hb hp hk ha hr hs I (fun S _ => hmax S (mem_univ S))
  linarith only [he,h₁,h₂]

/-- A truncated exponential bound for off-diagonal Bernoulli quadratic forms. -/
theorem quadraticBound {V : Type} [Fintype V] [DecidableEq V]
    {M B : V → V → ℝ} {A D K p b : ℝ} (h : boundedMatrix M A D)
    (hb : ∀ i j, |B i j| ≤ M i j) (hr : quadRegime A D K p b)
    (I : Finset V) :
    bern p I (fun S => if tame M p K I S then Real.exp (b * quadForm B p I S) else 0) ≤
      Real.exp (256*b^2*p^2*A*D*Fintype.card V) := by
  let a := 64*b^2*p
  obtain ⟨ha,hd,hk,hs⟩ := gram_parameters h hr
  obtain ⟨hk',hp,h₁,_,_⟩ := hr
  apply quad_reduce (fun i j => (h.2.2.1 i j).1) hp B b I
    (fun J X => a*energy B J (bit p X))
  · intro J _
    have ht := energy_bound h hb hp hk' ha hd hk hs J
    rw [show 4*(64*b^2*p)*p*A*D*Fintype.card V =
      256*b^2*p^2*A*D*Fintype.card V by ring] at ht
    exact ht
  intro J _ X _ ht
  constructor
  · intro i _
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    apply le_trans (mul_le_mul_of_nonneg_left (row_of_tame hb ht i) (by positivity))
    linarith
  have hp' := hp.1
  apply le_trans (mul_le_mul_of_nonneg_left (energy_subset B p b (I \ J) J X) (by positivity))
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (energy_nonneg _ _ _)
  unfold a
  nlinarith [mul_nonneg hp' (sq_nonneg b)]

end RankTilt
