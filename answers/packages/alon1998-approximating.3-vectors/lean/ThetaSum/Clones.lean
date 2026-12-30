module

public import ThetaSum.Envelope

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ThetaSum



private def dev {n : ℕ} {t : Fin n → ℕ} (a b : Copies t) : ℝ :=
  (if a = b then 1 else 0) - (if a.1 = b.1 then 1 / (t a.1 : ℝ) else 0)

private lemma centered {n : ℕ} {t : Fin n → ℕ} (a : Copies t) (i : Fin n) :
    ∑ j : Fin (t i), dev a ⟨i,j⟩ = 0 := by
  obtain ⟨k,r⟩ := a
  by_cases h : k = i
  · subst k
    have hp : (0:ℝ) < t i := by exact_mod_cast Fin.pos r
    simp [dev,sum_sub_distrib,hp.ne']
  · simp [dev,h]

private lemma privatePart {n : ℕ} {t : Fin n → ℕ} (a b : Copies t) :
    ∑ j, dev a j * dev b j = dev a b := by
  have h :
      ∑ j : Copies t, dev a j * (if b.1 = j.1 then 1 / (t b.1 : ℝ) else 0) = 0 := by
    rw [Fintype.sum_sigma]
    apply sum_eq_zero
    intro i _
    dsimp only
    exact (sum_mul univ (fun j : Fin (t i) => dev a ⟨i,j⟩)
      (if b.1 = i then 1 / (t b.1 : ℝ) else 0)).symm.trans (by rw [centered,zero_mul])
  simp only [show ∀ j, dev b j = (if b = j then 1 else 0) -
    (if b.1 = j.1 then 1 / (t b.1 : ℝ) else 0) from fun _ => rfl,
    mul_sub,sum_sub_distrib,h,sub_zero]
  simp [mul_ite]

/-- Projection onto a centered coordinate block makes copies orthonormal. See `lem:orthogonal`. -/
theorem gram {n : ℕ} {α : Type} [Fintype α] (u : Fin n → α → ℝ) (t : Fin n → ℕ)
    (hu : ∀ i, pair (u i) (u i) = 1) (a b : Copies t) :
    pair (lift u t a) (lift u t b) =
      if a.1 = b.1 then (if a = b then 1 else 0)
      else pair (u a.1) (u b.1) / (√(t a.1 : ℝ) * √(t b.1 : ℝ)) := by
  have eq : pair (lift u t a) (lift u t b) =
      pair (u a.1) (u b.1) / (√(t a.1:ℝ) * √(t b.1:ℝ)) + dev a b := by
    rw [pair,Fintype.sum_sum_type,← privatePart]
    congr 1
    simp [pair,lift,div_eq_mul_inv, mul_sum,mul_comm,mul_left_comm,mul_assoc]
  rw [eq,dev]
  by_cases h : a.1 = b.1
  · rw [ite_eq_left h,ite_eq_left h,h,hu,Real.mul_self_sqrt (Nat.cast_nonneg _)]
    ring
  · have hab : a ≠ b := fun hh => h (congrArg Sigma.fst hh)
    simp [h,hab]

private lemma project {n : ℕ} {α : Type} [Fintype α] (u : Fin n → α → ℝ) (h : α → ℝ)
    (t : Fin n → ℕ) :
    pair (∑ a, lift u t a) (Sum.elim h (fun _ => 0)) =
      value (fun i => pair (u i) h) t := by
  rw [pair,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,mul_zero,sum_const_zero,add_zero]
  have hsum (i : α) : (∑ a, lift u t a) (Sum.inl i) = ∑ a, lift u t a (Sum.inl i) :=
    Finset.sum_apply _ _ (lift u t)
  simp only [hsum, sum_mul]
  rw [sum_comm,Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  simp only [lift,Sum.elim_inl,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pair]
  rw [mul_sum,sum_mul]
  apply sum_congr rfl
  intro j _
  by_cases ht : t i = 0
  · simp [ht]
  · have hp : (0:ℝ) < t i := by exact_mod_cast Nat.pos_of_ne_zero ht
    field_simp
    rw [Real.sq_sqrt hp.le,mul_comm (t i:ℝ)]

private lemma cauchy {α : Type} [Fintype α] (v h : α → ℝ) (hh : pair h h = 1) :
    (pair v h)^2 ≤ pair v v := by
  let z := pair v h
  have hv : 0 ≤ ∑ i, (v i * v i - (2*z) * (v i*h i) + z^2 * (h i*h i)) :=
    sum_nonneg fun i _ => by nlinarith [sq_nonneg (v i - z*h i)]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum] at hv
  unfold pair at hh
  rw [hh] at hv
  change 0 ≤ pair v v - 2*z*z + z^2*1 at hv
  change z^2 ≤ pair v v
  nlinarith

/-- The copied vectors retain orthogonality and realize the finite lower bound. See `thm:transfer`. -/
theorem transfer {n : ℕ} {α : Type} [Fintype α] (u : Fin n → α → ℝ)
    (h : α → ℝ) (m : ℕ) (hu : ∀ i, pair (u i) (u i) = 1) (hh : pair h h = 1)
    (hp : ∀ i, 0 ≤ pair (u i) h) (hp' : ∃ i, 0 < pair (u i) h)
    (hm : (n : ℝ) ≤ 4 * m) :
    ∃ t : Fin n → ℕ, Fintype.card (Copies t) = m ∧
      (∀ a, pair (lift u t a) (lift u t a) = 1) ∧
      (∀ a b, a ≠ b → (a.1 = b.1 ∨ pair (u a.1) (u b.1) = 0) →
        pair (lift u t a) (lift u t b) = 0) ∧
      ((m : ℝ) - n / 4) * ∑ i, (pair (u i) h)^2 ≤
        pair (∑ a, lift u t a) (∑ a, lift u t a) := by
  obtain ⟨t,ht,hv⟩ := allocation _ m hp hp' hm
  refine ⟨t,?_,?_,?_,?_⟩
  · simp [Copies,Fintype.card_sigma,ht]
  · intro a
    simp [gram u t hu]
  · intro a b hab hz
    rw [gram u t hu]
    rcases hz with hz|hz
    · simp [hz,hab]
    · simp [hz,hab]
  · rw [← project u h t] at hv
    refine hv.trans (cauchy _ _ ?_)
    rw [pair,Fintype.sum_sum_type]
    simpa [pair] using hh

end ThetaSum
