module

public import RangeTail.Words
public import RangeTail.Relative

@[expose] public section
open Finset
open Function
open scoped Classical
noncomputable section

namespace RangeTail

variable {V : Type} [Fintype V] [Nonempty V] {T i : ℕ}

lemma card_pos_real (V : Type) [Fintype V] [Nonempty V] : (0:ℝ) < Fintype.card V :=
  Nat.cast_pos.mpr Fintype.card_pos

omit [Nonempty V] in
private lemma sum_resample (i : Fin T) (g : (Fin T → V) → ℝ) :
    (Fintype.card V : ℝ) * (∑ ω, g ω) = ∑ ω, ∑ v, g (update ω i v) := by
  let e (z : (Fin T → V) × V) := (update z.1 i z.2, z.1 i)
  have he : Involutive e := by
    rintro ⟨ω,v⟩
    simp [e]
  have h := Equiv.sum_comp (Involutive.toPerm e he) (fun z => g z.1)
  simp only [Involutive.toPerm, Equiv.coe_fn_mk, Fintype.sum_prod_type, e, sum_const,
    card_univ, nsmul_eq_mul, ← mul_sum] at h
  exact h.symm

omit [Fintype V] in
private lemma fixed_update {f : (Fin T → V) → ℝ} (hi : i < T)
    (hf : Known (coord V T) i f) (ω : Fin T → V) (v : V) :
    f (update ω ⟨i,hi⟩ v) = f ω := by
  apply hf
  intro t ht
  have hu : t < T := by omega
  simp only [coord,hu,dite_true]
  exact update_of_ne (by intro hh; have := congrArg Fin.val hh; simp at this; omega) _ _

variable (ν : V → ℝ) (P : V → V → ℝ) (R : ℕ → Prop)

private def stepAt (T i : ℕ) (ω : Fin T → V) (v : V) :=
  trans ν P R i (coord V T (i-1) ω) v

private def partialMass (T i : ℕ) (ω : Fin T → V) : ℝ :=
  ∏ j ∈ range i, stepAt ν P R T j ω (coord V T j ω)

omit [Fintype V] in
private lemma partial_known (i T : ℕ) : Known (coord V T) i (partialMass ν P R T i) := by
  intro ω η he
  apply prod_congr rfl
  intro j hj
  have hji := mem_range.mp hj
  unfold stepAt
  rw [he j hji, he (j-1) (by omega)]

omit [Fintype V] in
private lemma step_known (i T : ℕ) (v : V) :
    Known (coord V T) i (fun ω => stepAt ν P R T i ω v) := by
  intro ω η he
  by_cases hi : i = 0
  · simp [stepAt,trans,hi]
  · simp only [stepAt, he (i-1) (by omega)]

private lemma partial_sum (hi : i < T) (g : (Fin T → V) → V → ℝ)
    (hg : ∀ v, Known (coord V T) i (fun ω => g ω v)) :
    (Fintype.card V : ℝ) *
      (∑ ω, partialMass ν P R T (i+1) ω * g ω (coord V T i ω)) =
      ∑ ω, partialMass ν P R T i ω * ∑ v, stepAt ν P R T i ω v * g ω v := by
  rw [sum_resample ⟨i,hi⟩]
  refine sum_congr rfl fun ω _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  have h1 : coord V T i (update ω ⟨i,hi⟩ v) = v := by simp [coord,hi]
  have h2 : partialMass ν P R T (i+1) (update ω ⟨i,hi⟩ v) =
      partialMass ν P R T i (update ω ⟨i,hi⟩ v) * stepAt ν P R T i (update ω ⟨i,hi⟩ v) v := by
    unfold partialMass
    rw [prod_range_succ,h1]
  simp only [h1,h2,fixed_update hi (partial_known ν P R i T) ω v,
    fixed_update hi (step_known ν P R i T v) ω v,fixed_update hi (hg v) ω v,mul_assoc]

variable {ν : V → ℝ} {P : V → V → ℝ}

private lemma stepAt_law (hν : Law ν) (hp : ∀ x, Law (P x)) (i T : ℕ) (ω : Fin T → V) :
    Law (stepAt ν P R T i ω) := by
  by_cases h : i = 0 ∨ R i
  · rw [show stepAt ν P R T i ω = ν by ext; simp [stepAt,trans,h]]
    exact hν
  · rw [show stepAt ν P R T i ω = P (coord V T (i-1) ω) by ext; simp [stepAt,trans,h]]
    exact hp _

private lemma prefix_sum (hν : Law ν) (hp : ∀ x, Law (P x)) (hi : i ≤ T)
    (f : (Fin T → V) → ℝ) (hf : Known (coord V T) i f) :
    (Fintype.card V : ℝ)^(T-i) * (∑ ω, wordMass ν P R T ω * f ω) =
      ∑ ω, partialMass ν P R T i ω * f ω := by
  suffices ∀ k, i ≤ k → k ≤ T →
      (Fintype.card V : ℝ)^(k-i) * (∑ ω, partialMass ν P R T k ω * f ω) =
        ∑ ω, partialMass ν P R T i ω * f ω from this T hi le_rfl
  intro k hik hk
  induction k, hik using Nat.le_induction with
  | base => simp
  | succ k hik ih =>
    have h := partial_sum ν P R hk (fun ω _ => f ω) (fun _ => hf.mono hik)
    simp only [← sum_mul, fun ω => (stepAt_law R hν hp k T ω).total,one_mul] at h
    rw [Nat.succ_sub hik,pow_succ,mul_assoc,h,ih (by omega)]

lemma word_law (T : ℕ) (hν : Law ν) (hp : ∀ x, Law (P x)) : Law (wordMass ν P R T) := by
  constructor
  · intro ω
    exact prod_nonneg fun i _ => (stepAt_law R hν hp i T ω).nonneg _
  · have h := prefix_sum R hν hp (Nat.zero_le T) (fun _ => 1) (fun _ _ _ => rfl)
    simp only [Nat.sub_zero,mul_one,partialMass,range_zero,prod_empty,sum_const,card_univ,
      nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] at h
    exact mul_left_cancel₀ (pow_ne_zero _ (card_pos_real V).ne') (h.trans (mul_one _).symm)

lemma word_step (hν : Law ν) (hp : ∀ x, Law (P x)) (hi : i < T)
    (f : (Fin T → V) → ℝ) (hf : Known (coord V T) i f) (v : V) :
    ∑ ω, wordMass ν P R T ω * f ω * (hit (coord V T i ω) v : ℝ) =
      ∑ ω, wordMass ν P R T ω * f ω * trans ν P R i (coord V T (i-1) ω) v := by
  let F (ω : Fin T → V) := f ω * (hit (coord V T i ω) v : ℝ)
  let G (ω : Fin T → V) := f ω * stepAt ν P R T i ω v
  have hF : Known (coord V T) (i+1) F := by
    intro ω η he
    simp only [F, hf.mono (Nat.le_succ i) ω η he, he i (Nat.lt_succ_self _)]
  have hG : Known (coord V T) i G := by
    intro ω η he
    simp only [G,hf ω η he,step_known ν P R i T v ω η he]
  have h1 := prefix_sum R hν hp hi F hF
  have h2 := prefix_sum R hν hp hi.le G hG
  have h3 := partial_sum ν P R hi (fun ω x => f ω * (hit x v : ℝ))
    (fun x ω η he => by simp only [hf ω η he])
  have h4 (ω : Fin T → V) : (∑ x, stepAt ν P R T i ω x * (f ω * (hit x v : ℝ))) = G ω := by
    simp [G,hit,mul_comm]
  simp_rw [h4] at h3
  change (Fintype.card V : ℝ) * (∑ ω, partialMass ν P R T (i+1) ω * F ω) = _ at h3
  simp only [mul_assoc]
  apply mul_left_cancel₀ (pow_ne_zero (T-i) (card_pos_real V).ne')
  exact (show (Fintype.card V : ℝ)^(T-i) * (∑ ω, wordMass ν P R T ω * F ω) =
      (Fintype.card V : ℝ)^(T-i) * (∑ ω, wordMass ν P R T ω * G ω) by
    rw [h2, ← h3, ← h1, ← mul_assoc, ← pow_succ', show T-(i+1)+1 = T-i by omega])

/-- The product weights on finite words satisfy the conditional law of a walk. -/
theorem wordWalk (V : Type) [Fintype V] [Nonempty V] (T : ℕ) (π : V → ℝ)
    (P : V → V → ℝ) (R : ℕ → Prop) (hπ : Law π) (hp : ∀ x, Law (P x))
    (hb : ∀ x y, π x * P x y = π y * P y x) :
    Walk (wordMass π P R T) (coord V T) T π P R := by
  exact ⟨word_law R T hπ hp,hπ,hp,hb,fun _ hi => word_step R hπ hp hi⟩

end RangeTail
