module

public import CliqueSubdivisions.Process
public import CliqueSubdivisions.Pivotal

/-! A random number of edges in a common uniform ordering. -/

@[expose] public section

namespace CliqueSubdivisions

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {n k : ℕ}

theorem uniform_nonneg (π : Equiv.Perm (Fin n)) : 0 ≤ uniformOrder π := by
  unfold uniformOrder
  positivity

theorem uniform_sum (n : ℕ) : (∑ π : Equiv.Perm (Fin n), uniformOrder π) = 1 := by
  simp [uniformOrder, Fintype.card_ne_zero]

theorem reveal_mono (π : Equiv.Perm (Fin n)) : Monotone (reveal π) := by
  intro i j hij
  apply image_mono
  intro e he
  exact mem_filter.mpr ⟨mem_univ e,(mem_filter.mp he).2.trans_le hij⟩

theorem reveal_full (π : Equiv.Perm (Fin n)) (m : ℕ) (hm : n ≤ m) : reveal π m = univ := by
  ext e
  simp only [reveal,mem_image,mem_filter,mem_univ,true_and,iff_true]
  exact ⟨π.symm e,(π.symm e).isLt.trans_le hm,π.apply_symm_apply e⟩

theorem reveal_prior (π : Equiv.Perm (Fin n)) (m : Fin n) :
    reveal π m.val = (Iio m).image π := by
  unfold reveal
  congr 1
  ext e
  simp

theorem reveal_step (π : Equiv.Perm (Fin n)) (m : Fin n) :
    reveal π (m.val+1) = through π m := by
  unfold reveal through
  congr 1
  ext e
  simp only [mem_filter,mem_univ,true_and,mem_Iic,Nat.lt_succ_iff,Fin.le_def]

theorem reveal_order (S : Finset (Fin n)) :
    ∃ π : Equiv.Perm (Fin n), reveal π S.card = S := by
  let T := univ.filter fun i : Fin n => i.val < S.card
  have heq : T.card = S.card := by
    by_cases h : S.card < n
    · have : T = Iio (⟨S.card,h⟩ : Fin n) := by ext; simp [T]; rfl
      rw [this,Fin.card_Iio]
    · have hT : T = univ := filter_true_of_mem (fun i _ => i.isLt.trans_le (le_of_not_gt h))
      have := S.card_le_univ
      simp only [Fintype.card_fin] at this
      rw [hT,card_univ,Fintype.card_fin]
      omega
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_map_finset_eq T S heq
  rw [map_eq_image] at hπ
  exact ⟨π,hπ⟩

theorem reveal_mul (π σ : Equiv.Perm (Fin n)) (m : ℕ) :
    reveal (π * σ) m = (reveal σ m).image π := by
  simp [reveal,image_image,Function.comp_def]

theorem independent_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (S : Finset (Fin n)) :
    0 ≤ independent p S := by
  have := sub_nonneg.mpr hp'
  unfold independent
  positivity

private def bern (p : ℝ) (s : Finset (Fin n)) (f : ℕ → ℝ) :=
  ∑ S ∈ s.powerset, p ^ S.card * (1-p) ^ (s.card-S.card) * f S.card

private theorem bern_insert (p : ℝ) (s : Finset (Fin n)) (e : Fin n) (he : e ∉ s)
    (f : ℕ → ℝ) : bern p (insert e s) f =
      (1-p) * bern p s f + p * bern p s (fun i => f (i+1)) := by
  have h (S : Finset (Fin n)) (hS : S ∈ s.powerset) : e ∉ S :=
    fun h' => he (mem_powerset.mp hS h')
  have hd : Disjoint s.powerset (s.powerset.image (insert e)) := by
    rw [disjoint_left]
    rintro S hS h'
    obtain ⟨T,_,rfl⟩ := mem_image.mp h'
    exact h _ hS (mem_insert_self _ _)
  have hinj : Set.InjOn (insert e) (s.powerset : Set (Finset (Fin n))) := by
    intro S hS T hT heq
    simpa only [erase_insert (h S hS),erase_insert (h T hT)] using
      congrArg (fun U : Finset (Fin n) => U.erase e) heq
  unfold bern
  rw [powerset_insert,sum_union hd,sum_image hinj,card_insert_of_notMem he,mul_sum,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro S hS
    have hle := card_le_card (mem_powerset.mp hS)
    rw [show s.card + 1 - S.card = s.card - S.card + 1 by omega,pow_succ]
    ring
  · apply sum_congr rfl
    intro S hS
    rw [card_insert_of_notMem (h S hS),Nat.add_sub_add_right,pow_succ]
    ring

private theorem bern_sq (p : ℝ) (s : Finset (Fin n)) (a b : ℝ) :
    bern p s (fun i => (a*i+b)^2) = a^2*s.card*p*(1-p) + (a*s.card*p+b)^2 := by
  induction s using Finset.induction_on generalizing b with
  | empty => simp [bern]
  | @insert e s he ih =>
    rw [bern_insert _ _ _ he,ih,card_insert_of_notMem he]
    have eq : (fun i : ℕ => (a*((i+1 : ℕ) : ℝ)+b)^2) =
        fun i : ℕ => (a*i+(a+b))^2 := by
      funext i
      push_cast
      ring
    rw [eq,ih]
    push_cast
    ring

theorem independent_sq (n : ℕ) (p a b : ℝ) :
    (∑ S : Finset (Fin n), independent p S * (a*S.card+b)^2) =
      a^2*n*p*(1-p) + (a*n*p+b)^2 := by
  simpa only [bern,independent,powerset_univ,card_univ,Fintype.card_fin]
    using bern_sq p (univ : Finset (Fin n)) a b

theorem independent_sum (n : ℕ) (p : ℝ) :
    (∑ S : Finset (Fin n), independent p S) = 1 := by
  simpa using independent_sq n p 0 1

/-- Exchangeability permits an independent uniform permutation before reading
off any event. A common deterministic ordering of each observation then
identifies the conditional law given its sizes. -/
private theorem randomize {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (E : Ω → Prop)
    (T : Equiv.Perm (Fin n) → Ω → Ω) (A : Ω → Equiv.Perm (Fin n) → Prop)
    (hT : ∀ π, prob w (fun x => E (T π x)) = prob w E)
    (hA : ∀ x, w x ≠ 0 → ∃ σ, ∀ π, E (T π x) ↔ A x (π * σ)) :
    prob w E = ∑ x, w x * prob uniformOrder (A x) := by
  calc
    _ = ∑ π : Equiv.Perm (Fin n), uniformOrder π * prob w (fun x => E (T π x)) := by
      simp_rw [hT]
      rw [← sum_mul,uniform_sum,one_mul]
    _ = ∑ x, w x * prob uniformOrder (A x) := by
      unfold prob
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      by_cases h : w x = 0
      · simp [h]
      obtain ⟨σ,hσ⟩ := hA x h
      apply Fintype.sum_equiv (Equiv.mulRight σ)
      intro π
      change uniformOrder π * (if E (T π x) then w x else 0) =
        w x * (if A x (π * σ) then uniformOrder (π * σ) else 0)
      simp only [hσ,uniformOrder,mul_ite,mul_zero,mul_comm]

theorem random_prefix (p : ℝ) (E : Finset (Fin n) → Prop) :
    prob (independent p) E =
      ∑ S : Finset (Fin n), independent p S *
        prob uniformOrder (fun π => E (reveal π S.card)) := by
  apply randomize _ _ (fun π S => S.image π)
  · intro π
    apply Fintype.sum_equiv π.finsetCongr
    intro S
    simp [independent,Equiv.finsetCongr_apply,map_eq_image,card_image_of_injective _ π.injective]
  · intro S _
    obtain ⟨σ,hσ⟩ := reveal_order S
    exact ⟨σ,fun π => by rw [reveal_mul,hσ]⟩

theorem joint_prefix {ι : Type} [Fintype ι] {D : ι → ℕ} {u : ι → ℝ}
    {w : (ι → EdgeSet n) → ℝ} (hw : LabelLaw D u w) (E : (ι → EdgeSet n) → Prop) :
    prob w E = ∑ x, w x * prob uniformOrder (fun π : Ordering n =>
      E (fun i => reveal π (x i).card)) := by
  apply randomize _ _ (fun π x i => (x i).image π)
  · intro π
    apply Fintype.sum_equiv ((Equiv.refl ι).arrowCongr π.finsetCongr)
    intro x
    have heq : (Equiv.refl ι).arrowCongr π.finsetCongr x =
        fun i => (x i).image π := by
      funext i
      rw [Equiv.arrowCongr_apply]
      simp only [Function.comp_apply,Equiv.finsetCongr_apply,map_eq_image]
      rfl
    rw [heq,hw.2.2.2.1 π x]
  · intro x h
    obtain ⟨σ,hσ⟩ := hw.2.2.1 x h
    refine ⟨σ,fun π => ?_⟩
    simp_rw [reveal_mul,hσ]

private theorem bern_mono (s : Finset (Fin n)) {p q : ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) (f : ℕ → ℝ) (hf : Monotone f) :
    bern p s f ≤ bern q s f := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [bern]
  | @insert e s he ih =>
    let g (i : ℕ) := f (i+1)
    have h : bern q s f ≤ bern q s g := by
      apply sum_le_sum
      intro S _
      have := hp.trans hpq
      have h' := sub_nonneg.mpr hq
      exact mul_le_mul_of_nonneg_left (hf (Nat.le_succ _)) (by positivity)
    rw [bern_insert _ _ _ he,bern_insert _ _ _ he]
    calc
      _ ≤ (1-p) * bern q s f + p * bern q s g :=
        add_le_add (mul_le_mul_of_nonneg_left (ih f hf) (sub_nonneg.mpr (hpq.trans hq)))
          (mul_le_mul_of_nonneg_left (ih g (fun _ _ h => hf (Nat.succ_le_succ h))) hp)
      _ ≤ (1-q) * bern q s f + q * bern q s g := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr h)]

theorem independent_mono {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1)
    (E : Finset (Fin n) → Prop) (hE : Monotone E) :
    prob (independent p) E ≤ prob (independent q) E := by
  let f (m : ℕ) := prob uniformOrder (fun π => E (reveal π m))
  have hf : Monotone f := by
    intro i j hij
    apply sum_le_sum
    intro π _
    have hu := uniform_nonneg π
    have he : E (reveal π i) → E (reveal π j) := hE (reveal_mono π hij)
    split_ifs <;> first | assumption | exact le_rfl | tauto
  rw [random_prefix,random_prefix]
  simpa only [bern,independent,powerset_univ,card_univ,Fintype.card_fin]
    using bern_mono (univ : Finset (Fin n)) hp hpq hq f hf

end

end CliqueSubdivisions
