module

public import LastCycles.PatSum
public import LastCycles.ODE

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {A B : Type} {E : Finset (A × A)} {H : Finset (B × B)}
  {q : A → ℕ} {p : B → ℕ} {d : ℕ} {x : ℝ}
variable [Fintype A] [Fintype B]
  {R T : Profile A} {U : Profile B} {F : Profile (A ⊕ B)}

lemma scalar_unique {f g b : ℝ → ℝ} {c : ℝ}
    (he : f 0 = g 0) (hf : ∀ x, 0 ≤ x → HasDerivAt f (-c*f x+b x) x)
    (hg : ∀ x, 0 ≤ x → HasDerivAt g (-c*g x+b x) x) (hx : 0 ≤ x) :
    f x = g x := by
  let v := fun t => exp (c*t) * (f t - g t)
  have hv (t : ℝ) (ht : 0 ≤ t) : HasDerivAt v 0 t := by
    have hm := ((hasDerivAt_id' t).const_mul c).exp.mul ((hf t ht).sub (hg t ht))
    exact hm.congr_deriv (by simp only [Pi.sub_apply]; ring)
  rcases hx.eq_or_lt with h|h
  · exact h ▸ he
  obtain ⟨a,_,ha⟩ := exists_hasDerivAt_eq_slope v (fun _ => 0) h
    (fun t ht => (hv t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => hv t ht.1.le)
  rw [eq_div_iff (sub_pos.mpr h).ne'] at ha
  simp only [v,he,sub_self,mul_zero,sub_zero,zero_mul] at ha
  exact sub_eq_zero.mp ((mul_eq_zero.mp ha.symm).resolve_left (Real.exp_pos _).ne')

lemma flow.unique (hr : flow d R) (ht : flow d T)
    (E : Finset (A × A)) (q : A → ℕ) (hx : 0 ≤ x) :
    R E q x = T E q x := by
  induction hu : room d q using Nat.strong_induction_on generalizing E q x with
  | ind n ih =>
    by_cases h : ∀ a, q a ≤ d
    · refine scalar_unique ((hr E q).1.trans (ht E q).1.symm)
        (b:=input R d E q) (fun _ hz => hr.diff _ _ hz) ?_ hx
      intro y hy
      refine (ht.diff E q hy).congr_deriv ?_
      unfold input
      have h₁ (a : A) (_ : a ∈ charged q) : T E (raise q a) y = R E (raise q a) y :=
        (ih _ ((room_raise h a).trans_eq hu) E _ hy rfl).symm
      have h₂ (e : A × A) (_ : e ∈ E) :
          T (E.erase e) (reserve q e) y = R (E.erase e) (reserve q e) y :=
        (ih _ ((room_reserve h e).trans_eq hu) _ _ hy rfl).symm
      rw [sum_congr rfl h₁,sum_congr rfl h₂]
    rw [hr.zero E h,ht.zero E h]

lemma input_split
    (hr : ∀ E' H' q' p', room d q' + room d p' < room d q + room d p →
      F (direct E' H') (Sum.elim q' p') x = R E' q' x * U H' p' x)
    (hq : ∀ a, q a ≤ d) (hp : ∀ b, p b ≤ d)
    (E : Finset (A × A)) (H : Finset (B × B)) :
    input F d (direct E H) (Sum.elim q p) x =
      input R d E q x * U H p x + R E q x * input U d H p x := by
  have h₁ (a) : F (direct E H) (Sum.elim (raise q a) p) x =
      R E (raise q a) x * U H p x :=
    hr _ _ _ _ (Nat.add_lt_add_right (room_raise hq a) _)
  have h₂ (b) : F (direct E H) (Sum.elim q (raise p b)) x =
      R E q x * U H (raise p b) x :=
    hr _ _ _ _ (Nat.add_lt_add_left (room_raise hp b) _)
  have h₃ (e) : F (direct (E.erase e) H) (Sum.elim (reserve q e) p) x =
      R (E.erase e) (reserve q e) x * U H p x :=
    hr _ _ _ _ (Nat.add_lt_add_right (room_reserve hq e) _)
  have h₄ (e) : F (direct E (H.erase e)) (Sum.elim q (reserve p e)) x =
      R E q x * U (H.erase e) (reserve p e) x :=
    hr _ _ _ _ (Nat.add_lt_add_left (room_reserve hp e) _)
  have dl (a : A × A) (inst : DecidableEq ((A ⊕ B) × (A ⊕ B))) :
      @Finset.erase _ inst (direct E H) (eL A B a) = direct (E.erase a) H := by
    rw [← erase_direct_L]
    congr 1
    exact Subsingleton.elim _ _
  have dr (b : B × B) (inst : DecidableEq ((A ⊕ B) × (A ⊕ B))) :
      @Finset.erase _ inst (direct E H) (eR A B b) = direct E (H.erase b) := by
    rw [← erase_direct_R]
    congr 1
    exact Subsingleton.elim _ _
  unfold input
  rw [charged_elim,sum_disjSum,direct_sum]
  simp only [raiseL,raiseR,dl,dr,reserveL,reserveR,
    h₁,h₂,h₃,h₄,← sum_mul,← mul_sum]
  ring

lemma flow.product (hr : flow d R) (hs : flow d U) (hf : flow d F)
    (E : Finset (A × A)) (H : Finset (B × B)) (q : A → ℕ) (p : B → ℕ)
    (hx : 0 ≤ x) : F (direct E H) (Sum.elim q p) x = R E q x * U H p x := by
  induction ht : room d q + room d p using Nat.strong_induction_on
      generalizing E H q p x with
  | ind n ih =>
    by_cases hq : ∀ a, q a ≤ d
    · by_cases hp : ∀ b, p b ≤ d
      · change _ = (R E q * U H p) x
        refine scalar_unique ?_ (fun _ hz => hf.diff _ _ hz) ?_ hx
        · rw [Pi.mul_apply,hr.start _ hq,hs.start _ hp,
            hf.start _ (charge_split.mpr ⟨hq,hp⟩)]
          simp only [direct_empty]
          split_ifs <;> simp_all only [and_true,and_false,not_true_eq_false,
            not_false_eq_true,zero_mul,one_mul,mul_zero]
        intro y hy
        refine ((hr.diff E q hy).mul (hs.diff H p hy)).congr_deriv ?_
        have hh := input_split (F:=F) (R:=R) (U:=U) (x:=y)
          (fun _ _ _ _ h => ih _ (h.trans_eq ht) _ _ _ _ hy rfl) hq hp E H
        rw [hh,charged_elim,card_disjSum,Nat.cast_add,Pi.mul_apply]
        ring
      rw [hs.zero H hp,hf.zero _ (fun h => hp (charge_split.mp h).2),mul_zero]
    rw [hr.zero E hq,hf.zero _ (fun h => hq (charge_split.mp h).1),zero_mul]

lemma profile_join (hd : 1 ≤ d) (E : Finset (A × A)) (H : Finset (B × B)) (hx : 0 ≤ x) :
    profile d (direct E H) (fun _ => 0) x =
      profile d E (fun _ => 0) x * profile d H (fun _ => 0) x := by
  have ht : (fun _ : A ⊕ B => (0:ℕ)) = Sum.elim (fun _ => 0) (fun _ => 0) := by
    funext a; cases a <;> rfl
  rw [ht]
  exact flow.product (profile_flow hd) (profile_flow hd) (profile_flow hd) _ _ _ _ hx

lemma profile_blank (hd : 1 ≤ d) (hx : 0 ≤ x) :
    profile d (∅ : Finset (A × A)) (fun _ => 0) x = 1 := by
  have h := profile_flow (A:=A) hd
  have hc : charged (fun _ : A => 0) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ h => (Nat.lt_irrefl _) ((mem_filter.mp h).2)
  refine scalar_unique (g:=fun _ => 1) ?_ (fun _ hz => h.diff _ _ hz) ?_ hx
  · rw [h.start _ (fun _ => Nat.zero_le d),ite_eq_left rfl]
  intro y _
  simp only [input,hc,card_empty,Nat.cast_zero,neg_zero,zero_mul,sum_empty,mul_zero,add_zero]
  exact hasDerivAt_const _ _

end LastCycles
