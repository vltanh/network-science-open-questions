module

public import Pendant.Projection

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Pendant

variable {X : Type} {V : Type} [Fintype V] [DecidableEq V]

private lemma scalar_step (N P h r Z Q S E D a : ℝ)
    (hN : 0 < N) (hP : 0 ≤ P) (hh : 0 ≤ h) (hr : 2 ≤ r)
    (hS : 0 ≤ S) (hb : r*h*N ≤ P+(r-1)*N)
    (hc : N*Z ≤ (N-P)*S + N*D) (hu : P*Z ≤ Q^2 + P*D)
    (hq : Q^2 ≤ (P+(r-1)*N)*(E+r*h*N*a^2)) :
    h*((r-1)*S+Z-E) ≤ (r-1)*S+r*h^2*N*a^2+h*D := by
  let T := P+(r-1)*N
  have h1 : 0 < r-1 := by linarith
  have hp : 0 < T := add_pos_of_nonneg_of_pos hP (mul_pos h1 hN)
  have hbound : T*(Z-E) ≤ (r-1)*(N-P)*S + T*(D+r*h*N*a^2) := by
    unfold T
    linarith only [mul_le_mul_of_nonneg_left hc h1.le,hu,hq]
  have hc' : h*(N-P) ≤ (1-h)*T := by
    unfold T
    linarith only [hb]
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_left hbound hh,
    mul_le_mul_of_nonneg_left hc' (mul_nonneg h1.le hS)]

private lemma slice_variance (S : Finset X) (p : X → Prop) [DecidablePred p]
    (f : X → ℝ) (m : ℝ) (hS : 0 < (S.card : ℝ)) (hf : ∑ A ∈ S, f A = 0) :
    let P : ℝ := (S.filter p).card
    let N : ℝ := S.card
    let Q := ∑ A ∈ S.filter p, f A
    let Z := ∑ A ∈ S.filter p, f A ^ 2
    let D := ∑ A ∈ S.filter p, (f A-m)^2
    N*Z ≤ (N-P)*(∑ A ∈ S, f A ^ 2) + N*D ∧ P*Z ≤ Q^2 + P*D := by
  let P : ℝ := (S.filter p).card
  let N : ℝ := S.card
  let Q := ∑ A ∈ S.filter p, f A
  let Z := ∑ A ∈ S.filter p, f A ^ 2
  let D := ∑ A ∈ S.filter p, (f A-m)^2
  have he : D = Z - 2*m*Q + P*m^2 := by
    simp only [D,Z,Q,P,sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,
      sum_const,nsmul_eq_mul]
    ring
  have hupper : P*Z ≤ Q^2 + P*D := by
    rw [he]
    linarith only [sq_nonneg (Q-P*m)]
  refine ⟨?_,hupper⟩
  by_cases hP : P = 0
  · have hempty : S.filter p = ∅ := card_eq_zero.mp (by unfold P at hP; exact_mod_cast hP : (S.filter p).card = 0)
    simp only [hempty,card_empty,Nat.cast_zero,sum_empty,mul_zero,sub_zero,add_zero]
    exact mul_nonneg hS.le (sum_nonneg fun _ _ => sq_nonneg _)
  have hp : 0 < P := lt_of_le_of_ne (by unfold P; positivity) (Ne.symm hP)
  let y := fun A => (if p A then N else 0) - P
  have hy : (∑ A ∈ S, y A * f A) = N*Q := by
    simp only [y,Q,sub_mul,ite_mul,zero_mul,sum_sub_distrib,← mul_sum,hf,
      mul_zero,sub_zero,← sum_filter]
  have hnorm : (∑ A ∈ S, y A ^ 2) = N*P*(N-P) := by
    rw [← sum_filter_add_sum_filter_not S p]
    have hx : (∑ A ∈ S.filter p, y A ^ 2) = P * (N-P)^2 := by
      rw [sum_congr (g := fun _ => (N-P)^2) rfl (fun A hA => by
        simp only [y,ite_eq_left (mem_filter.mp hA).2]),sum_const,nsmul_eq_mul]
    have hx' : (∑ A ∈ S.filter (fun A => ¬ p A), y A ^ 2) = (N-P) * P^2 := by
      have hcard : ((S.filter (fun A => ¬ p A)).card : ℝ) = N-P := by
        have hs := card_filter_add_card_filter_not (s := S) p
        rw [eq_sub_iff_add_eq,add_comm]
        unfold P N
        exact_mod_cast hs
      rw [sum_congr (g := fun _ => P^2) rfl (fun A hA => by
        simp [y,(mem_filter.mp hA).2]),sum_const,nsmul_eq_mul,hcard]
    rw [hx,hx']
    ring
  have hq := sum_mul_sq_le_sq_mul_sq S y f
  rw [hy,hnorm] at hq
  apply le_of_mul_le_mul_left _ (mul_pos hS hp)
  change N*P*(N*Z) ≤ N*P*((N-P)*(∑ A ∈ S, f A ^ 2) + N*D)
  linarith only [hq,mul_le_mul_of_nonneg_left hupper (sq_nonneg N)]

private lemma extra_cauchy (S : Finset X) (f w : X → ℝ) (d a : ℝ)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hd : 0 ≤ d) :
    (d*a + ∑ x ∈ S, w x * f x)^2 ≤
      (d + ∑ x ∈ S, w x) * ((∑ x ∈ S, w x * f x ^ 2) + d*a^2) := by
  let W : Option X → ℝ := fun i => i.elim d w
  let F : Option X → ℝ := fun i => i.elim a f
  have h (i : Option X) (hi : i ∈ S.insertNone) : 0 ≤ W i := by
    cases i with
    | none => exact hd
    | some x => exact hw x (some_mem_insertNone.mp hi)
  have hsq := sum_sq_le_sum_mul_sum_of_sq_le_mul S.insertNone
    (r := fun i => W i * F i) (f := W) (g := fun i => W i * F i ^ 2)
    h (fun i hi => mul_nonneg (h i hi) (sq_nonneg _)) (fun i _ => by
      apply le_of_eq; ring)
  rw [add_comm _ (d*a^2)]
  simpa only [sum_insertNone,W,F,Option.elim] using hsq

lemma siteTotal_inter (r : ℕ) (f : Finset V → ℝ) (H : Finset V) :
    (∑ A ∈ layer V r, ((A ∩ H).card : ℝ) * f A) = ∑ i ∈ H, siteTotal r f i := by
  simp only [siteTotal,sum_filter]
  rw [sum_comm (s := H)]
  apply sum_congr rfl
  intro A _
  rw [sum_ite_mem,inter_comm H A,sum_const,nsmul_eq_mul]

lemma sum_high (r : ℕ) (f : Finset V → ℝ) (H : Finset V) (a : ℝ)
    (hr : 0 < r) (hn : r < Fintype.card V) (ha : ∑ i ∈ H, siteMean r f i = H.card * a) :
    (∑ A ∈ layer V r, ((A ∩ H).card : ℝ) * f A) =
      r * ((H.card:ℝ)/Fintype.card V) * (layer V r).card * a := by
  rw [siteTotal_inter]
  simp_rw [siteMean_mul _ _ hn]
  rw [← mul_sum,ha]
  have hp : (0:ℝ) < Fintype.card V := by exact_mod_cast Nat.zero_lt_of_lt hn
  field_simp
  linarith only [congrArg (fun t : ℝ => t*H.card*a) (siteCount_identity r hr hn)]

/-- A bound using the mass on the slice contained in H. See `lem:scalar`. -/
theorem scalar {V : Type} [Fintype V] [DecidableEq V] (r : ℕ)
    (f : Finset V → ℝ) (H : Finset V) (a m : ℝ)
    (hr : 2 ≤ r) (hn : r < Fintype.card V) (hf : ∑ A ∈ layer V r, f A = 0)
    (ha : ∑ i ∈ H, siteMean r f i = H.card * a) :
    let h := (H.card:ℝ) / Fintype.card V
    h * (∑ A ∈ layer V r, ((A ∩ H).card : ℝ) * f A ^ 2) ≤
      ((r:ℝ) - 1) * (∑ A ∈ layer V r, f A ^ 2) +
      r*h^2*(layer V r).card*a^2 + h * ∑ A ∈ (layer V r).filter (· ⊆ H), (f A - m)^2 := by
  let S := layer V r
  let T := S.filter (· ⊆ H)
  let h := (H.card:ℝ) / Fintype.card V
  let N := (S.card:ℝ)
  let X := fun A : Finset V => ((A ∩ H).card : ℝ)
  let L := fun A : Finset V => (r:ℝ)-1-X A + if A ⊆ H then 1 else 0
  have hN : 0 < N := by
    unfold N S layer
    rw [card_powersetCard,card_univ]
    exact_mod_cast Nat.choose_pos hn.le
  have hp : (0:ℝ) < Fintype.card V := by exact_mod_cast Nat.zero_lt_of_lt hn
  have hh : 0 ≤ h := div_nonneg (by positivity) hp.le
  have hr' : 0 < r := by omega
  have hL (A : Finset V) (ha : A ∈ S) : 0 ≤ L A := by
    have hc := mem_layer.mp ha
    by_cases hs : A ⊆ H
    · simp [L,X,hs,hc]
    · have hi : (A ∩ H).card < r := by
        rw [← hc]
        apply card_lt_card
        exact ⟨inter_subset_left, fun h => hs (Subset.trans h inter_subset_right)⟩
      have hi' : ((A ∩ H).card:ℝ)+1 ≤ r := by exact_mod_cast hi
      simp only [L,X,ite_eq_right hs]
      linarith only [hi']
  have sumL (g : Finset V → ℝ) : (∑ A ∈ S, L A * g A) =
      ((r:ℝ)-1)*(∑ A ∈ S, g A) + (∑ A ∈ T, g A) - ∑ A ∈ S, X A * g A := by
    simp only [T,L,add_mul,sub_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,
      sum_sub_distrib,← mul_sum,sum_filter]
    ring
  have hs : ∑ A ∈ S, X A = r*h*N := by
    have hu : (∑ A ∈ layer V r, ((A ∩ H).card:ℝ)) = H.card * siteCount V r := by
      have hx := siteTotal_inter r (fun _ => 1) H
      simpa only [mul_one,siteTotal,sum_const,nsmul_eq_mul,site_card r hr'] using hx
    change (∑ A ∈ layer V r, ((A ∩ H).card:ℝ)) = r*((H.card:ℝ)/Fintype.card V)*N
    rw [hu]
    unfold N S
    field_simp
    linarith only [congrArg (fun t : ℝ => t*H.card) (siteCount_identity r hr' hn)]
  have hs1 : r*h*N + (∑ A ∈ S, L A) = T.card + ((r:ℝ)-1)*N := by
    have h1 := sumL (fun _ => 1)
    simp only [mul_one,sum_const,nsmul_eq_mul,hs] at h1
    unfold N at *
    linarith only [h1]
  have hsum : ∑ A ∈ S, X A*f A = r*h*N*a := sum_high r f H a hr' hn ha
  have hs2 : r*h*N*a + (∑ A ∈ S, L A * f A) = ∑ A ∈ T, f A := by
    rw [sumL,hsum,show ∑ A ∈ S, f A = 0 from hf]
    ring
  have hc := extra_cauchy S f L (r*h*N) a hL (by positivity)
  rw [hs1,hs2] at hc
  have hb : r*h*N ≤ T.card + ((r:ℝ)-1)*N := by
    rw [← hs1]
    exact le_add_of_nonneg_right (sum_nonneg hL)
  obtain ⟨hd,hz⟩ := slice_variance S (· ⊆ H) f m hN hf
  have hsq := sumL (fun A => f A ^ 2)
  have heq : (∑ A ∈ S, X A*f A ^ 2) = ((r:ℝ)-1)*(∑ A ∈ S, f A ^ 2) +
      (∑ A ∈ T, f A ^ 2) - ∑ A ∈ S, L A * f A ^ 2 := by linarith only [hsq]
  change h * (∑ A ∈ S, X A * f A ^ 2) ≤ _
  rw [heq]
  exact scalar_step N T.card h r _ _ _ _ _ a hN (Nat.cast_nonneg T.card) hh (by exact_mod_cast hr)
    (sum_nonneg fun _ _ => sq_nonneg _) hb hd hz hc

end Pendant
