module

public import FiberBound.VAlarms
public import FiberBound.VAverage

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Virtual

namespace Phase

open Label Model

variable {A H Ω I : Type} [Fintype Ω] [Fintype I] [DecidableEq I] {B : Window A}
  {n : ℕ} [NeZero n]

lemma zero_mean (j : I) :
    (∑ ω : Extended Ω I n, bit (ω.2 j = 0)) = (Fintype.card (Extended Ω I n) : ℝ) / n := by
  let τ : ZMod n → Equiv.Perm (Extended Ω I n) :=
    fun a => (Equiv.refl Ω).prodCongr (Equiv.addRight (fun _ : I => a))
  have h (a : ZMod n) : ∑ ω, bit ((τ a ω).2 j = 0) =
      ∑ ω : Extended Ω I n, bit (ω.2 j = 0) :=
    Equiv.sum_comp (τ a) (fun ω => bit (ω.2 j = 0))
  have hsum (ω : Extended Ω I n) : ∑ a, bit ((τ a ω).2 j = 0) = 1 := by
    change (∑ a : ZMod n, bit (ω.2 j + a = 0)) = 1
    have ha (a : ZMod n) : ω.2 j + a = 0 ↔ a = -(ω.2 j) := by rw [add_comm,add_eq_zero_iff_eq_neg]
    simp [bit,ha]
  have ht := sum_congr (s₁ := univ) rfl (fun a _ => h a)
  rw [sum_comm] at ht
  simp only [hsum,sum_const,card_univ,nsmul_eq_mul,mul_one,ZMod.card] at ht
  exact (eq_div_iff (by exact_mod_cast NeZero.ne n)).mpr (by rw [mul_comm]; exact ht.symm)

variable [Fintype A] [Fintype H]
  {R : Site A H → Site A H → Prop} {G : Type} [Group G] {e : G ≃ Site A H} {S : Finset G}

abbrev Lift (Ω : Type) (B : Window A) (H : Type) (n : ℕ) := Extended Ω (Slot B H) n

omit [Fintype A] in
lemma alarm_sum (M : Model B H (Lift Ω B H n) n) (hc : M.clock = Prod.snd) (a : Alarm B H) :
    (∑ ω, bit (M.ring ω a)) = (Fintype.card (Lift Ω B H n) : ℝ) / n := by
  unfold ring
  rw [hc]
  exact (Equiv.sum_comp (M.act (a.1.val⁻¹ * a.2.1.val)) (fun ω => bit (ω.2 a.2.2 = 0))).trans
    (zero_mean (n := n) (Ω := Ω) a.2.2)

lemma lifted_sum (f : Tag B H → ℝ) (M : Model B H (Lift Ω B H n) n)
    (w : Tag B H → ℚ) (T : Ω → Tag B H) (hT : M.tag = T ∘ Prod.fst)
    (h : ∀ f : Tag B H → ℝ, (∑ x, f (T x)) =
      (Fintype.card Ω:ℝ) * ∑ s, (w s:ℝ) * f s) :
    (∑ ω, f (M.tag ω)) =
      (Fintype.card (Lift Ω B H n) : ℝ) * ∑ s, (w s:ℝ) * f s := by
  rw [hT,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  simp only [Function.comp_apply,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  rw [h f,mul_left_comm,mul_assoc]


lemma distribute {h N n : ℝ} (hh : 0 < h) (hN : 0 < N) (hn : 0 < n)
    {s z c a : ℝ} (ht : N * s ≤ z + c * (a * (N / n))) :
    s / h - (c * a / h) / n ≤ z / (h * N) := by
  field_simp at ht ⊢
  linarith

lemma estimate [Nonempty H] [Nonempty Ω] [Fact (1 < n)]
    (he : treeChart R e S) (hb : covers R B)
    (M : Model B H (Lift Ω B H n) n) (hc : M.clock = Prod.snd)
    (w : Tag B H → ℚ) (T : Ω → Tag B H) (hT : M.tag = T ∘ Prod.fst)
    (h : ∀ f : Tag B H → ℝ, (∑ x, f (T x)) =
      (Fintype.card Ω:ℝ) * ∑ s, (w s:ℝ) * f s) :
    ∃ z ∈ periodic R e, value R (B := B) (fun s => w s) -
      (ceiling B H * Fintype.card (Alarm B H) / Fintype.card H) / n ≤ z := by
  refine ⟨_,Period.liftPeriodic he M.assign M.valid M.covariance,?_⟩
  have ha := sum_le_sum (s := univ) (fun ω _ => M.error he hb ω)
  rw [lifted_sum (fun s => (reward R s:ℝ)) M w T hT h,sum_add_distrib,← mul_sum] at ha
  have hq : 0 < (Fintype.card (Lift Ω B H n) : ℝ) := by positivity
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  refine distribute (by positivity) hq hn ?_
  rw [sum_comm] at ha
  simp only [alarm_sum M hc,sum_const,card_univ,nsmul_eq_mul] at ha
  exact ha

lemma tolerance (D ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 1 < n ∧ D / n < ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (D / ε) 1)
  have hd : D / ε < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hn' : (1 : ℝ) < n := lt_of_le_of_lt (le_max_right _ _) hn
  exact ⟨n,by exact_mod_cast hn',
    (div_lt_iff₀ (by linarith : 0 < (n:ℝ))).mpr
      (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hd)⟩

lemma realize (n : ℕ) [NeZero n] (w : Tag B H → ℚ) (p : A → Tag B H → Tag B H → ℚ)
    (hp : balanced (fun s => (w s:ℝ)) (fun a s t => (p a s t:ℝ))) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
      (T : Ω → Tag B H) (M : Model B H (Lift Ω B H n) n),
      M.tag = T ∘ Prod.fst ∧ M.clock = Prod.snd ∧
      ∀ f : Tag B H → ℝ, (∑ x, f (T x)) =
        (Fintype.card Ω:ℝ) * ∑ s, (w s:ℝ) * f s := by
  obtain ⟨hw,hw',hp,hm,hr,hc⟩ := hp
  obtain ⟨Ω,f,hΩ,T,σ,hσ,hT⟩ := FiniteModel.frequencies w p hw hw' hp hr hc
  have hh : ∀ a ω, linkedTags (a,true) (T ω) (T (σ a ω)) :=
    fun a ω => by_contra fun hn => (hσ a ω).ne' (hm _ _ _ hn)
  obtain ⟨M,ht,hc'⟩ := Phase.build n T σ hh
  exact ⟨Ω,f,hΩ,T,M,ht,hc',hT⟩

end Phase

open Phase

/-- Integer edge frequencies with modular phases yield finite periodic partitions.
Averaging over cosets restores invariance under the full Cayley group. -/
theorem phaseCut {A H G : Type} [Fintype A] [Fintype H] [Group G]
    (R : Site A H → Site A H → Prop) (e : G ≃ Site A H) (S : Finset G)
    (he : treeChart R e S) (B : Window A) (hb : covers R B)
    (w : Tag B H → ℚ) (p : A → Tag B H → Tag B H → ℚ)
    (hp : balanced (fun s => (w s:ℝ)) (fun a s t => (p a s t:ℝ)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ z ∈ periodic R e, value R (B := B) (fun s => w s) - ε < z := by
  let _ : Nonempty H := ⟨(e 1).2⟩
  let D := Model.ceiling B H * Fintype.card (Alarm B H) / Fintype.card H
  obtain ⟨n,hn,hlt⟩ := tolerance D ε hε
  let _ : Fact (1 < n) := ⟨hn⟩
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨Ω,f,hΩ,T,M,ht,hc,hT⟩ := realize n w p hp
  obtain ⟨z,hz,hle⟩ := estimate he hb M hc w T ht hT
  exact ⟨z,hz,lt_of_lt_of_le (sub_lt_sub_left hlt _) hle⟩

end Virtual

end FiberBound
