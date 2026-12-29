module

public import LastCycles.Trace

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {V : Type} [Fintype V] {n d l r t i I y : ℕ} {G J : Graph V}
  {x h : ℝ} {v w : V}
variable {T U : Stamps V y}
  {b c : Graph V → Stamps V y → ℝ}

lemma run_upper {f g : Graph V → ℝ} (hG : Valid d univ G)
    (h : ∀ J, Valid d univ J → (∀ a b, G a b → J a b) → f J ≤ g J) (t : ℕ) :
    run d f t G ≤ run d g t G := by
  induction t generalizing G with
  | zero => exact h _ hG (fun _ _ => id)
  | succ t ih =>
    rw [run,run]
    split
    · apply div_le_div_of_nonneg_right _ (by positivity)
      apply sum_le_sum
      rintro ⟨v,w⟩ hp
      exact ih (hG.link hp) fun J hJ hr => h J hJ fun _ _ h => hr _ _ (Or.inl h)
    exact ih hG h

lemma traced_sum {A : Type} (d I t : ℕ) (S : Finset A)
    (f : A → Graph V → Stamps V y → ℝ) (G : Graph V) (T : Stamps V y) (x : ℝ) :
    traced d I (fun J U => ∑ a ∈ S, f a J U) t G T x =
      ∑ a ∈ S, traced d I (f a) t G T x := by
  induction t generalizing G T x with
  | zero =>
    simp only [traced]
    split
    · exact run_sum d I (fun a J => f a J T) S _
    rfl
  | succ t ih =>
    simp only [traced]
    split
    · exact run_sum d _ (fun a J => f a J T) S _
    split
    · simp only [ih]
      rw [sum_comm]
      simp only [div_eq_mul_inv,sum_mul]
    rfl

lemma traced_plus (d I t : ℕ) (b c : Graph V → Stamps V y → ℝ)
    (G : Graph V) (T : Stamps V y) (x : ℝ) :
    traced d I (fun J U => b J U + c J U) t G T x =
      traced d I b t G T x + traced d I c t G T x := by
  induction t generalizing G T x with
  | zero =>
    simp only [traced]
    split
    · exact run_plus d I (fun J => b J T) (fun J => c J T) _
    rfl
  | succ t ih =>
    simp only [traced]
    split
    · exact run_plus d _ (fun J => b J T) (fun J => c J T) _
    split
    · simp [ih,sum_add_distrib,add_div]
    rfl

lemma traced_scale (d I t : ℕ) (a : ℝ) (b : Graph V → Stamps V y → ℝ)
    (G : Graph V) (T : Stamps V y) (x : ℝ) :
    traced d I (fun J U => a * b J U) t G T x =
      a * traced d I b t G T x := by
  induction t generalizing G T x with
  | zero =>
    simp only [traced]
    split
    · exact run_scale d I a (fun J => b J T) _
    rfl
  | succ t ih =>
    simp only [traced]
    split
    · exact run_scale d _ a (fun J => b J T) _
    split
    · simp only [ih,← mul_sum,mul_div_assoc]
    rfl

lemma traced_compatible (hG : Valid d univ G)
    (h : ∀ J U, Valid d univ J → (∀ a b, G a b → J a b) →
      (∀ a b, G a b → U a b = T a b) → b J U ≤ c J U) (t I : ℕ) (x : ℝ) :
    traced d I b t G T x ≤ traced d I c t G T x := by
  induction t generalizing G T x with
  | zero =>
    simp only [traced]
    split
    · exact run_upper hG (fun J hj he => h J _ hj he (fun _ _ _ => rfl)) I
    exact h _ _ hG (fun _ _ => id) (fun _ _ _ => rfl)
  | succ t ih =>
    simp only [traced]
    split
    · exact run_upper hG (fun J hj he => h J _ hj he (fun _ _ _ => rfl)) _
    split
    · apply div_le_div_of_nonneg_right _ (by positivity)
      apply sum_le_sum
      rintro ⟨v,w⟩ hp
      refine ih (hG.link hp) ?_ _
      intro J U hJ he ht
      refine h J U hJ (fun _ _ h => he _ _ (Or.inl h)) ?_
      intro a b ha
      exact (ht _ _ (Or.inl ha)).trans (write_old hG.simple (mem_options.mp hp).2.2.2 T x ha)
    exact h _ _ hG (fun _ _ => id) (fun _ _ _ => rfl)

lemma traced_zero (d I t : ℕ) (G : Graph V) (T : Stamps V y) (x : ℝ) :
    traced d I (fun _ _ => 0) t G T x = 0 := by
  simpa using traced_scale d I t 0 (fun _ _ => 0) G T x

lemma traced_const (s : Stage d (I+t) G) (hI : 100*d^2 ≤ I)
    (a : ℝ) (T : Stamps V y) (x : ℝ) :
    traced d I (fun _ _ => a) t G T x = a := by
  induction t generalizing G T x with
  | zero => simp [traced,run_const]
  | succ t ih =>
    rw [traced]
    split
    · exact run_const _ _ _ _
    split
    · have hh (p : V × V) (hp : p ∈ options d univ G) :
          traced d I (fun _ _ => a) t (link G p.1 p.2) (write T x p.1 p.2)
            (x+stepSize d G) = a :=
        ih (s.next (hI.trans (Nat.le_add_right _ _)) hp) _ _
      rw [sum_congr rfl hh,sum_const,nsmul_eq_mul, mul_div_cancel_left₀ _ s.card_pos.ne']
    rfl

lemma traced_mono (hG : Valid d univ G)
    (h : ∀ J U, Valid d univ J → b J U ≤ c J U) (t I : ℕ)
    (T : Stamps V y) (x : ℝ) : traced d I b t G T x ≤ traced d I c t G T x :=
  traced_compatible hG (fun J U hJ _ _ => h J U hJ) t I x

end LastCycles
