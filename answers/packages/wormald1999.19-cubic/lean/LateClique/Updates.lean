module

public import LateClique.Occupancy

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {n L t b d i j W : ℕ} {ω : Drawing n L} {p : Slot L} {v : Fin n}

def uniformMean {A : Type} [Fintype A] (f : A → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card A

lemma mean_mono {A : Type} [Fintype A] {f g : A → ℝ} (h : ∀ x, f x ≤ g x) :
    uniformMean f ≤ uniformMean g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun _ _ => h _)) (by positivity)

lemma mean_nonneg {A : Type} [Fintype A] {f : A → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ uniformMean f := div_nonneg (sum_nonneg (fun x _ => h x)) (by positivity)

lemma mean_const {A : Type} [Fintype A] [Nonempty A] (c : ℝ) :
    uniformMean (fun _ : A => c) = c := by
  rw [uniformMean,sum_const,nsmul_eq_mul,card_univ,mul_comm,mul_div_cancel_right₀]
  exact_mod_cast Fintype.card_pos.ne'

lemma mean_scale {A : Type} [Fintype A] (c : ℝ) (f : A → ℝ) :
    uniformMean (fun x => c * f x) = c * uniformMean f := by
  rw [uniformMean,uniformMean,← mul_sum,mul_div_assoc]

lemma mean_add {A : Type} [Fintype A] (f g : A → ℝ) :
    uniformMean (fun x => f x + g x) = uniformMean f + uniformMean g := by
  rw [uniformMean,uniformMean,uniformMean,sum_add_distrib,add_div]

lemma mean_sum {A B : Type} [Fintype A] (S : Finset B) (f : B → A → ℝ) :
    uniformMean (fun x => ∑ b ∈ S, f b x) = ∑ b ∈ S, uniformMean (f b) := by
  simp only [uniformMean,div_eq_mul_inv]
  rw [sum_comm,sum_mul]

lemma mean_comm {A B : Type} [Fintype A] [Fintype B] (f : A → B → ℝ) :
    uniformMean (fun x => uniformMean (f x)) =
      uniformMean (fun y => uniformMean (fun x => f x y)) := by
  simp only [uniformMean,div_eq_mul_inv,← sum_mul]
  rw [sum_comm,mul_right_comm]

def swapInput (p : Slot L) : Equiv.Perm (Drawing n L × Fin n) :=
  (show Function.Involutive (fun q : Drawing n L × Fin n =>
    (Function.update q.1 p q.2,q.1 p)) from by
      rintro ⟨f,v⟩
      simp [Function.update_idem]).toPerm

lemma uniform_update (hn : 0 < n) (p : Slot L) (f : Drawing n L → ℝ) :
    uniformMean f =
      uniformMean (fun ω : Drawing n L => uniformMean fun x => f (Function.update ω p x)) := by
  have h : ∑ (ω : Drawing n L), ∑ x : Fin n, f ω =
      ∑ ω : Drawing n L, ∑ x : Fin n, f (Function.update ω p x) := by
    rw [← Fintype.sum_prod_type fun q : Drawing n L × Fin n => f q.1,
      ← Fintype.sum_prod_type fun q : Drawing n L × Fin n => f (Function.update q.1 p q.2)]
    exact (Equiv.sum_comp (swapInput p) (fun q => f q.1)).symm
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,← mul_sum] at h
  simp only [uniformMean,div_eq_mul_inv,Fintype.card_fin,← sum_mul,← h]
  have hp : (n:ℝ) ≠ 0 := by positivity
  field_simp

def updatePair (ω : Drawing n L) (a : Fin L) (x y : Fin n) :=
  Function.update (Function.update ω (a,false) x) (a,true) y

lemma uniform_pair (hn : 0 < n) (a : Fin L) (f : Drawing n L → ℝ) :
    uniformMean f = uniformMean (fun ω => uniformMean fun x =>
      uniformMean fun y => f (updatePair ω a x y)) := by
  rw [uniform_update hn (a,true) f,uniform_update hn (a,false)]
  rfl

lemma update_agree (ω : Drawing n L) (p : Slot L) (x : Fin n) :
    agree (Function.update ω p x) ω (position p) := by
  intro q hq
  have hne : q ≠ p := by rintro rfl; omega
  rw [Function.update_of_ne hne]

lemma updatePair_agree (ω : Drawing n L) (a : Fin L) (x y : Fin n) :
    agree (updatePair ω a x y) ω (2*a.val) := by
  intro p hp
  have hn : p ≠ (a,false) := by rintro rfl; simp at hp
  have hn' : p ≠ (a,true) := by rintro rfl; simp at hp
  rw [updatePair,Function.update_of_ne hn',Function.update_of_ne hn]

@[simp] lemma update_left (ω : Drawing n L) (a : Fin L) (x y : Fin n) :
    updatePair ω a x y (a,false) = x := by simp [updatePair]

@[simp] lemma update_right (ω : Drawing n L) (a : Fin L) (x y : Fin n) :
    updatePair ω a x y (a,true) = y := by simp [updatePair]

end LateClique
