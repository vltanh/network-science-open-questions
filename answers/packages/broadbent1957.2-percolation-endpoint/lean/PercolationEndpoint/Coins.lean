module

public import PercolationEndpoint.Weights
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

open Finset Filter Topology

namespace PercolationEndpoint

variable {n : ℕ} {p : ℝ}

lemma cons_le {x y : Bool} {u v : Fin n → Bool} (h : x ≤ y) (h' : u ≤ v) :
    (Fin.cons x u : Fin (n+1) → Bool) ≤ Fin.cons y v := by
  intro i
  cases i using Fin.cases with
  | zero => simpa using h
  | succ i => simpa using h' i

lemma coin_mono (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {f g : (Fin n → Bool) → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    coinMean p n f ≤ coinMean p n g := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    rw [coinMean, coinMean]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih fun _ ↦ h _) (sub_nonneg.mpr hp.2))
      (mul_le_mul_of_nonneg_left (ih fun _ ↦ h _) hp.1)

lemma coin_const (p a : ℝ) (n : ℕ) : coinMean p n (fun _ ↦ a) = a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [coinMean, ih]; ring

lemma bernoulli_step {a b c d e f p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hab : b ≤ a) (hcd : d ≤ c) (he : a*c ≤ e) (hf : b*d ≤ f) :
    ((1-p)*a+p*b)*((1-p)*c+p*d) ≤ (1-p)*e + p*f := by
  have h0 := sub_nonneg.mpr hp.2
  calc
    _ ≤ ((1-p)*a+p*b)*((1-p)*c+p*d) + p*(1-p)*(a-b)*(c-d) :=
      le_add_of_nonneg_right (mul_nonneg (mul_nonneg (mul_nonneg hp.1 h0)
        (sub_nonneg.mpr hab)) (sub_nonneg.mpr hcd))
    _ = (1-p)*(a*c)+p*(b*d) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left he h0) (mul_le_mul_of_nonneg_left hf hp.1)

theorem harris (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {f g : (Fin n → Bool) → ℝ} (hf : Antitone f) (hg : Antitone g) :
    coinMean p n f * coinMean p n g ≤ coinMean p n (fun ω ↦ f ω * g ω) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [coinMean, coinMean, coinMean]
    apply bernoulli_step hp
    · exact coin_mono hp fun _ ↦ hf (cons_le (Bool.false_le _) le_rfl)
    · exact coin_mono hp fun _ ↦ hg (cons_le (Bool.false_le _) le_rfl)
    · exact ih (fun _ _ h ↦ hf (cons_le le_rfl h)) (fun _ _ h ↦ hg (cons_le le_rfl h))
    · exact ih (fun _ _ h ↦ hf (cons_le le_rfl h)) (fun _ _ h ↦ hg (cons_le le_rfl h))

theorem harris_family {I : Type*} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (s : Finset I) (F : I → (Fin n → Bool) → ℝ)
    (hf : ∀ i ∈ s, Antitone (F i)) (h0 : ∀ i ∈ s, ∀ ω, 0 ≤ F i ω) :
    ∏ i ∈ s, coinMean p n (F i) ≤ coinMean p n (fun ω ↦ ∏ i ∈ s, F i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coin_const]
  | @insert i s hi ih =>
    have sub := subset_insert i s
    have hi0 := h0 i (mem_insert_self _ _)
    have hci : 0 ≤ coinMean p n (F i) := by
      exact (coin_const p 0 n).symm.le.trans (coin_mono hp hi0)
    have ht : Antitone (fun ω ↦ ∏ j ∈ s, F j ω) := by
      intro u v h
      exact prod_le_prod₀ (fun j hj ↦ h0 j (sub hj) v) (fun j hj ↦ hf j (sub hj) h)
    simp only [prod_insert hi]
    refine le_trans (mul_le_mul_of_nonneg_left
      (ih (fun j hj ↦ hf j (sub hj)) (fun j hj ↦ h0 j (sub hj))) hci) ?_
    exact harris hp (hf i (mem_insert_self _ _)) ht

variable {V I : Type*} {w : V → I → ℝ} {dest : V → I → V} {u : V → ℕ → ℝ}

lemma cylinder_union (hp : p ∈ Set.Ico (0 : ℝ) 1)
    (hw : ∀ x i, w x i ∈ Set.Icc (0 : ℝ) p)
    (hu : ∀ x k, u x k ∈ Set.Icc (0 : ℝ) 1)
    (H : Cylinders p w dest u) (x : V) (k : ℕ) (z : ℝ)
    (hs : ∀ s : Finset I, 1 - miss s (fun i ↦ w x i * u (dest x i) k) ≤ z) :
    u x (k+1) ≤ z := by
  by_contra! hz
  obtain ⟨m,s,F,hF,lt⟩ := H x k z hz
  apply (not_lt_of_ge (hs s)) (lt.trans_le ?_)
  apply sub_le_sub_left
  refine le_trans ?_ (harris_family ⟨hp.1,hp.2.le⟩ s F
    (fun i hi ↦ (hF i hi).1) (fun i hi ↦ (hF i hi).2.1))
  exact prod_le_prod₀ (fun i _ ↦ sub_nonneg.mpr
    (prob_mul hp.2 (hw x i) (hu (dest x i) k)).2) (fun i hi ↦ (hF i hi).2.2)

theorem cylinder_extinction {C : Type*} [Fintype C] [Nonempty C]
    {color : V → C} {a : ℕ → V → I → ℝ} {f : ℕ → C → ℝ}
    (hc : Communicates color w dest)
    (hf : ∀ n c, 0 < f n c) (ha : ∀ n, Majorizes color (a n) dest (f n))
    (hw : ∀ x i, Tendsto (fun n ↦ a n x i) atTop (𝓝 (w x i)))
    (hp : p ∈ Set.Ico (0 : ℝ) 1) (hw' : ∀ x i, w x i ∈ Set.Icc (0 : ℝ) p)
    (hu : ∀ x k, u x k ∈ Set.Icc (0 : ℝ) 1) (H : Cylinders p w dest u)
    (x : V) (v : ℝ) (hv : 0 ≤ v) (bound : ∀ k, v ≤ u x k) :
    v = 0 :=
  recurrent_extinction hc hf ha hw hp hw' hu (cylinder_union hp hw' hu H) x v hv bound

end PercolationEndpoint
