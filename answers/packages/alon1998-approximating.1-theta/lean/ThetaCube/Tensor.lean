module

public import ThetaCube.Sample

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ThetaCube



/-- Tensor pairings factor coordinate by coordinate. See `lem:pair`. -/
theorem powerPair {V I : Type} [Fintype I] (u : V → I → ℝ) (m : ℕ)
    (x y : Fin m → V) :
    pairing (tensor u x) (tensor u y) = ∏ t, pairing (u (x t)) (u (y t)) := by
  unfold pairing tensor
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun z _ => (prod_mul_distrib).symm

/-- An induced density hypothesis gives a real representation meeting every indexed constraint. See `thm:construct`. -/
theorem construction {V I : Type} [Fintype V] [Fintype I]
    (R : V → V → Prop) (u : V → I → ℝ) (h : I → ℝ) (a : ℝ)
    (hn : ∀ v, pairing (u v) (u v) = 1) (hh : pairing h h = 1)
    (ha : ∀ v, pairing h (u v) = a) (he : ∀ v w, R v w → pairing (u v) (u w) = 0)
    (b c k t m n : ℕ) (q : ℝ) (ht : thinning R b (2*q-1)) (hq : 0 ≤ q) (hu : q ≤ 1)
    (hc : Fintype.card V ≤ b*c) (hs : q^t * Fintype.card V ≤ (b : ℝ))
    (hw : n^k * ((b^k * (1+k*c)^t)^m * (Fintype.card V ^ m) ^ (n-k)) <
      (Fintype.card V ^ m)^n) :
    ∃ (U : Fin n → (Fin m → I) → ℝ) (H : (Fin m → I) → ℝ),
      pairing H H = 1 ∧ (∀ i, pairing (U i) (U i) = 1) ∧
      (∀ i, pairing H (U i) = a^m) ∧
      (∀ g : Fin k → Fin n, Function.Injective g →
        ∃ i j, i ≠ j ∧ pairing (U (g i)) (U (g j)) = 0) ∧
      ∑ i, pairing H (U i)^2 = (n : ℝ)*(a^2)^m := by
  have sw := wordBound R b c k t q ht hq hu hc univ (by simpa only [card_univ] using hs)
  have hw' : (words (anyEdge R m) univ k).card ≤ (b^k * (1+k*c)^t)^m :=
    (productCount R m k).trans (Nat.pow_le_pow_left sw _)
  have hw'' : n^k * ((words (anyEdge R m) univ k).card *
      Fintype.card (Fin m → V) ^ (n-k)) < Fintype.card (Fin m → V)^n := by
    rw [Fintype.card_fun,Fintype.card_fin]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hw')) hw
  obtain ⟨f,hf⟩ := sample (anyEdge R m) k n hw''
  let H : (Fin m → I) → ℝ := fun z => ∏ t, h (z t)
  have hH : pairing H H = 1 := by
    have hs' := powerPair (V := Unit) (fun _ => h) m (fun _ => ()) (fun _ => ())
    simp only [hh,prod_const_one] at hs'
    exact hs'
  have hN (i : Fin n) : pairing (tensor u (f i)) (tensor u (f i)) = 1 := by
    rw [powerPair]
    simp only [hn,prod_const_one]
  have hL (i : Fin n) : pairing H (tensor u (f i)) = a^m := by
    unfold pairing H tensor
    have hA (t : Fin m) : (∑ j, h j * u (f i t) j) = a := ha _
    rw [show a^m = ∏ t, ∑ j, h j * u (f i t) j by
      simp only [hA,prod_const,card_univ,Fintype.card_fin],Fintype.prod_sum]
    exact sum_congr rfl fun z _ => (prod_mul_distrib).symm
  refine ⟨fun i => tensor u (f i),H,hH,hN,hL,?_,?_⟩
  · intro g hg
    obtain ⟨i,j,t,hij⟩ := hf g hg
    have h0 : pairing (tensor u (f (g i))) (tensor u (f (g j))) = 0 := by
      rw [powerPair]
      exact prod_eq_zero (mem_univ t) (he _ _ hij)
    refine ⟨i,j,?_,h0⟩
    intro h
    subst j
    exact one_ne_zero ((hN _).symm.trans h0)
  · simp only [hL,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [← pow_mul,Nat.mul_comm, pow_mul]

end ThetaCube
