module

public import FiberBound.VTree
public import Mathlib.Data.Fintype.Sum

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Virtual

namespace FiniteModel

lemma clear_scale {J : Type} [Fintype J] (q : J → ℚ) (h : ∀ j, (0:ℝ) ≤ q j) :
    ∃ (N : ℕ) (f : J → ℕ), 0 < N ∧ ∀ j, (f j:ℝ) = N * (q j:ℝ) := by
  let d := fun j => (q j).den
  let N := ∏ j, d j
  have hN (j) : d j ∣ N := dvd_prod_of_mem d (mem_univ _)
  choose a ha using hN
  refine ⟨N,fun j => (q j).num.toNat * a j,prod_pos (fun i _ => Rat.den_pos _),?_⟩
  intro j
  have ht := Rat.num_nonneg.mpr (Rat.cast_nonneg.mp (h j))
  have he : ((d j:ℕ):ℝ) * (q j:ℝ) = (q j).num := by
    exact_mod_cast Rat.den_mul_eq_num (q j)
  rw [ha,Nat.cast_mul,Nat.cast_mul,mul_right_comm,he,← Int.cast_natCast,Int.toNat_of_nonneg ht]

variable {S : Type}

def swap (m : S → S → ℕ) :
    ((s : S) × (t : S) × Fin (m s t)) ≃ ((t : S) × (s : S) × Fin (m s t)) where
  toFun p := ⟨p.2.1,p.1,p.2.2⟩
  invFun p := ⟨p.2.1,p.1,p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev Copies (n : S → ℕ) := (s : S) × Fin (n s)

lemma permute [Fintype S] (n : S → ℕ) (m : S → S → ℕ)
    (hr : ∀ s, ∑ t, m s t = n s) (hc : ∀ t, ∑ s, m s t = n t) :
    ∃ σ : Equiv.Perm (Copies n), ∀ x, 0 < m x.1 (σ x).1 := by
  let f := fun s => (Fintype.equivOfCardEq (by simp [Fintype.card_sigma,hr]) :
    Fin (n s) ≃ (t : S) × Fin (m s t))
  let g := fun t => (Fintype.equivOfCardEq (by simp [Fintype.card_sigma,hc]) :
    Fin (n t) ≃ (s : S) × Fin (m s t))
  let σ := ((Equiv.sigmaCongrRight f).trans (swap m)).trans (Equiv.sigmaCongrRight g).symm
  exact ⟨σ,fun x => Nat.zero_lt_of_lt (f x.1 x.2).2.isLt⟩

/-- Integer one-site and edge frequencies give permutations of labeled copies. -/
lemma frequencies {A : Type} [Fintype A] [Fintype S] (w : S → ℚ) (p : A → S → S → ℚ)
    (hw : ∀ s, (0:ℝ) ≤ w s) (hw' : (∑ s, (w s:ℝ)) = 1)
    (hp : ∀ a s t, (0:ℝ) ≤ p a s t)
    (hr : ∀ a s, ∑ t, (p a s t:ℝ) = w s) (hc : ∀ a t, ∑ s, (p a s t:ℝ) = w t) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (T : Ω → S) (σ : A → Equiv.Perm Ω),
      (∀ a x, (0:ℝ) < p a (T x) (T (σ a x))) ∧
      ∀ f : S → ℝ, (∑ x, f (T x)) = (Fintype.card Ω:ℝ) * ∑ s, (w s:ℝ) * f s := by
  let q := Sum.elim w (fun t : A × S × S => p t.1 t.2.1 t.2.2)
  have hq (j) : (0:ℝ) ≤ q j := by
    cases j
    · exact hw _
    · exact hp _ _ _
  obtain ⟨N,F,hN,hf⟩ := clear_scale q hq
  let n := fun s => F (.inl s)
  let m := fun a s t => F (.inr (a,s,t))
  have hn (s) : (n s:ℝ) = N * (w s:ℝ) := hf _
  have hm (a s t) : (m a s t:ℝ) = N * (p a s t:ℝ) := hf _
  have hrow (a s) : ∑ t, m a s t = n s := by
    apply (Nat.cast_inj (R := ℝ)).mp
    simp only [Nat.cast_sum,hn,hm,← mul_sum,hr]
  have hcol (a t) : ∑ s, m a s t = n t := by
    apply (Nat.cast_inj (R := ℝ)).mp
    simp only [Nat.cast_sum,hn,hm,← mul_sum,hc]
  have card : Fintype.card (Copies n) = N := by
    apply (Nat.cast_inj (R := ℝ)).mp
    simp [Copies,Fintype.card_sigma,hn,← mul_sum,hw']
  choose σ hσ using fun a => permute n (m a) (hrow a) (hcol a)
  refine ⟨Copies n,inferInstance,Fintype.card_pos_iff.mp (card.symm ▸ hN),
    Sigma.fst,σ,?_,?_⟩
  · intro a x
    have h : (0:ℝ) < m a x.1 (σ a x).1 := by exact_mod_cast hσ a x
    rw [hm] at h
    exact pos_of_mul_pos_right h (Nat.cast_nonneg N)
  · intro f
    rw [card,Fintype.sum_sigma]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hn,mul_sum,mul_assoc]

end FiniteModel

end Virtual

end FiberBound
