module

public import StrictExchange.Decompose

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

variable {X B P : Type} [Fintype X] [Fintype P] {n : ℕ}
  {y : Fiber X P → B} {r : Fin (factor P) → X → B}

theorem factor_eq (P : Type) [Fintype P] :
    factor P = 200 * (Fintype.card P + 1)^2 := by
  simp [factor, Site, Slot]
  ring

theorem factor_pos (P : Type) [Fintype P] : 0 < factor P := by
  rw [factor_eq]
  positivity

def distribution (y : Fiber X P → B) (u : X) (i : B) : ℤ := ∑ s, bit (y (u,s) = i)

def Rounds (y : Fiber X P → B) (r : Fin (factor P) → X → B) (n : ℕ) : Prop :=
  (∀ t, Balanced (r t) n) ∧ ∀ u i, ∑ t, bit (r t u = i) = distribution y u i

theorem rounds [Fintype B] (bal : Balanced y (n * factor P)) :
    ∃ r, Rounds y r n := by
  apply decompose (M := distribution y)
  constructor
  · intro u i; exact sum_nonneg fun _ _ => bit_nn _
  · intro u
    unfold distribution
    rw [sum_comm]
    simp only [tally_value, sum_const, card_univ, nsmul_eq_mul, mul_one, factor]
  · intro i
    have eq := bal i
    rw [load, Fintype.sum_prod_type, Nat.cast_mul] at eq
    exact eq

theorem occurrence {A : Type} [Fintype A] (g : A → B) (i : B) :
    0 < ∑ a, bit (g a = i) ↔ ∃ a, g a = i := by
  constructor
  · intro e
    by_contra! no
    have z : ∑ a, bit (g a = i) = 0 := sum_eq_zero fun a _ => bit_no (no a)
    omega
  · rintro ⟨a,ha⟩
    have c := single_le_sum (f := fun b => bit (g b = i)) (fun _ _ => bit_nn _) (mem_univ a)
    rw [bit_yes ha] at c
    omega

theorem Rounds.exists_iff (ok : Rounds y r n) (u : X) (i : B) :
    (∃ t, r t u = i) ↔ ∃ s, y (u,s) = i := by
  rw [← occurrence (fun t => r t u), ← occurrence (fun s => y (u,s)), ok.2]
  rfl

theorem Rounds.supported (ok : Rounds y r n) (t : Fin (factor P)) : Supported y (r t) :=
  fun u => (ok.exists_iff u _).mp ⟨t,rfl⟩

theorem Rounds.disagree (ok : Rounds y r n) (u : X) (s : Site P) :
    ∑ t, bit (r t u ≠ y (u,s)) = ∑ a, bit (y (u,s) ≠ y (u,a)) := by
  simp only [bit_sym (y (u,s)), bit_ne, sum_sub_distrib, ok.2, distribution]
  rw [sum_const, sum_const, card_univ, card_univ, Fintype.card_fin]
  rfl

end StrictExchange
end
