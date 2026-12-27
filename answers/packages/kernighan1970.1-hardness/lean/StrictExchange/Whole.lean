module

public import StrictExchange.Frequencies

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

variable {X B P : Type} [Fintype X] [Fintype P] {n : ℕ}
  {y : Fiber X P → B} {r : Fin (factor P) → X → B}

def divided (y : Fiber X P → B) (u : X) : Prop := ∃ s t, y (u,s) ≠ y (u,t)

theorem second_change {x z : X → B} (a : Balanced x n) (b : Balanced z n)
    {u : X} (e : x u ≠ z u) : ∃ v, v ≠ u ∧ x v ≠ z v := by
  by_contra! same
  have eq := (a (x u)).trans (b (x u)).symm
  rw [load, load, ← sub_eq_zero, ← sum_sub_distrib, sum_eq_single u] at eq
  · simp [Ne.symm e, bit] at eq
  · intro v _ ne
    rw [same v ne, sub_self]
  · simp

/-- Balancing the label totals precludes splitting a single group.
    See `lem:two-splits`. -/
theorem split_count (ok : Rounds y r n) (split : Mixed y) :
    2 ≤ ∑ u, bit (divided y u) := by
  obtain ⟨u,s,t,e⟩ := split
  obtain ⟨a,ha⟩ := (ok.exists_iff u (y (u,s))).mpr ⟨s,rfl⟩
  obtain ⟨b,hb⟩ := (ok.exists_iff u (y (u,t))).mpr ⟨t,rfl⟩
  obtain ⟨v,ne,diff⟩ := second_change (ok.1 a) (ok.1 b)
    (u := u) (by rw [ha,hb]; exact e)
  obtain ⟨c,hc⟩ := ok.supported a v
  obtain ⟨d,hd⟩ := ok.supported b v
  have val := two_le_sum (fun w => bit (divided y w)) (fun _ => bit_nn _) ne
  have dv : divided y v := ⟨c,d,by rw [hc,hd]; exact diff⟩
  have du : divided y u := ⟨s,t,e⟩
  rw [bit_yes dv, bit_yes du] at val
  exact val

omit [Fintype X] [Fintype P] in
theorem whole_of_uniform (same : ¬Mixed y) : ∃ x, y = whole P x := by
  let t : Slot P := (none,0)
  refine ⟨fun u => y (u,t,t,false), ?_⟩
  funext ⟨u,a⟩
  by_contra ne
  exact same ⟨u,a,(t,t,false),ne⟩

theorem whole_load (P : Type) [Fintype P] (x : X → B) (i : B) :
    load (whole P x) i = load x i * factor P := by
  rw [load, Fintype.sum_prod_type]
  simp only [whole, Function.comp_apply, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, factor]
  rw [mul_comm]
  rfl

theorem whole_balanced (x : X → B) :
    Balanced (whole P x) (n * factor P) ↔ Balanced x n := by
  have hp : (factor P : ℤ) ≠ 0 := by have := factor_pos P; omega
  simp only [Balanced, whole_load, Nat.cast_mul, mul_left_inj' hp]

theorem whole_lost (P : Type) [Fintype P] (x z : X → B) (i j : B) :
    lost (whole P x) (whole P z) i j = lost x z i j * factor P := by
  rw [lost, Fintype.sum_prod_type]
  simp only [whole, Function.comp_apply, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, factor]
  rw [mul_comm]
  rfl

end StrictExchange
end
