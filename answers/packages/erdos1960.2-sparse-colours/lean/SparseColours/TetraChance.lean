module

public import SparseColours.TetraPlant
public import SparseColours.CrossMark

/-! Comparing certificate probabilities to simple sampling and iterating planting. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Tetra
open Occ VectorLaw

variable {V : Type} [Fintype V] {m j B U : ℕ}

private theorem simple_identity (hm : m ≤ lengthAll V) (f : Graph V → ℝ) :
    draws (fun x => if (x.map key).Nodup then f x else 0) m 0 =
      proportion V m * avg (fun ω : Fresh V m => f (lastGraph 0 ω.val)) := by
  rw [← last_avg]
  simp only [last_distinct]
  exact restrict_iid hm (fun ω => f (lastGraph 0 ω))

private theorem simple_mass (hm : m ≤ lengthAll V) :
    draws (fun x : Graph V => if (x.map key).Nodup then 1 else 0) m 0 = proportion V m := by
  have := Fintype.card_pos_iff.mp (fresh_pos hm)
  rw [simple_identity hm (fun _ => 1),avg_const,mul_one]

theorem chance_le_failure (hn : 2 ≤ Fintype.card V) (hm : m ≤ lengthAll V) (hj : 1 ≤ j) :
    chance V m j ≤ failureProb V 3 (j-1) m := by
  have := Fintype.card_pos_iff.mp (fresh_pos hm)
  have := pair_nonempty hn
  have hp : proportion V m ≤ 1 := by
    rw [← simple_mass hm]
    conv_rhs => rw [← draws_const (E:=Pair V) 1 m 0]
    exact draws_le (fun _ => by split <;> norm_num) m 0
  have h (x : Graph V) : prize j (x.map key) ≤
      if (x.map key).Nodup then 1-feasible 3 (j-1) x else 0 := by
    unfold prize
    split
    · rename_i he
      have hf := certifies_cost he
      rw [ite_eq_left he.1,feasible,ite_eq_right (show ¬ opt 3 x ≤ j-1 by omega),sub_zero]
    · unfold feasible
      split_ifs <;> norm_num
  refine (draws_le h m 0).trans ?_
  rw [simple_identity hm (fun x => 1-feasible 3 (j-1) x),avg_sub,avg_const]
  change proportion V m * (1-survivesAt V 3 (j-1) m) ≤ _
  rw [← failure_formula 3 _ hm]
  exact mul_le_of_le_one_left (avg_nonneg fun _ => by split <;> norm_num) hp

def initialMass : ℝ := 1/(2*penalty 1)

theorem initial_pos : 0 < initialMass := by
  have : 0 < penalty 1 := Real.exp_pos _
  unfold initialMass
  positivity

theorem initial_le : initialMass ≤ 1 := by
  have h : 1 ≤ penalty 1 := Real.one_le_exp_iff.mpr (by positivity)
  exact div_le_self zero_le_one (by linarith only [h])

private theorem base_chance (hn : 12 ≤ Fintype.card V)
    (hsize : 8 * penalty 1 ≤ (Fintype.card V:ℝ))
    (hm : 128*m ≤ Fintype.card V) : initialMass ≤ chance V m 0 := by
  have hn' : 2 ≤ Fintype.card V := by omega
  have hm' : m ≤ lengthAll V := by
    rw [lengthAll,Nat.choose_two_right]
    refine (show m ≤ Fintype.card V by omega).trans
      ((Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr ?_)
    exact Nat.mul_le_mul_left _ (by omega)
  have hpen : 0 < penalty 1 := Real.exp_pos _
  have h₁ : 1/penalty 1 ≤ proportion V m := by
    rw [proportion,div_le_div_iff₀ hpen (words_pos hn' _),one_mul,mul_comm]
    exact birthday hn' (by omega) hm'
  have h₂ : draws (fun x : Graph V => 1-feasible 3 0 x) m 0 ≤ initialMass := by
    refine (early_iid (p:=3) le_rfl hn' hm).trans ?_
    rw [show paletteExcess 3 = 2 by decide,initialMass,div_le_div_iff₀ (by positivity)
      (by positivity)]
    have hcard : 1 ≤ (Fintype.card V:ℝ) := by exact_mod_cast (by omega : 1 ≤ Fintype.card V)
    norm_num [Nat.factorial]
    linarith only [hsize,mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg (Fintype.card V))]
  have h (x : Graph V) : (if (x.map key).Nodup then 1 else 0) - (1-feasible 3 0 x) ≤
      prize 0 (x.map key) := by
    by_cases hd : (x.map key).Nodup
    · rw [ite_eq_left hd,feasible]
      split
      · rename_i he
        rw [prize,ite_eq_left (base_certificate hd he)]
        norm_num
      · simpa using prize_nn 0 (x.map key)
    · rw [ite_eq_right hd,feasible]
      split <;> linarith only [prize_nn 0 (x.map key)]
  refine le_trans ?_ (draws_le h m 0)
  rw [draws_sub,simple_mass hm']
  have he : 1/penalty 1 = 2 * initialMass := by unfold initialMass; ring
  linarith only [h₁,h₂,he]

/-- Uniform loss per planted four-clique at word lengths at least n/B. -/
def scale (B : ℕ) : ℝ := (1/(B:ℝ))^6 * ((1/4)^4/24)

theorem scale_pos (hB : 0 < B) : 0 < scale B := by unfold scale; positivity

private theorem edge_lower (hn : 2 ≤ Fintype.card V) (hB : 0 < B)
    (hm : Fintype.card V/B ≤ m) :
    ((Fintype.card V:ℝ)/B)^6 * (((Fintype.card V:ℝ)^2)⁻¹)^6 ≤ edgeMean V (m+6) 6 := by
  let n := Fintype.card V
  have hfloor : (n:ℝ)/B ≤ ((m+6+1-6:ℕ):ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have ht : n < (m+6+1-6)*B :=
      (Nat.div_lt_iff_lt_mul hB).mp (by unfold n; omega)
    exact_mod_cast ht.le
  have hnum := pow_le_pow_left₀ (by positivity) hfloor 6
  have hd : (((m+6+1-6:ℕ):ℝ))^6 ≤ (m+6).descFactorial 6 := by
    exact_mod_cast Nat.pow_sub_le_descFactorial (m+6) 6
  have hlen : (lengthAll V:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.choose_le_pow n 2
  have hpos : 0 < (lengthAll V:ℝ) := by exact_mod_cast Nat.choose_pos hn
  exact mul_le_mul (hnum.trans hd)
    (pow_le_pow_left₀ (by positivity) (inv_anti₀ hpos hlen) _) (by positivity) (by positivity)

private theorem increment (hn : 12 ≤ Fintype.card V) (hB : 0 < B)
    (hm : Fintype.card V/B ≤ m) (ht : 128*m ≤ Fintype.card V) (hu : j+1 ≤ U) :
    scale B/((Fintype.card V:ℝ)^2*U) * chance V m j ≤ chance V (m+6) (j+1) := by
  have hn' : 0 < (Fintype.card V:ℝ) := by exact_mod_cast (show 0 < Fintype.card V by omega)
  have hu' : 0 < (U:ℝ) := by exact_mod_cast (show 0 < U by omega)
  have hfac : (U:ℝ) * (scale B/((Fintype.card V:ℝ)^2*U)) =
      ((Fintype.card V:ℝ)/B)^6 * (((Fintype.card V:ℝ)^2)⁻¹)^6 *
        (((Fintype.card V:ℝ)/4)^4/24) := by
    unfold scale
    field_simp
  apply le_of_mul_le_mul_left _ hu'
  rw [← mul_assoc,hfac,mul_assoc]
  refine (mul_le_mul_of_nonneg_right (edge_lower (by omega) hB hm)
    (mul_nonneg (by positivity) (chance_nn _ _ _))).trans ?_
  exact (planting hn j ht).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hu) (chance_nn _ _ _))

theorem iterate (hn : 12 ≤ Fintype.card V) (hsize : 8 * penalty 1 ≤ (Fintype.card V:ℝ))
    (hB : 0 < B) (ht : 128*(Fintype.card V/B + 6*U) ≤ Fintype.card V) (hj : j ≤ U) :
    initialMass * (scale B/((Fintype.card V:ℝ)^2*U))^j ≤
      chance V (Fintype.card V/B + 6*j) j := by
  induction j with
  | zero =>
    rw [pow_zero,mul_one,mul_zero,add_zero]
    exact base_chance hn hsize (by omega)
  | succ j ih =>
    have h := ih (by omega)
    have hp := scale_pos hB
    rw [pow_succ',← mul_assoc,mul_comm initialMass,mul_assoc,Nat.mul_succ,← Nat.add_assoc]
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans
      (increment hn hB (by omega) (by omega) hj)

end SparseColours.Tetra
