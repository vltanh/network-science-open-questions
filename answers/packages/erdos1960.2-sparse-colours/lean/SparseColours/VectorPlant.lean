module

public import SparseColours.VectorClique
public import SparseColours.CrossMark

/-! The planted complete graph contributes a lower bound in the simple model. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace SparseColours.VectorLaw
open Occ

variable {V : Type} [Fintype V] {m D : ℕ} {S : Finset V}

private theorem expected_degree (hn : 2 ≤ Fintype.card V) (v : V) (m : ℕ) :
    draws (fun x : Graph V => (degree (incident v) x : ℝ)) m 0 =
      m * (2/(Fintype.card V : ℝ)) := by
  have := pair_nonempty hn
  cases m with
  | zero => simp [draws,degree,removed]
  | succ m =>
    simp only [← degree_mark,draws_mark,draws_const,Nat.cast_succ]
    exact congrArg (fun a => (m+1:ℝ) * a) (incident_rate hn v)

private theorem expected_touches (hn : 2 ≤ Fintype.card V) (hs : S.card = 4) (m : ℕ) :
    draws (touches S) m 0 = 8 * m / (Fintype.card V : ℝ) := by
  unfold touches
  simp only [draws_sum,expected_degree hn,sum_const,hs,nsmul_eq_mul]
  ring

private theorem simple_prob (hm : m ≤ lengthAll V) :
    draws (fun x : Graph V => if (x.map key).Nodup then 1 else 0) m 0 = proportion V m := by
  have := Fintype.card_pos_iff.mp (fresh_pos hm)
  rw [← last_avg]
  simp only [last_distinct,restrict_iid hm (fun _ => 1),avg_const,mul_one]

private theorem simple_failure (hn : 2 ≤ Fintype.card V) (hm : m ≤ lengthAll V) :
    draws (fun x : Graph V => if (x.map key).Nodup then 1-feasible 3 0 x else 0) m 0 ≤
      failureProb V 3 0 m := by
  have := Fintype.card_pos_iff.mp (fresh_pos hm)
  have := pair_nonempty hn
  have hp : proportion V m ≤ 1 := by
    rw [← simple_prob hm]
    conv_rhs => rw [← draws_const (E:=Pair V) 1 m 0]
    exact draws_le (fun _ => by split <;> norm_num) m 0
  rw [← last_avg]
  simp only [last_distinct]
  rw [restrict_iid hm (fun ω => 1-feasible 3 0 (lastGraph 0 ω)),avg_sub,avg_const]
  change proportion V m * (1-survivesAt V 3 0 m) ≤ _
  rw [← failure_formula 3 0 hm]
  exact mul_le_of_le_one_left (avg_nonneg fun _ => by split <;> norm_num) hp

/-- The probability retained after planting is bounded below uniformly over S. -/
private theorem retained (hn : 2 ≤ Fintype.card V)
    (hsize : 8 * penalty 1 ≤ (Fintype.card V : ℝ)^2)
    (hD : 128 ≤ D) (hP : 32 * penalty 1 ≤ (D:ℝ))
    (hm : D*m ≤ Fintype.card V) (hL : m ≤ lengthAll V) (hs : S.card = 4) :
    1/(2 * penalty 1) ≤ testMean m (fun z => uniqueAt S ((S.powersetCard 2).val + z)) := by
  have hn' : 0 < (Fintype.card V:ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hp : 0 < penalty 1 := Real.exp_pos _
  have ht := (Nat.mul_le_mul_right m hD).trans hm
  have h₀ : 1/penalty 1 ≤ proportion V m := by
    rw [proportion,div_le_div_iff₀ hp (words_pos hn _),one_mul,mul_comm]
    exact birthday hn (by omega) hL
  have h₁ : 8*m/(Fintype.card V:ℝ) ≤ 1/(4 * penalty 1) := by
    rw [div_le_div_iff₀ hn' (by positivity)]
    have hm' : (D:ℝ)*m ≤ Fintype.card V := by exact_mod_cast hm
    linarith only [hm',mul_le_mul_of_nonneg_right hP (Nat.cast_nonneg m)]
  have h₂ : 2/(Fintype.card V:ℝ)^2 ≤ 1/(4 * penalty 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hsize]
  refine le_trans ?_ (draws_le (planted_bound hs) m 0)
  rw [draws_sub,draws_sub,simple_prob hL,expected_touches hn hs]
  have he := (early_iid hn ht).trans h₂
  rw [show 1/(2 * penalty 1) = 1/penalty 1/2 by ring]
  rw [show 1/(4 * penalty 1) = 1/penalty 1/4 by ring] at he h₁
  linarith only [h₀,h₁,he]

/-- Each labelled four-set yields a disjoint contribution through planting. -/
theorem clique_lower (hn : 2 ≤ Fintype.card V)
    (hsize : 8 * penalty 1 ≤ (Fintype.card V : ℝ)^2)
    (hD : 128 ≤ D) (hP : 32 * penalty 1 ≤ (D:ℝ))
    (hm : D*m ≤ Fintype.card V) (hL : m ≤ lengthAll V) (hsix : 6 ≤ m) :
    ((Fintype.card V).choose 4 : ℝ) * (edgeMean V m 6 * (1/(2*penalty 1))) ≤
      failureProb V 3 0 m := by
  have hw (S : Finset V) (hs : S ∈ univ.powersetCard 4) :
      edgeMean V m 6 * (1/(2*penalty 1)) ≤
      draws (fun x : Graph V => copyWeight (S.powersetCard 2) (x.map key) *
        uniqueAt S (x.map key)) m 0 := by
    have hS := (mem_powersetCard.mp hs).2
    have he : (S.powersetCard 2).card = 6 := by rw [card_powersetCard,hS]; decide
    change _ ≤ testMean m (fun z => copyWeight (S.powersetCard 2) z * uniqueAt S z)
    rw [plant (valid_clique S) _ (by omega),he]
    exact mul_le_mul_of_nonneg_left (retained hn hsize hD hP
      ((Nat.mul_le_mul_left _ (Nat.sub_le m 6)).trans hm) ((Nat.sub_le m 6).trans hL) hS)
        (by unfold edgeMean; positivity)
  have h := sum_le_sum hw
  rw [sum_const,card_powersetCard,card_univ,nsmul_eq_mul] at h
  refine le_trans ?_ ((draws_le unique_sum m 0).trans (simple_failure hn hL))
  rw [draws_sum]
  exact h

private theorem lower_choose {n : ℕ} (hn : 6 ≤ n) :
    ((n:ℝ)/2)^4 / 24 ≤ n.choose 4 := by
  have h : (n:ℝ)/2 ≤ ((n+1-4:ℕ):ℝ) := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    exact_mod_cast (show n ≤ (n+1-4)*2 by omega)
  refine le_trans ?_ (Nat.pow_le_choose 4 n)
  rw [show ((4:ℕ).factorial:ℝ) = 24 by norm_num [Nat.factorial]]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h _) (by positivity)

private theorem lower_edge (hD : 0 < D) (hn : 12*D ≤ Fintype.card V) :
    ((Fintype.card V:ℝ)/(2*D))^6 * (((Fintype.card V:ℝ)^2)⁻¹)^6 ≤
      edgeMean V (Fintype.card V/D) 6 := by
  let n := Fintype.card V
  have hn' : 6 ≤ n := by unfold n; omega
  have hm : 12 ≤ n/D := (Nat.le_div_iff_mul_le hD).mpr hn
  have hrem : n < (n/D+1)*D := (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self _)
  have hfloor : (n:ℝ)/(2*D) ≤ ((n/D+1-6:ℕ):ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have h : n ≤ (n/D+1-6)*(2*D) := by
      have g := Nat.mul_le_mul_right D
        (show n/D+1 ≤ (n/D+1-6)*2 by omega)
      rw [Nat.mul_assoc] at g
      exact hrem.le.trans g
    exact_mod_cast h
  have hnum := pow_le_pow_left₀ (by positivity) hfloor 6
  have hd : (((n/D+1-6:ℕ):ℝ))^6 ≤ (n/D).descFactorial 6 := by
    exact_mod_cast Nat.pow_sub_le_descFactorial (n/D) 6
  have hlen : (lengthAll V:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.choose_le_pow n 2
  have hpos : 0 < (lengthAll V:ℝ) := by
    exact_mod_cast Nat.choose_pos (show 2 ≤ n by omega)
  exact mul_le_mul (hnum.trans hd)
    (pow_le_pow_left₀ (by positivity) (inv_anti₀ hpos hlen) _) (by positivity) (by positivity)

private def cliqueConstant (D : ℕ) : ℝ :=
  ((1/2)^4/24) * ((1/(2*D))^6 * (1/(2*penalty 1)))

private theorem scaled_lower (hD : 0 < D) (hn : 12*D ≤ Fintype.card V) :
    cliqueConstant D/(Fintype.card V : ℝ)^2 ≤
      ((Fintype.card V).choose 4 : ℝ) * (edgeMean V (Fintype.card V/D) 6 * (1/(2*penalty 1))) := by
  have hp : 0 < penalty 1 := Real.exp_pos _
  have hn' : 0 < (Fintype.card V:ℝ) := by
    exact_mod_cast (show 0 < Fintype.card V by omega)
  refine le_trans ?_ (mul_le_mul (lower_choose (n:=Fintype.card V) (by omega))
    (mul_le_mul_of_nonneg_right (lower_edge hD hn) (by positivity)) (by positivity)
    (by positivity))
  unfold cliqueConstant
  apply le_of_eq
  field_simp

/-- Early four-cliques give an inverse quadratic lower bound on failure probability. -/
theorem early_lower (D : ℕ) (hD : 128 ≤ D) (hP : 32 * penalty 1 ≤ (D:ℝ)) :
    ∃ η : ℝ, 0 < η ∧ ∀ n : ℕ, 12*D ≤ n →
      η/(n:ℝ)^2 ≤ failureProb (Fin n) 3 0 (n/D) := by
  have hd : 0 < D := by omega
  have hp : 0 < penalty 1 := Real.exp_pos _
  refine ⟨cliqueConstant D,by unfold cliqueConstant; positivity,?_⟩
  intro n hn
  have hsize : 8 * penalty 1 ≤ (n:ℝ)^2 := by
    have hu : (D:ℝ) ≤ n := by exact_mod_cast (show D ≤ n by omega)
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    linarith only [hP,hp,hu,mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg n)]
  have hL : n/D ≤ n.choose 2 := by
    rw [Nat.choose_two_right]
    refine (Nat.div_le_self _ _).trans ((Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr ?_)
    exact Nat.mul_le_mul_left n (by omega)
  have hsix : 6 ≤ n/D := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have ht := scaled_lower (V:=Fin n) hd (by simpa)
  rw [Fintype.card_fin] at ht
  apply ht.trans
  simpa only [Fintype.card_fin] using (clique_lower (V:=Fin n) (by simp; omega)
    (by simpa using hsize) hD hP (by simpa using Nat.mul_div_le n D)
    (by simpa [lengthAll] using hL) hsix)

end SparseColours.VectorLaw
