module

public import SparseColours.VectorClique
public import SparseColours.CrossMark

/-! The planted complete graph contributes a lower bound in the simple model. -/

@[expose] public section

open Finset Filter
open scoped Classical
noncomputable section

namespace SparseColours.VectorLaw
open Occ

variable {V : Type} [Fintype V] {m D p : ℕ} [NeZero p] {S : Finset V}

private theorem expected_degree (hn : 2 ≤ Fintype.card V) (v : V) (m : ℕ) :
    draws (fun x : Graph V => (degree (incident v) x : ℝ)) m 0 =
      m * (2/(Fintype.card V : ℝ)) := by
  have := pair_nonempty hn
  cases m with
  | zero => simp [draws,degree,removed]
  | succ m =>
    simp only [← degree_mark,draws_mark,draws_const,Nat.cast_succ]
    exact congrArg (fun a => (m+1:ℝ) * a) (incident_rate hn v)

private theorem expected_touches (hn : 2 ≤ Fintype.card V) (S : Finset V) (m : ℕ) :
    draws (touches S) m 0 = 2 * S.card * m / (Fintype.card V : ℝ) := by
  unfold touches
  simp only [draws_sum,expected_degree hn,sum_const,nsmul_eq_mul]
  ring

private theorem simple_prob (hm : m ≤ lengthAll V) :
    draws (fun x : Graph V => if (x.map key).Nodup then 1 else 0) m 0 = proportion V m := by
  have := Fintype.card_pos_iff.mp (fresh_pos hm)
  rw [← last_avg]
  simp only [last_distinct,restrict_iid hm (fun _ => 1),avg_const,mul_one]

private theorem simple_failure (hn : 2 ≤ Fintype.card V) (hm : m ≤ lengthAll V) :
    draws (fun x : Graph V => if (x.map key).Nodup then 1-feasible p 0 x else 0) m 0 ≤
      failureProb V p 0 m := by
  have := Fintype.card_pos_iff.mp (fresh_pos hm)
  have := pair_nonempty hn
  have hp : proportion V m ≤ 1 := by
    rw [← simple_prob hm]
    conv_rhs => rw [← draws_const (E:=Pair V) 1 m 0]
    exact draws_le (fun _ => by split <;> norm_num) m 0
  rw [← last_avg]
  simp only [last_distinct]
  rw [restrict_iid hm (fun ω => 1-feasible p 0 (lastGraph 0 ω)),avg_sub,avg_const]
  change proportion V m * (1-survivesAt V p 0 m) ≤ _
  rw [← failure_formula p 0 hm]
  exact mul_le_of_le_one_left (avg_nonneg fun _ => by split <;> norm_num) hp

/-- The probability retained after planting is bounded below uniformly over S. -/
private theorem retained (hpal : 3 ≤ p) (hn : 2 ≤ Fintype.card V)
    (hsize : 8 * penalty 1 * (paletteExcess p).factorial ≤ (Fintype.card V : ℝ)^paletteExcess p)
    (hD : 128 ≤ D) (hP : 8 * ((p:ℝ)+1) * penalty 1 ≤ (D:ℝ))
    (hm : D*m ≤ Fintype.card V) (hL : m ≤ lengthAll V) (hs : S.card = p+1) :
    1/(2 * penalty 1) ≤ testMean m (fun z => uniqueAt S ((S.powersetCard 2).val + z)) := by
  have hn' : 0 < (Fintype.card V:ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hp : 0 < penalty 1 := Real.exp_pos _
  have ht := (Nat.mul_le_mul_right m hD).trans hm
  have h₀ : 1/penalty 1 ≤ proportion V m := by
    rw [proportion,div_le_div_iff₀ hp (words_pos hn _),one_mul,mul_comm]
    exact birthday hn (by omega) hL
  have h₁ : 2*S.card*m/(Fintype.card V:ℝ) ≤ 1/(4 * penalty 1) := by
    rw [hs,Nat.cast_add,Nat.cast_one,div_le_div_iff₀ hn' (by positivity)]
    have hm' : (D:ℝ)*m ≤ Fintype.card V := by exact_mod_cast hm
    linarith only [hm',mul_le_mul_of_nonneg_right hP (Nat.cast_nonneg m)]
  have h₂ : 2*(paletteExcess p).factorial/(Fintype.card V:ℝ)^paletteExcess p ≤
      1/(4 * penalty 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hsize]
  refine le_trans ?_ (draws_le (planted_bound hs) m 0)
  rw [draws_sub,draws_sub,simple_prob hL,expected_touches hn S]
  have he := (early_iid hpal hn ht).trans h₂
  rw [show 1/(2 * penalty 1) = 1/penalty 1/2 by ring]
  rw [show 1/(4 * penalty 1) = 1/penalty 1/4 by ring] at he h₁
  linarith only [h₀,h₁,he]

/-- Each labelled vertex set of size p+1 yields a disjoint contribution through planting. -/
theorem clique_lower (hpal : 3 ≤ p) (hn : 2 ≤ Fintype.card V)
    (hsize : 8 * penalty 1 * (paletteExcess p).factorial ≤ (Fintype.card V : ℝ)^paletteExcess p)
    (hD : 128 ≤ D) (hP : 8 * ((p:ℝ)+1) * penalty 1 ≤ (D:ℝ))
    (hm : D*m ≤ Fintype.card V) (hL : m ≤ lengthAll V)
    (hedges : (p+1).choose 2 ≤ m) :
    ((Fintype.card V).choose (p+1) : ℝ) *
      (edgeMean V m ((p+1).choose 2) * (1/(2*penalty 1))) ≤
      failureProb V p 0 m := by
  have hw (S : Finset V) (hs : S ∈ univ.powersetCard (p+1)) :
      edgeMean V m ((p+1).choose 2) * (1/(2*penalty 1)) ≤
      draws (fun x : Graph V => copyWeight (S.powersetCard 2) (x.map key) *
        uniqueAt S (x.map key)) m 0 := by
    have hS := (mem_powersetCard.mp hs).2
    have he : (S.powersetCard 2).card = (p+1).choose 2 := by rw [card_powersetCard,hS]
    change _ ≤ testMean m (fun z => copyWeight (S.powersetCard 2) z * uniqueAt S z)
    rw [plant (valid_clique S) _ (by omega),he]
    have hr := Nat.sub_le m ((p+1).choose 2)
    exact mul_le_mul_of_nonneg_left (retained hpal hn hsize hD hP
      ((Nat.mul_le_mul_left _ hr).trans hm) (hr.trans hL) hS)
        (by unfold edgeMean; positivity)
  have h := sum_le_sum hw
  rw [sum_const,card_powersetCard,card_univ,nsmul_eq_mul] at h
  refine le_trans ?_ ((draws_le (unique_sum (p:=p)) m 0).trans (simple_failure hn hL))
  rw [draws_sum]
  exact h

private theorem lower_choose {n k : ℕ} (hn : 2*k ≤ n) :
    ((n:ℝ)/2)^k / k.factorial ≤ n.choose k := by
  have h : (n:ℝ)/2 ≤ ((n+1-k:ℕ):ℝ) := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    exact_mod_cast (show n ≤ (n+1-k)*2 by omega)
  refine le_trans ?_ (Nat.pow_le_choose k n)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h _) (by positivity)

private theorem lower_edge {e : ℕ} (hD : 0 < D) (hn' : 2 ≤ Fintype.card V)
    (hn : 2*e*D ≤ Fintype.card V) :
    ((Fintype.card V:ℝ)/(2*D))^e * (((Fintype.card V:ℝ)^2)⁻¹)^e ≤
      edgeMean V (Fintype.card V/D) e := by
  let n := Fintype.card V
  have hm : 2*e ≤ n/D := (Nat.le_div_iff_mul_le hD).mpr hn
  have hrem : n < (n/D+1)*D := (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self _)
  have hfloor : (n:ℝ)/(2*D) ≤ ((n/D+1-e:ℕ):ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have h : n ≤ (n/D+1-e)*(2*D) := by
      have g := Nat.mul_le_mul_right D
        (show n/D+1 ≤ (n/D+1-e)*2 by omega)
      rw [Nat.mul_assoc] at g
      exact hrem.le.trans g
    exact_mod_cast h
  have hnum := pow_le_pow_left₀ (by positivity) hfloor e
  have hd : (((n/D+1-e:ℕ):ℝ))^e ≤ (n/D).descFactorial e := by
    exact_mod_cast Nat.pow_sub_le_descFactorial (n/D) e
  have hlen : (lengthAll V:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.choose_le_pow n 2
  have hpos : 0 < (lengthAll V:ℝ) := by exact_mod_cast Nat.choose_pos hn'
  exact mul_le_mul (hnum.trans hd)
    (pow_le_pow_left₀ (by positivity) (inv_anti₀ hpos hlen) _) (by positivity) (by positivity)

private def cliqueConstant (p D : ℕ) : ℝ :=
  ((1/2)^(p+1)/(p+1).factorial) * ((1/(2*D))^((p+1).choose 2) * (1/(2*penalty 1)))

omit [NeZero p] in
private theorem scaled_lower (hp : 3 ≤ p) (hD : 0 < D)
    (hk : 2*(p+1) ≤ Fintype.card V) (hn : 2*(p+1).choose 2*D ≤ Fintype.card V) :
    cliqueConstant p D/(Fintype.card V : ℝ)^paletteExcess p ≤
      ((Fintype.card V).choose (p+1) : ℝ) *
        (edgeMean V (Fintype.card V/D) ((p+1).choose 2) * (1/(2*penalty 1))) := by
  have hpen : 0 < penalty 1 := Real.exp_pos _
  have hn' : 0 < (Fintype.card V:ℝ) := by
    exact_mod_cast (show 0 < Fintype.card V by omega)
  refine le_trans ?_ (mul_le_mul (lower_choose hk)
    (mul_le_mul_of_nonneg_right (lower_edge hD (by omega) hn) (by positivity)) (by positivity)
    (by positivity))
  unfold cliqueConstant
  apply le_of_eq
  rw [clique_size hp]
  simp only [div_pow, one_pow, inv_pow,pow_add,pow_right_comm (Fintype.card V:ℝ) 2]
  field_simp

/-- Early complete graphs on p+1 vertices force a failure probability on the scale
determined by their edge excess. -/
theorem early_lower (hp : 3 ≤ p) (D : ℕ) (hD : 128 ≤ D)
    (hP : 8 * ((p:ℝ)+1) * penalty 1 ≤ (D:ℝ)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      η/(n:ℝ)^paletteExcess p ≤ failureProb (Fin n) p 0 (n/D) := by
  have hd : 0 < D := by omega
  have hpen : 0 < penalty 1 := Real.exp_pos _
  let A := paletteExcess p
  obtain ⟨N,hN⟩ := exists_nat_gt (8 * penalty 1 * A.factorial)
  refine ⟨cliqueConstant p D,by unfold cliqueConstant; positivity,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (2*(p+1)),
    eventually_ge_atTop (2*(p+1).choose 2*D)] with n hn hk hm
  have hsize : 8 * penalty 1 * A.factorial ≤ (n:ℝ)^A := by
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    refine hN.le.trans ((show (N:ℝ) ≤ n by exact_mod_cast hn).trans ?_)
    simpa using (pow_le_pow_right₀ hn' (show 1 ≤ A from excess_positive hp))
  have hL : n/D ≤ n.choose 2 := by
    rw [Nat.choose_two_right]
    refine (Nat.div_le_self _ _).trans ((Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr ?_)
    exact Nat.mul_le_mul_left n (by omega)
  have he : (p+1).choose 2 ≤ n/D := by
    have h := (Nat.le_div_iff_mul_le hd).mpr hm
    omega
  have ht := scaled_lower (V:=Fin n) hp hd (by simpa) (by simpa)
  rw [Fintype.card_fin] at ht
  apply ht.trans
  simpa only [Fintype.card_fin] using (clique_lower (V:=Fin n) hp (by simp; omega)
    (by simpa using hsize) hD hP (by simpa using Nat.mul_div_le n D)
    (by simpa [lengthAll] using hL) he)

end SparseColours.VectorLaw
