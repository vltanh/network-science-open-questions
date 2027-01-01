module

public import ScoreLift.RecoveryPrimes
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.BigOperators.ModEq
public import Mathlib.Data.Nat.ChineseRemainder

@[expose] public section

namespace ScoreLift.Recovery

open Finset
open scoped BigOperators Classical

noncomputable section

variable {P : List ℕ} {k p q a y M : ℕ}

lemma paired (hn : P.Nodup) (hp : ∀ p ∈ P, Nat.Prime p) : P.Pairwise Nat.Coprime := by
  apply List.Pairwise.imp_of_mem (R := (· ≠ ·)) _ hn
  exact fun ha hb => (Nat.coprime_primes (hp _ ha) (hp _ hb)).mpr

lemma quotient (hn : P.Nodup) (hm : p ∈ P) (hpos : 0 < p) :
    P.prod / p = ∏ x ∈ P.toFinset.erase p, x := by
  have h := List.mem_toFinset.mpr hm
  rw [list_prod hn,← mul_prod_erase _ (fun x => x) h,Nat.mul_div_cancel_left _ hpos]

lemma coprime_quotient (hn : P.Nodup) (hp : ∀ p ∈ P, Nat.Prime p) (hm : p ∈ P) :
    Nat.Coprime (P.prod / p) p := by
  rw [quotient hn hm (hp _ hm).pos]
  apply Nat.Coprime.prod_left
  intro q hq
  obtain ⟨hne,h⟩ := mem_erase.mp hq
  exact (Nat.coprime_primes (hp _ (List.mem_toFinset.mp h)) (hp _ hm)).mpr hne

lemma divisible_quotient (hn : P.Nodup) (hm : p ∈ P) (hq : q ∈ P) (hq' : 0 < q)
    (hne : q ≠ p) : p ∣ P.prod / q := by
  rw [quotient hn hq hq']
  exact dvd_prod_of_mem (fun x => x) (mem_erase.mpr ⟨hne.symm,List.mem_toFinset.mpr hm⟩)

lemma base_mod : inverseBase k M p ≡ (M/p) * 2^half (p^(k+1)) [MOD p] := by
  unfold inverseBase
  rw [Nat.powMod_def]
  exact (Nat.mod_modEq _ _).trans ((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _))

lemma contribution_mod (hp : Nat.Prime p) (h₂ : 2 < p) (hc : Nat.Coprime (M / p) p)
    (ha : a ≡ 2^half (p^(k+1)) * y [MOD p]) : contribution k M p a ≡ y [MOD p] := by
  let b := (M/p) * 2^half (p^(k+1))
  have hcp : Nat.Coprime 2 p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) h₂)).symm
  have hfermat : b^(p-1) ≡ 1 [MOD p] :=
    Nat.ModEq.pow_card_sub_one_eq_one hp (hc.mul_left (hcp.pow_left _))
  have hinv : Nat.powMod (inverseBase k M p) (p-2) p ≡ b^(p-2) [MOD p] := by
    rw [Nat.powMod_def]
    exact (Nat.mod_modEq _ _).trans (base_mod.pow _)
  calc
    _ ≡ (M/p)*b^(p-2)*(2^half (p^(k+1))*y) [MOD p] :=
      ((Nat.ModEq.refl _).mul hinv).mul ((Nat.mod_modEq _ _).trans ha)
    _ = b^(p-1)*y := by
      rw [show p-1 = p-2+1 by omega,pow_succ b]
      dsimp [b]
      ac_rfl
    _ ≡ 1*y [MOD p] := hfermat.mul_right _
    _ = _ := one_mul _

lemma crt_sum (k : ℕ) (a : ℕ → ℕ) (hn : P.Nodup) :
    (crtTerms k P (P.map a)).sum = ∑ p ∈ P.toFinset, contribution k P.prod p (a p) := by
  rw [crtTerms,List.zipWith_map_right,List.zipWith_self,List.sum_toFinset _ hn]

lemma decode_residues (k : ℕ) (a : ℕ → ℕ) (hn : P.Nodup) (hv : ∀ p ∈ P, Nat.Prime p ∧ 2 < p)
    (hy : y < P.prod) (ha : ∀ p ∈ P, a p ≡ 2^half (p^(k+1)) * y [MOD p]) :
    (crtTerms k P (P.map a)).sum % P.prod = y := by
  have prime := fun p hp => (hv p hp).1
  have mod_all : (crtTerms k P (P.map a)).sum ≡ y [MOD P.prod] := by
    rw [crt_sum _ _ hn]
    apply (Nat.modEq_list_prod_iff (paired hn prime)).mpr
    intro i
    have hm := P.get_mem i
    apply Nat.ModEq.trans _
      (contribution_mod (prime _ hm) (hv _ hm).2 (coprime_quotient hn prime hm) (ha _ hm))
    refine Nat.sum_modEq_single (fun h => (h (List.mem_toFinset.mpr hm)).elim) ?_
    intro q hq hne
    have hq' := List.mem_toFinset.mp hq
    have hd := divisible_quotient hn hm hq' (prime _ hq').pos hne
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)
  exact Eq.trans mod_all (Nat.mod_eq_of_lt hy)

end

end ScoreLift.Recovery
