module

public import OrderedFlags.Chart
public import OrderedFlags.Line

@[expose] public section

namespace OrderedFlags

open Finset
open Module
open scoped Classical
noncomputable section

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
variable [Fintype F] [Fintype V] [FiniteDimensional F V] {q D : ℕ}

private lemma chart_choices (hq : Fintype.card F = q) (hD : finrank F V = D+1) (hd : 2 ≤ D)
    {x b : V} (hx : x ≠ 0) (hb : b ≠ 0) :
    (q-1) * q^(D-1) ≤
      #((univ.filter fun u : Dual F V => u x = 1).filter fun u => ¬u b = 0) := by
  let H := univ.filter fun u : Dual F V => u x = 1
  have hl : #(H.filter fun u => u b = 0) ≤ q ^ (D - 1) := by
    have hne : x ≠ x + b := by simp [hb]
    have hh := codegree_le hq hD hne
    rw [show D+1-2=D-1 by omega] at hh
    refine le_trans (card_le_card ?_) hh
    intro u hu
    obtain ⟨hu,hb'⟩ := mem_filter.mp hu
    have hx' := (mem_filter.mp hu).2
    exact mem_filter.mpr ⟨mem_univ _,hx',by rw [map_add,hb',hx',add_zero]⟩
  have hm : #H = q ^ D := by rw [show #H = _ from degree_eq hq hD hx, Nat.add_sub_cancel]
  have hc := card_filter_add_card_filter_not (s := H) (fun u => u b = 0)
  change _ ≤ #(H.filter fun u => ¬u b = 0)
  rw [Nat.sub_mul,← pow_succ',Nat.sub_add_cancel (show 1 ≤ D by omega),one_mul]
  omega

private lemma pivot_bound (hq : Fintype.card F = q) (hD : finrank F V = D+1) (hd : 2 ≤ D)
    (x : V) (hx : x ≠ 0) {n : ℕ}
    (b : Fin n → V) (a : Fin n → Dual F V) (hb : ∀ i, b i ≠ 0)
    (h : ∀ i, a i (b i) = 0)
    (hsep : ∀ i j, ∀ c d : F, b i = c • b j → a i = d • a j → i = j)
    (hc : ∀ i j, i < j → a i (b j) = 0 → a j (b i) = 0) :
    18 * #(univ.filter fun i => ¬a i x = 0) * (q - 1) ≤ (65 * D - 94) * q ^ (D+1) := by
  let H := univ.filter fun u : Dual F V => u x = 1
  let I := univ.filter fun i => ¬a i x = 0
  have hm : #H = q ^ D := by rw [show #H = _ from degree_eq hq hD hx,Nat.add_sub_cancel]
  have hbound : #I * ((q-1) * q^(D-1)) ≤
      ∑ u ∈ H, #(I.filter (fun i => ¬u (b i) = 0)) := by
    have hh := sum_le_sum (s := I) (fun i _ => chart_choices hq hD hd hx (hb i))
    rw [sum_const,smul_eq_mul] at hh
    simp_rw [card_filter] at hh ⊢
    rw [sum_comm] at hh
    exact hh
  have hh := sum_le_sum (s := H) (fun u hu =>
    kept_count hq hD hd b a h hsep hc (mem_filter.mp hu).2
      (I.filter (fun i => ¬u (b i) = 0)) fun i hi =>
        ⟨(mem_filter.mp (mem_filter.mp hi).1).2,(mem_filter.mp hi).2⟩)
  rw [← mul_sum,sum_const,smul_eq_mul,hm] at hh
  have hp : 0 < q := hq ▸ Fintype.card_pos
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := D-1) hp)
  calc
    _ = 18 * (#I * ((q-1) * q^(D-1))) := by change 18 * #I * _ * _ = _; ring
    _ ≤ _ := (Nat.mul_le_mul_left _ hbound).trans hh
    _ = _ := by
      rw [mul_assoc _ (q^(D+1)),← pow_add,show D+1+(D-1)=D+D by omega,pow_add]
      ring

private lemma nonzero_values (hq : Fintype.card F = q) (hD : finrank F V = D+1)
    {a : Dual F V} (ha : a ≠ 0) :
    #(univ.filter fun x => ¬a x = 0) = (q-1)*q^D := by
  have hh := card_filter_add_card_filter_not (s := univ) (fun x => a x = 0)
  have hker : #(univ.filter fun x => a x = 0) = q ^ D := by
    change #(univ.filter fun x => x ∈ LinearMap.ker a) = _
    rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := F),hq,hyperplane_rank hD ha]
  rw [hker,card_univ,card_vector hq hD,pow_succ'] at hh
  rw [Nat.sub_mul,one_mul]
  omega

theorem projective_bound {n : ℕ}
    (hq : Fintype.card F = q) (hD : finrank F V = D + 1) (hD2 : 2 ≤ D)
    (b : Fin n → V) (a : Fin n → Dual F V)
    (hb : ∀ i, b i ≠ 0) (ha : ∀ i, a i ≠ 0) (h : ∀ i, a i (b i) = 0)
    (hd : ∀ i j, ∀ c d : F, b i = c • b j → a i = d • a j → i = j)
    (hc : ∀ i j, i < j → a i (b j) = 0 → a j (b i) = 0) :
    18 * n * (q - 1)^2 ≤ (65 * D - 94) * (q^(D+1) - 1) * q := by
  let g (x : V) := #(univ.filter fun i => ¬a i x = 0)
  have h₁ : ∑ x ∈ univ.erase 0, g x = n * ((q-1) * q^D) := by
    rw [← add_zero (∑ x ∈ univ.erase 0, g x), ← show g 0 = 0 by simp [g],
      sum_erase_add _ _ (mem_univ (0 : V))]
    unfold g
    simp_rw [card_filter]
    rw [sum_comm]
    simp_rw [← card_filter]
    exact (sum_const_nat (fun i _ => nonzero_values hq hD (ha i))).trans
      (by rw [card_univ,Fintype.card_fin])
  have hh := sum_le_sum (s := univ.erase 0) (fun x hx =>
    pivot_bound hq hD hD2 x (mem_erase.mp hx).1 b a hb h hd hc)
  rw [← sum_mul,← mul_sum,h₁,sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),
    card_univ,card_vector hq hD,pow_succ] at hh
  have hp : 0 < q := hq ▸ Fintype.card_pos
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := D) hp)
  rw [pow_succ q D]
  nlinarith only [hh]

end
end OrderedFlags
