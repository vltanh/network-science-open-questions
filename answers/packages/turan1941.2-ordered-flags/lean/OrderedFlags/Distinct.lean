module

public import OrderedFlags.Spread

@[expose] public section

namespace OrderedFlags

open Finset
open Module
open scoped Classical
noncomputable section

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
variable [Fintype F] [Fintype V] [FiniteDimensional F V] {q D : ℕ}

private lemma ordered_cut {n k : ℕ} (E : Finset (Fin n)) (hk : k ≤ #E) :
    ∃ S T : Finset (Fin n), S ⊆ E ∧ T ⊆ E ∧ #S = k ∧ #S + #T = #E ∧
      ∀ i ∈ S, ∀ j ∈ T, i < j := by
  let e := E.orderEmbOfFin rfl
  let g := e ∘ Fin.castLE hk
  let S := univ.image g
  have hs : S ⊆ E := by
    intro i hi
    obtain ⟨u,_,rfl⟩ := mem_image.mp hi
    exact E.orderEmbOfFin_mem rfl _
  refine ⟨S,E \ S,hs,sdiff_subset,?_,?_,?_⟩
  · unfold S
    rw [card_image_of_injective _ (e.injective.comp (Fin.castLE_injective hk)),
      card_univ,Fintype.card_fin]
  · rw [card_sdiff_of_subset hs,Nat.add_sub_of_le (card_le_card hs)]
  intro i hi j hj
  obtain ⟨u,_,rfl⟩ := mem_image.mp hi
  obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
  obtain ⟨v,rfl⟩ := (congrArg (fun T : Set (Fin n) => j ∈ T) (E.range_orderEmbOfFin rfl)).mpr hj
  by_cases hv : v.val < k
  · exact False.elim (hj' (mem_image.mpr ⟨⟨v.val,hv⟩, mem_univ _, rfl⟩))
  exact e.strictMono (show u.val < v.val by omega)

private lemma optimize {x y Q : ℕ} (hQ : 0 < Q) (hq : 2 ≤ q) (hx : x = 5 * Q / 2)
    (h : 21*x*y + 30*q*y ≤ 25 * Q^2 + 30*Q*y) :
    18 * (x+y) ≤ 65 * Q := by
  have hl : 45 * Q * y ≤ 50 * Q^2 := by
    have h' : 105*Q ≤ 42*x + 60*q := by omega
    nlinarith only [h, Nat.mul_le_mul_right y h']
  have hm : 9*y ≤ 10*Q := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 5*Q by positivity)
    nlinarith only [hl]
  omega

variable {n : ℕ} (f : Fin n → Flag F V)

lemma class_size (hq : Fintype.card F = q) (hD : finrank F V = D) (hd : 2 ≤ D)
    (hf : Function.Injective f) (hc : Consistent f) (r : ℕ) :
    18 * #(univ.filter fun i => level f i = r) ≤ 65 * q ^ D := by
  let E := univ.filter fun i => level f i = r
  let k := 5 * q ^ D / 2
  change 18 * #E ≤ _
  by_cases hk : k < #E
  swap
  · unfold k at hk
    omega
  obtain ⟨S,T,hS,hT,h₁,h₂,he⟩ := ordered_cut E hk.le
  have ht : T.Nonempty := card_pos.mp (by omega)
  have hq' : 2 ≤ q := hq ▸ Fintype.one_lt_card
  have h := rank_cut f hq hD hd hf hc (r := r)
    (fun _ h => (mem_filter.mp (hS h)).2) (fun _ h => (mem_filter.mp (hT h)).2) he ht
  rw [← h₂]
  exact optimize (by positivity) hq' h₁ h

theorem distinct_bound
    (hq : Fintype.card F = q) (hD : finrank F V = D) (hD2 : 2 ≤ D)
    (f : Fin n → Flag F V) (hf : Function.Injective f) (hc : Consistent f) :
    18 * n ≤ (65 * D - 94) * q ^ D := by
  let E (r : ℕ) := univ.filter fun i => level f i = r
  have hb : #(E 1) ≤ q ^ D := by
    rw [← card_dual hq hD,← card_univ]
    apply card_le_card_of_injOn (row f) (fun _ _ => mem_univ _)
    intro i hi j hj hij
    let R := (E 1).filter fun z => row f z = row f j
    have h : #R ≤ q ^ (1 - 1 : ℕ) := row_size f hq hf hc
      (S := R) (a := row f j) (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2)
      (fun _ h => (mem_filter.mp h).2)
    rw [Nat.sub_self,pow_zero] at h
    exact card_le_one.mp h _ (mem_filter.mpr ⟨hi,hij⟩) _ (mem_filter.mpr ⟨hj,rfl⟩)
  have he : #(E D) ≤ q ^ D := by
    rw [← card_vector hq hD,← card_univ]
    apply card_le_card_of_injOn (col f) (fun _ _ => mem_univ _)
    intro i hi j hj hij
    let R := (E D).filter fun z => col f z = col f j
    have h : #R ≤ q ^ (D-D) := col_size f hq hD hf hc (S := R) (b := col f j)
      (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2) (fun _ h => (mem_filter.mp h).2)
    rw [Nat.sub_self,pow_zero] at h
    exact card_le_one.mp h _ (mem_filter.mpr ⟨hi,hij⟩) _ (mem_filter.mpr ⟨hj,rfl⟩)
  have hI : Icc 1 D = insert 1 (insert D (Ioo 1 D)) := by ext; simp; omega
  have hsum : n = ∑ r ∈ Icc 1 D, #(E r) := by
    conv_lhs => rw [← Fintype.card_fin n,← card_univ]
    exact card_eq_sum_card_fiberwise (f := level f) (t := Icc 1 D)
      fun i _ => mem_Icc.mpr ⟨level_pos f i,height_le hD _ _⟩
  rw [hI,sum_insert (by simp; omega),sum_insert (by simp)] at hsum
  have hmid := sum_le_sum (s := Ioo 1 D) fun r _ => class_size f hq hD hD2 hf hc r
  rw [← mul_sum,sum_const,smul_eq_mul,Nat.card_Ioo] at hmid
  change 18 * (∑ r ∈ Ioo 1 D, #(E r)) ≤ _ at hmid
  rw [hsum]
  have hp : (65 * D - 94) * q ^ D = 36 * q ^ D + (D-1-1) * (65 * q ^ D) := by
    rw [show 65 * D - 94 = 36 + (D - 1 - 1)*65 by omega, add_mul,mul_assoc]
  rw [hp]
  omega

end
end OrderedFlags
