module

public import SparseColours.VectorDefs
public import SparseColours.Bipartite
public import SparseColours.Peeling

/-! A dense induced subgraph forced by failure of proper colouring. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace SparseColours.VectorLaw
open Occ

variable {V : Type} [Fintype V] {m : ℕ}

/-- Edges induced by the specified vertex set, keeping multiplicities. -/
def inside (S : Finset V) (x : Graph V) : Graph V :=
  x.filter (fun e => e.val.1 ∈ S ∧ e.val.2 ∈ S)

private theorem inside_erase (v : V) (S : Finset V) (x : Graph V) :
    inside (S.erase v) x = dropAt (inside S x) v := by
  rw [inside,dropAt,inside,Multiset.filter_filter]
  apply Multiset.filter_congr
  intro e _
  simp only [mem_erase,incident]
  grind

private theorem small_palette {p : ℕ} [NeZero p] (S : Finset V) (x : Graph V) (hs : S.card ≤ p) :
    opt p (inside S x) ≤ 0 := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card S ≤ Fintype.card (Fin p) by simpa)
  let c (v : V) : Fin p := if hv : v ∈ S then f ⟨v,hv⟩ else 0
  refine (feasible_iff _).mpr ⟨c,?_⟩
  intro e he
  have h := (Multiset.mem_filter.mp he).2
  simp only [c,dite_true,h.1,h.2]
  intro heq
  exact (mem_offDiag.mp e.property).2.2
    (congrArg Subtype.val (f.injective heq))

private theorem degree_sum (S : Finset V) (x : Graph V)
    (hx : ∀ e ∈ x, e.val.1 ∈ S ∧ e.val.2 ∈ S) :
    (∑ v ∈ S, (star x v).card) = 2*x.card := by
  induction x using Multiset.induction_on with
  | empty => simp [star]
  | cons e x ih =>
    obtain ⟨h₁,h₂⟩ := hx e (Multiset.mem_cons_self _ _)
    have hne := (mem_offDiag.mp e.property).2.2
    have he (v : V) : (star (e ::ₘ x) v).card =
        (star x v).card + ((if v = e.val.1 then 1 else 0) +
          (if v = e.val.2 then 1 else 0)) := by
      by_cases h : incident v e = true
      · rw [star,Multiset.filter_cons,ite_eq_left h,Multiset.card_add,
          Multiset.card_singleton]
        simp only [incident,decide_eq_true_eq] at h
        unfold star
        split_ifs <;> grind
      · rw [star,Multiset.filter_cons,ite_eq_right h]
        simp only [incident,decide_eq_true_eq] at h
        unfold star
        split_ifs <;> grind
    simp only [he,sum_add_distrib,sum_ite_eq',ite_eq_left h₁,ite_eq_left h₂,
      ih (fun a ha => hx a (Multiset.mem_cons_of_mem ha)),Multiset.card_cons]
    omega

theorem excess_positive {p : ℕ} (hp : 3 ≤ p) : 0 < paletteExcess p := by
  have h := Nat.mul_le_mul (show 4 ≤ p+1 by omega) (show 1 ≤ p-2 by omega)
  unfold paletteExcess
  omega

theorem clique_size {p : ℕ} (hp : 3 ≤ p) :
    (p+1).choose 2 = p+1 + paletteExcess p := by
  have h : (p+1)*p = (p+1)*(p-2) + (p+1)*2 := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (show 2 ≤ p by omega)]
  rw [Nat.choose_two_right,Nat.add_sub_cancel,h,Nat.add_mul_div_right _ _ (by decide)]
  exact Nat.add_comm _ _

private theorem degree_excess {p k e : ℕ} (hp : 3 ≤ p) (hk : p+1 ≤ k) (he : k*p ≤ 2*e) :
    k + paletteExcess p ≤ e := by
  have hh := Nat.mul_le_mul_right (p-2) hk
  have hu : k*(p-2)+k*2 = k*p := by
    rw [← Nat.mul_add,Nat.sub_add_cancel (show 2 ≤ p by omega)]
  unfold paletteExcess
  omega

/-- Minimality forces degree at least p. Together with the vertex count this
gives at least the edge excess of the complete graph on p+1 vertices. -/
theorem dense_witness {p : ℕ} [NeZero p] (hp : 3 ≤ p) (x : Graph V) (hx : 0 < opt p x) :
    ∃ S : Finset V, p+1 ≤ S.card ∧ S.card + paletteExcess p ≤ (inside S x).card := by
  let bad := univ.filter (fun S : Finset V => 0 < opt p (inside S x))
  have hu : inside univ x = x := by simp [inside]
  have hne : bad.Nonempty := ⟨univ,mem_filter.mpr ⟨mem_univ _,by rwa [hu]⟩⟩
  obtain ⟨S,hS,hmin⟩ := exists_min_image bad Finset.card hne
  have hs := (mem_filter.mp hS).2
  have hlarge : p+1 ≤ S.card := by
    by_contra! h
    exact hs.not_ge (small_palette (p:=p) S x (by omega))
  have hdeg (v : V) (hv : v ∈ S) : p ≤ (star (inside S x) v).card := by
    by_contra! h
    have hh : S.erase v ∈ bad := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rwa [inside_erase,← peel_one p _ _ h]
    have he := hmin _ hh
    rw [card_erase_of_mem hv] at he
    omega
  have h := sum_le_sum hdeg
  rw [degree_sum S (inside S x) (fun _ he => (Multiset.mem_filter.mp he).2),
    sum_const,smul_eq_mul] at h
  exact ⟨S,hlarge,degree_excess hp hlarge h⟩

def excess (A : ℕ) (S : Finset V) (x : Graph V) : ℝ :=
  if S.card+A ≤ (inside S x).card then 1 else 0

theorem union_bound {p : ℕ} [NeZero p] (hp : 3 ≤ p) (x : Graph V) :
    1 - feasible p 0 x ≤
      ∑ k ∈ Icc (p+1) (Fintype.card V),
        ∑ S ∈ univ.powersetCard k, excess (paletteExcess p) S x := by
  have hpos (S : Finset V) : 0 ≤ excess (paletteExcess p) S x := by
    unfold excess
    split <;> norm_num
  have hq (k : ℕ) : 0 ≤ ∑ S ∈ univ.powersetCard k, excess (paletteExcess p) S x :=
    sum_nonneg fun S _ => hpos S
  by_cases hx : opt p x ≤ 0
  · rw [feasible,ite_eq_left hx,sub_self]
    exact sum_nonneg fun k _ => hq k
  obtain ⟨S,hs,hh⟩ := dense_witness hp x (lt_of_not_ge hx)
  have hm : S ∈ univ.powersetCard S.card := mem_powersetCard.mpr ⟨subset_univ _,rfl⟩
  have ht : S.card ∈ Icc (p+1) (Fintype.card V) := mem_Icc.mpr ⟨hs,S.card_le_univ⟩
  refine le_trans ?_ ((single_le_sum (fun T _ => hpos T) hm).trans
    (single_le_sum (fun k _ => hq k) ht))
  rw [feasible,ite_eq_right hx,sub_zero,excess,ite_eq_left hh]

private def moment (S : Finset V) (u : ℝ) (x : Graph V) := u^(inside S x).card

private theorem moment_step (hn : 2 ≤ Fintype.card V) (S : Finset V)
    {u : ℝ} (hu : 1 ≤ u) (x : Graph V) :
    avg (fun e => moment S u (e ::ₘ x)) ≤
      Real.exp (((S.card:ℝ)/Fintype.card V)^2*u) * moment S u x := by
  have := pair_nonempty hn
  have hp : 0 ≤ u := zero_le_one.trans hu
  have hM : 0 ≤ moment S u x := pow_nonneg hp _
  let p (e : Pair V) : ℝ := if e.val.1 ∈ S ∧ e.val.2 ∈ S then 1 else 0
  have hs (e : Pair V) : moment S u (e ::ₘ x) = (1 + p e * (u-1)) * moment S u x := by
    unfold moment inside p
    rw [Multiset.filter_cons,Multiset.card_add]
    split
    · simp only [Multiset.card_singleton,pow_add,pow_one]
      ring
    · simp
  simp only [hs,avg_mul,avg_add,avg_const]
  apply mul_le_mul_of_nonneg_right _ hM
  refine le_trans ?_ (Real.add_one_le_exp _)
  have h : avg p ≤ ((S.card:ℝ)/Fintype.card V)^2 := both_endpoints hn S
  have hp' : 0 ≤ avg p := avg_nonneg (fun _ => by unfold p; split <;> norm_num)
  linarith only [mul_le_mul_of_nonneg_right h hp,hp']

private theorem moment_bound (hn : 2 ≤ Fintype.card V) (S : Finset V)
    {u : ℝ} (hu : 1 ≤ u) (m : ℕ) :
    draws (moment S u) m 0 ≤ Real.exp (m * (((S.card:ℝ)/Fintype.card V)^2*u)) := by
  induction m with
  | zero => simp [draws,moment,inside]
  | succ m ih =>
    rw [draws_succ]
    refine (draws_le (moment_step hn S hu) m 0).trans ?_
    rw [draws_mul]
    refine (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add,Nat.cast_succ]
    congr 1
    ring

theorem excess_bound (A : ℕ) (hn : 2 ≤ Fintype.card V) (hm : 128*m ≤ Fintype.card V)
    (S : Finset V) (hs : 1 ≤ S.card) :
    draws (excess A S) m 0 ≤
      Real.exp (S.card:ℝ) * ((S.card:ℝ)/(128*Fintype.card V))^(S.card+A) := by
  have hn' : 0 < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hs' : 0 < (S.card:ℝ) := by exact_mod_cast (by omega : 0 < S.card)
  have hm' : 128*(m:ℝ) ≤ Fintype.card V := by exact_mod_cast hm
  let u := 128 * (Fintype.card V : ℝ) / S.card
  have hu : 1 ≤ u := by
    unfold u
    rw [le_div_iff₀ hs']
    have h : (S.card:ℝ) ≤ Fintype.card V := by exact_mod_cast S.card_le_univ
    linarith only [h,hn']
  have hp (x : Graph V) : u^(S.card+A) * excess A S x ≤ moment S u x := by
    unfold excess moment
    split
    · rename_i h
      rw [mul_one]
      exact pow_le_pow_right₀ hu h
    · rw [mul_zero]
      exact pow_nonneg (zero_le_one.trans hu) _
  have h := (draws_le hp m 0).trans (moment_bound hn S hu m)
  rw [draws_mul,mul_comm] at h
  have hscale : (m:ℝ)*(((S.card:ℝ)/Fintype.card V)^2*u) ≤ S.card := by
    unfold u
    field_simp
    linarith only [hm']
  have hpow : ((S.card:ℝ)/(128*Fintype.card V))^(S.card+A) = (u^(S.card+A))⁻¹ := by
    rw [← inv_pow]
    unfold u
    rw [inv_div]
  rw [hpow,← div_eq_mul_inv,le_div_iff₀ (pow_pos (zero_lt_one.trans_le hu) _)]
  exact h.trans (Real.exp_le_exp.mpr hscale)

end SparseColours.VectorLaw
