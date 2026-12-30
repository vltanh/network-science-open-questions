module

public import SparseColours.Bipartite
public import SparseColours.Peeling

/-! A dense induced subgraph forced by failure of proper three-colourability. -/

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

private theorem small_palette (S : Finset V) (x : Graph V) (hs : S.card ≤ 3) :
    opt 3 (inside S x) ≤ 0 := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card S ≤ Fintype.card (Fin 3) by simpa)
  let c (v : V) : Fin 3 := if hv : v ∈ S then f ⟨v,hv⟩ else 0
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

/-- Minimality forces degree at least three. Together with the vertex count
this gives two more internal edges than vertices, even for a multigraph. -/
theorem dense_witness (x : Graph V) (hx : 0 < opt 3 x) :
    ∃ S : Finset V, 4 ≤ S.card ∧ S.card+2 ≤ (inside S x).card := by
  let bad := univ.filter (fun S : Finset V => 0 < opt 3 (inside S x))
  have hu : inside univ x = x := by simp [inside]
  have hne : bad.Nonempty := ⟨univ,mem_filter.mpr ⟨mem_univ _,by rwa [hu]⟩⟩
  obtain ⟨S,hS,hmin⟩ := exists_min_image bad Finset.card hne
  have hs := (mem_filter.mp hS).2
  have hfour : 4 ≤ S.card := by
    by_contra! h
    exact hs.not_ge (small_palette S x (by omega))
  have hdeg (v : V) (hv : v ∈ S) : 3 ≤ (star (inside S x) v).card := by
    by_contra! h
    have hh : S.erase v ∈ bad := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rwa [inside_erase,← peel_one 3 _ _ h]
    have he := hmin _ hh
    rw [card_erase_of_mem hv] at he
    omega
  have h := sum_le_sum hdeg
  rw [degree_sum S (inside S x) (fun _ he => (Multiset.mem_filter.mp he).2),
    sum_const,smul_eq_mul] at h
  exact ⟨S,hfour,by omega⟩

def excess (S : Finset V) (x : Graph V) : ℝ :=
  if S.card+2 ≤ (inside S x).card then 1 else 0

theorem union_bound (x : Graph V) :
    1 - feasible 3 0 x ≤
      ∑ k ∈ Icc 4 (Fintype.card V), ∑ S ∈ univ.powersetCard k, excess S x := by
  have hp (S : Finset V) : 0 ≤ excess S x := by unfold excess; split <;> norm_num
  have hq (k : ℕ) : 0 ≤ ∑ S ∈ univ.powersetCard k, excess S x :=
    sum_nonneg fun S _ => hp S
  by_cases hx : opt 3 x ≤ 0
  · rw [feasible,ite_eq_left hx,sub_self]
    exact sum_nonneg fun k _ => hq k
  obtain ⟨S,hs,hh⟩ := dense_witness x (lt_of_not_ge hx)
  have hm : S ∈ univ.powersetCard S.card := mem_powersetCard.mpr ⟨subset_univ _,rfl⟩
  have ht : S.card ∈ Icc 4 (Fintype.card V) := mem_Icc.mpr ⟨hs,S.card_le_univ⟩
  refine le_trans ?_ ((single_le_sum (fun T _ => hp T) hm).trans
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

theorem excess_bound (hn : 2 ≤ Fintype.card V) (hm : 128*m ≤ Fintype.card V)
    (S : Finset V) (hs : 4 ≤ S.card) :
    draws (excess S) m 0 ≤
      Real.exp (S.card:ℝ) * ((S.card:ℝ)/(128*Fintype.card V))^(S.card+2) := by
  have hn' : 0 < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hs' : 0 < (S.card:ℝ) := by exact_mod_cast (by omega : 0 < S.card)
  have hm' : 128*(m:ℝ) ≤ Fintype.card V := by exact_mod_cast hm
  let u := 128 * (Fintype.card V : ℝ) / S.card
  have hu : 1 ≤ u := by
    unfold u
    rw [le_div_iff₀ hs']
    have h : (S.card:ℝ) ≤ Fintype.card V := by exact_mod_cast S.card_le_univ
    linarith only [h,hn']
  have hp (x : Graph V) : u^(S.card+2) * excess S x ≤ moment S u x := by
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
  have hpow : ((S.card:ℝ)/(128*Fintype.card V))^(S.card+2) = (u^(S.card+2))⁻¹ := by
    rw [← inv_pow]
    unfold u
    rw [inv_div]
  rw [hpow,← div_eq_mul_inv,le_div_iff₀ (pow_pos (zero_lt_one.trans_le hu) _)]
  exact h.trans (Real.exp_le_exp.mpr hscale)

end SparseColours.VectorLaw
