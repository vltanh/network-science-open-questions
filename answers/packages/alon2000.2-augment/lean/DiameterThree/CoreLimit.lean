module

public import DiameterThree.Optimum
public import LeanPool.MooreBound.DegreeDiameter.Theorem11FromProposition31

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DiameterThree

open MooreBound.DegreeDiameter Filter Topology

lemma ck_le {d : ℕ} (hd : 7 ≤ d) : nKD 3 d ≤ coreOrder d := by
  have b : BddAbove (orders d) := ⟨moore d,orders_bounded hd⟩
  apply le_csSup b
  obtain ⟨V,G,fin,hg,deg,diam⟩ := nKD_admissible 3 d
  let _ := Fintype.ofFinite V
  refine ⟨V,inferInstance,G,by simpa [Nat.card_eq_fintype_card] using hg,?_,?_⟩
  · intro i
    have a := deg i
    rw [SimpleGraph.ncard_neighborSet] at a
    exact a
  intro i j
  have a := (SimpleGraph.ediam_le_iff.mp diam) i j
  obtain ⟨p,t⟩ := SimpleGraph.exists_walk_of_edist_ne_top (lt_of_le_of_lt a
    (ENat.natCast_lt_top _)).ne
  have hp : p.length ≤ 3 := by exact_mod_cast t.trans_le a
  obtain ⟨⟨⟨v,h⟩,⟨⟨w,g⟩,⟨⟨y,f⟩,_⟩⟩⟩,e⟩ := exists_bfsRouteCode_endpoint_of_walk p hp
  change y = j at e
  subst y
  exact ⟨v,w,h,g,f⟩

lemma ck_lower (ε : ℝ) (he : 0 < ε) :
    ∃ m : ℕ, 7 ≤ m ∧ ∀ d : ℕ, m ≤ d →
      (1-ε)*((d:ℝ)+1)^3 ≤ (coreOrder d : ℝ) - (d:ℝ)^2 := by
  have f := theorem_1_1_from_proposition_3_1 (show 0 < (3:ℕ) by decide)
  have p : Tendsto (fun d : ℕ => (d : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have q : Tendsto (fun d : ℕ => (1-ε)*(1+(d:ℝ)⁻¹)^3+(d:ℝ)⁻¹) atTop (𝓝 (1-ε)) := by
    simpa using ((tendsto_const_nhds (x := (1-ε))).mul
      (((tendsto_const_nhds (x := (1:ℝ))).add p).pow 3)).add p
  obtain ⟨m,hm⟩ := eventually_atTop.1 (((tendsto_order.mp q).2 (1-ε/2) (by linarith)).and
    ((tendsto_order.mp f).1 (1-ε/2) (by linarith)))
  refine ⟨max m 7, le_max_right _ _,fun d hd => ?_⟩
  have t := lt_trans (hm d (by omega)).1 (hm d (by omega)).2
  have x : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have y : (nKD 3 d:ℝ) ≤ coreOrder d := by exact_mod_cast ck_le (by omega : 7 ≤ d)
  field_simp at t
  linarith

/-- Sharp leading constant uniformly over positive orders as the degree bound grows. See `thm:uniform`. -/
theorem uniformAsymptotic (ε : ℝ) (hε : 0 < ε) :
    ∃ D₀, ∀ D ≥ D₀, ∀ n : ℕ, 0 < n →
      (1 - ε) * (min n (D^3) : ℕ) ≤ (savings ConnectedWitness n D : ℝ) ∧
      savings ConnectedWitness n D ≤ savings Witness n D ∧
      savings Witness n D ≤ min n (moore D) := by
  obtain ⟨m,hm,hs⟩ := ck_lower ε hε
  refine ⟨max m (m^3), fun D hd n hn => ⟨?_,sandwich _ _ (by omega)⟩⟩
  by_cases e : 1 ≤ ε
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)).trans
      (Nat.cast_nonneg _)
  by_cases a : n ≤ D+1
  · refine le_trans (mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith)) ?_
    exact_mod_cast (min_le_left n _).trans (clique_savings hn a)
  obtain ⟨d,g,l,t,u⟩ := scale (n := n) (D := D) (m := m) (by omega) (by omega)
  have k : 7 ≤ d := by omega
  have z := core_lower k l (((core_exists k).2.2.trans (moore_cube k)).trans t)
  have y : coreOrder d ≤ savings ConnectedWitness n D + d^2 := by
    have : d*(d-1) ≤ d^2 := by rw [sq]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have p : (coreOrder d:ℝ) ≤ (savings ConnectedWitness n D : ℝ)+(d:ℝ)^2 := by
    exact_mod_cast y
  have r : ((min n (D^3) : ℕ):ℝ) ≤ ((d:ℝ)+1)^3 := by exact_mod_cast u
  exact (mul_le_mul_of_nonneg_left r (by linarith : 0 ≤ 1-ε)).trans
    ((hs d g).trans (by linarith))

/-- Failure of every real quadratic bound at each sufficiently large actual degree and every order at least its cube. See `thm:impossible`. -/
theorem quadraticImpossible (C : ℝ) :
    ∃ D₀, ∀ D ≥ D₀, ∀ n ≥ D^3, ∃ b, ExactWitness n D b ∧
      (b : ℝ) + C * (D:ℝ)^2 < n := by
  obtain ⟨m,hm,h⟩ := ck_lower (1/2) (by norm_num)
  obtain ⟨v,hv⟩ := exists_nat_gt (2*C)
  refine ⟨max m v,fun D hd n hn => ?_⟩
  have a : 7 ≤ D := by omega
  have b : coreOrder D ≤ n :=
    ((core_exists a).2.2.trans (moore_cube a)).trans hn
  have c : D < n := by
    have : 1 < D^2 := by nlinarith
    exact lt_of_lt_of_le (by nlinarith) hn
  refine ⟨_,saturate (attain a le_rfl b) c,?_⟩
  have u : (7:ℝ) ≤ D := by exact_mod_cast a
  have t : 2*C < D := hv.trans_le (by exact_mod_cast (by omega : v ≤ D))
  push_cast [Nat.cast_sub b, Nat.cast_sub (show 1 ≤ D by omega)]
  nlinarith [h D (by omega),mul_lt_mul_of_pos_right t (show 0 < (D:ℝ)^2 by positivity)]

end DiameterThree
