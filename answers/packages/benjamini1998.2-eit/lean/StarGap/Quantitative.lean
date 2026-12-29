module

public import StarGap.QuantDefs
public import StarGap.Product

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StarGap

variable {V B Ω : Type}

theorem fans_count (U : Finset V) (P : Finset V → Prop) (hp : colors U P) :
    (#(goodPairs U P) : ℝ) * ↑(#U-2) = #(triples U P) + (#(doubleTriples U P) : ℝ) := by
  have hf (e : Finset V) (he : e ∈ goodPairs U P) :
      (∑ _ ∈ fan U e, (1:ℝ)) = ↑(#U-2) := by
    obtain ⟨he, he'⟩ := mem_powersetCard.mp (mem_filter.mp he).1
    simp [fan_size U e he he']
  calc
    _ = ∑ e ∈ goodPairs U P, ∑ _ ∈ fan U e, (1:ℝ) := by
      rw [sum_congr rfl hf, sum_const, nsmul_eq_mul]
    _ = ∑ F ∈ triples U P, (1 + if multiplicity U P F = 2 then 1 else 0 : ℝ) := by
      rw [gather _ _ _ hp.1]
      refine sum_congr rfl fun F hF => ?_
      rcases hp.2.2 F hF with h | h <;> norm_num [h]
    _ = _ := by simp [sum_add_distrib, doubleTriples]

theorem double_linear (U : Finset V) (P : Finset V → Prop) (hp : colors U P)
    (h : Finset V → ℝ) :
    (∑ F ∈ (U.powersetCard 3).filter P,
      (-2 * ((multiplicity U P F : ℝ) - 1) * h F + (h F)^2)) =
      -2 * (∑ F ∈ doubleTriples U P, h F) + ∑ F ∈ triples U P, (h F)^2 := by
  rw [sum_add_distrib, doubleTriples, sum_filter (fun F => multiplicity U P F = 2), mul_sum]
  congr 1
  refine sum_congr rfl fun F hF => ?_
  rcases hp.2.2 F hF with hm | hm <;> norm_num [hm]

theorem fans_cost (U : Finset V) (P : Finset V → Prop) (hp : colors U P)
    (h : Finset V → ℝ) :
    (∑ e ∈ goodPairs U P, (∑ F ∈ fan U e, h F)^2) ≤
      (↑(#U-2) : ℝ) * (2 * ∑ F ∈ triples U P, (h F)^2) := by
  calc
    _ ≤ ∑ e ∈ goodPairs U P, (↑(#U-2) : ℝ) * ∑ F ∈ fan U e, (h F)^2 := by
      refine sum_le_sum fun e he => ?_
      obtain ⟨he, he'⟩ := mem_powersetCard.mp (mem_filter.mp he).1
      simpa [fan_size U e he he'] using
        square_cs (fan U e) (fun _ => 1) h (by intros; norm_num)
    _ ≤ _ := by
      rw [← mul_sum, gather _ _ _ hp.1, mul_sum (triples U P)]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun F hF => ?_) (by positivity)
      rcases hp.2.2 F hF with hm | hm <;>
        exact mul_le_mul_of_nonneg_right (by norm_num [hm]) (sq_nonneg _)

/-- Upper bound after summing the squares over all connecting pairs. See `eq:loss`. -/
theorem starLoss {V : Type} (U : Finset V) (t : ℝ) (h : Finset V → ℝ)
    (hm : 3 ≤ #U) (ht : 0 < t) (ht' : t < 1) (P : Finset V → Prop) (hp : colors U P) :
    eventMass U.powerset (tilted U t h) P - eventMass U.powerset (atom U t) P ≤
      t^3 * (1-t)^(#U-3) *
        (-2 * (∑ F ∈ doubleTriples U P, h F) +
          (1 + 2 * (↑(#U-2) : ℝ) * (t / (1-t))) * ∑ F ∈ triples U P, (h F)^2) := by
  rw [starDelta _ _ _ hm ht' _ hp.1 hp.2.1, double_linear _ _ hp]
  have h0 := sub_pos.mpr ht'
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left (fans_cost U P hp h)
    (show 0 ≤ t / (1-t) from by positivity)]

/-- The exact constant-tilt identity with the number of double triples left explicit.
See `eq:flat`. -/
theorem constantDelta {V : Type} (U : Finset V) (t ε : ℝ)
    (hm : 3 ≤ #U) (ht : t < 1) (P : Finset V → Prop) (hp : colors U P) :
    let k := (↑(#U-2) : ℝ)
    eventMass U.powerset (tilted U t (fun _ => ε)) P - eventMass U.powerset (atom U t) P =
      t^3 * (1-t)^(#U-3) *
        (#(goodPairs U P) * k * (1 + k * (t / (1-t))) * ε^2 -
          #(doubleTriples U P) * (2*ε + ε^2)) := by
  dsimp only
  rw [starDelta _ _ _ hm ht _ hp.1 hp.2.1, double_linear _ _ hp]
  have hf (e : Finset V) (he : e ∈ goodPairs U P) :
      (∑ _ ∈ fan U e, ε)^2 = ((↑(#U-2) : ℝ) * ε)^2 := by
    obtain ⟨he, he'⟩ := mem_powersetCard.mp (mem_filter.mp he).1
    simp [fan_size U e he he']
  rw [sum_congr rfl hf]
  simp only [sum_const, nsmul_eq_mul]
  congr 1
  linarith only [congrArg (fun z => z * ε^2) (fans_count U P hp)]

theorem sum_links (L T : Finset (Finset V)) (h : L ⊆ T) :
    ∑ F ∈ T, hit (F ∈ L) = (#L : ℝ) := by
  rw [← sum_subset h (fun F _ hn => hit_false hn), sum_congr rfl
    (fun F (hf : F ∈ L) => hit_true hf)]
  simp

theorem links_bound (U : Finset V) (P : Finset V → Prop) (hp : colors U P)
    (D ξ : ℝ) (hm : 3 ≤ #U) (hd : (#U : ℝ) ≤ D)
    (L : Finset (Finset V)) (hl : L ⊆ doubleTriples U P) :
    (∑ F ∈ triples U P, (linkedTilt D ξ L F)^2) ≤
      2*ξ^2 * ((#(goodPairs U P) : ℝ) / D + #L) := by
  have hd' : 0 < D := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < #U)) hd
  have hT : L ⊆ triples U P := hl.trans (filter_subset _ _)
  have hk : (↑(#U-2) : ℝ) ≤ D :=
    le_trans (by exact_mod_cast Nat.sub_le #U 2) hd
  have he : (#(triples U P) : ℝ) ≤ #(goodPairs U P) * D := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hk (by positivity))
    rw [fans_count _ _ hp]
    exact le_add_of_nonneg_right (by positivity)
  calc
    _ ≤ ∑ F ∈ triples U P, (2 * (ξ / D)^2 + 2 * ξ^2 * hit (F ∈ L)) := by
      refine sum_le_sum fun F _ => ?_
      unfold linkedTilt
      by_cases hf : F ∈ L
      · rw [hit_true hf]
        linarith only [sq_nonneg (ξ / D - ξ)]
      · rw [hit_false hf]
        linarith only [sq_nonneg (ξ / D)]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_links _ _ hT]
      have hg := mul_le_mul_of_nonneg_right he (show 0 ≤ 2 * (ξ / D)^2 from by positivity)
      calc
        _ ≤ _ := add_le_add_left hg _
        _ = _ := by field_simp

/-- A larger tilt on linked triples produces a first-order saving at those triples.
See `eq:saving`. -/
theorem linkedDelta {V : Type} (U : Finset V) (t D ξ : ℝ) (hm : 3 ≤ #U)
    (hd : (#U : ℝ) ≤ D) (ht : 0 < t) (ht' : t < 1)
    (P : Finset V → Prop) (hp : colors U P)
    (links : Finset (Finset V)) (hl : links ⊆ doubleTriples U P) :
    eventMass U.powerset (tilted U t (linkedTilt D ξ links)) P -
      eventMass U.powerset (atom U t) P ≤ t^3 * (1-t)^(#U-3) *
        (-2 * (#(doubleTriples U P) * (ξ / D) + #links * ξ) +
          (1 + 2 * (↑(#U-2) : ℝ) * (t / (1-t))) *
          (2*ξ^2 * ((#(goodPairs U P) : ℝ) / D + #links))) := by
  refine (starLoss _ _ _ hm ht ht' P hp).trans ?_
  have he : (∑ F ∈ doubleTriples U P, linkedTilt D ξ links F) =
      #(doubleTriples U P) * (ξ / D) + #links * ξ := by
    simp only [linkedTilt, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
      sum_links _ _ hl]
    ring
  rw [he]
  have := sub_pos.mpr ht'
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left (links_bound _ _ hp D ξ hm hd _ hl) (by positivity)

theorem repair_identity (S : Finset Ω) (w : Ω → ℝ)
    (choices : Ω → Finset V) (repair : Ω → V → Ω)
    (hrepair : ∀ x ∈ S, ∀ y ∈ choices x, repair x y ∈ S) :
    ∑ z ∈ S, preimageWeight S w choices repair z =
      ∑ x ∈ S, w x * #(choices x) := by
  unfold preimageWeight
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [← mul_sum, sum_comm]
  have h (y) (hy : y ∈ choices x) : (∑ z ∈ S, hit (repair x y = z)) = 1 := by
    rw [sum_eq_single_of_mem (repair x y) (hrepair _ hx _ hy)]
    · simp
    · exact fun z _ hn => hit_false (Ne.symm hn)
  rw [sum_congr rfl h]
  simp

/-- The repair inequality averaged over exteriors, given the weight bound
on marked preimages. M is the number of connecting pairs, J twice the number
of double triples and L the number of linked connecting triples. See `eq:square`. -/
theorem squareMass {Ω V : Type} (S : Finset Ω) (w : Ω → ℝ)
    (choices : Ω → Finset V) (repair : Ω → V → Ω)
    (M J L : Ω → ℝ) (D C : ℝ) (hd : 6 ≤ D) (hc : 0 ≤ C)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hj : ∀ x ∈ S, 0 ≤ J x) (hl : ∀ x ∈ S, 0 ≤ L x)
    (hsize : ∀ x ∈ S, (D-3) * (M x - J x) ≤ #(choices x))
    (hrepair : ∀ x ∈ S, ∀ y ∈ choices x, repair x y ∈ S)
    (himage : ∀ z ∈ S, preimageWeight S w choices repair z ≤
      w z * (C * D * J z + C * D^2 * L z)) :
    (∑ x ∈ S, w x * M x) ≤ (2*C+1) * ∑ x ∈ S, w x * (J x + D * L x) := by
  have hd' : 0 < D := by linarith
  have he : 0 < D-3 := by linarith
  let W (f : Ω → ℝ) := ∑ x ∈ S, w x * f x
  let A : Ω → ℝ := fun x => J x + D * L x
  change W M ≤ (2*C+1) * W A
  have hAJ : W J ≤ W A := sum_le_sum fun x hx =>
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg hd'.le (hl x hx))) (hw x hx)
  have hA : 0 ≤ W A :=
    le_trans (sum_nonneg fun x hx => mul_nonneg (hw x hx) (hj x hx)) hAJ
  have hb : (D-3) * (W M - W J) ≤ C * D * W A := by
    calc
      _ ≤ ∑ x ∈ S, w x * #(choices x) := by
        unfold W
        rw [← sum_sub_distrib, mul_sum]
        refine sum_le_sum fun x hx => ?_
        linarith only [mul_le_mul_of_nonneg_left (hsize x hx) (hw x hx)]
      _ = ∑ z ∈ S, preimageWeight S w choices repair z :=
        (repair_identity S w choices repair hrepair).symm
      _ ≤ _ := by
        unfold W A
        rw [mul_sum]
        refine sum_le_sum fun z hz => ?_
        linarith only [himage z hz]
  apply le_of_mul_le_mul_left _ he
  linarith only [hb, mul_le_mul_of_nonneg_left hAJ he.le,
    mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hd)) hA]

/-- A tilt depending on a first round of sampling leaves the entire mixed
moment unchanged, including factors from that first round. See `sec:quantitative`. -/
theorem conditionalProduct {Ω B V : Type} [Fintype B]
    (S : Finset Ω) (w g k : Ω → ℝ) (U : B → Finset V) (t : ℝ)
    (h : Ω → B → Finset V → ℝ)
    (hm : ∀ x, 3 ≤ #(U x)) (ht : 0 < t) (ht' : t < 1)
    (hs : ∀ z ∈ S, ∀ x, ∀ F ∈ (U x).powerset, 0 < 1 + shift (U x) t (h z x) F)
    (P Q : B → Finset V) (hP : ∀ x, traversal (U x) (P x))
    (hQ : ∀ x, traversal (U x) (Q x)) :
    let W := fun z x => tilted (U x) t (h z x)
    let Y := fun (R : B → Finset V) z (X : B → Finset V) =>
      ∏ x, localVar (U x) t (h z x) (R x) (X x)
    twoStage S w U W (fun z X => g z * Y P z X) = ∑ z ∈ S, w z * g z ∧
    twoStage S w U W (fun z X => g z * Y P z X * (k z * Y Q z X)) =
      (∑ z ∈ S, w z * (g z * k z)) * (t⁻¹)^(∑ x, #(P x ∩ Q x)) := by
  intro W Y
  have hmul (z : Ω) (f : (B → Finset V) → ℝ) (a : ℝ) :
      expectation U (W z) (fun X => a * f X) = a * expectation U (W z) f := by
    unfold expectation
    rw [mul_sum]
    refine sum_congr rfl fun X _ => ?_
    ring
  constructor
  · refine sum_congr rfl fun z hz => ?_
    have hmean : expectation U (W z) (Y P z) = 1 := by
      refine (independent_sum U (W z) (fun x F =>
        localVar (U x) t (h z x) (P x) F)).trans ?_
      exact prod_eq_one fun x _ => (starGram _ _ (h z x) (hm x) ht ht' (hs z hz x)
        _ _ (hP x) (hQ x)).2.1
    rw [hmul, hmean, mul_one]
  · rw [sum_mul]
    refine sum_congr rfl fun z hz => ?_
    have hprod : (fun X => g z * Y P z X * (k z * Y Q z X)) =
        (fun X => (g z * k z) * (Y P z X * Y Q z X)) := by
      ext X
      ring
    have hjoint : expectation U (W z) (fun X => Y P z X * Y Q z X) =
        (t⁻¹)^(∑ x, #(P x ∩ Q x)) := by
      unfold Y
      simp only [← prod_mul_distrib]
      refine (independent_sum U (W z) (fun x F => localVar (U x) t (h z x) (P x) F *
        localVar (U x) t (h z x) (Q x) F)).trans ?_
      rw [← prod_pow_eq_pow_sum]
      exact prod_congr rfl fun x _ => (starGram _ _ (h z x) (hm x) ht ht' (hs z hz x)
        _ _ (hP x) (hQ x)).2.2
    dsimp only
    rw [hprod, hmul, hjoint]
    ring

/-- A link through neutral neighbors cannot change any term in the event difference. -/
theorem ignoreOutside (U : Finset V) (t : ℝ) (hm : 3 ≤ #U)
    (ht : t < 1) (P : Finset V → Prop) (hp : increasing P) (h0 : ¬ P ∅)
    (h k : Finset V → ℝ) (hh : ∀ F ∈ triples U P, h F = k F) :
    eventMass U.powerset (tilted U t h) P = eventMass U.powerset (tilted U t k) P := by
  suffices hd : eventMass U.powerset (tilted U t h) P - eventMass U.powerset (atom U t) P =
      eventMass U.powerset (tilted U t k) P - eventMass U.powerset (atom U t) P by
    linarith only [hd]
  rw [starDelta _ _ _ hm ht _ hp h0, starDelta _ _ _ hm ht _ hp h0]
  congr 2
  · exact sum_congr rfl fun F hF => by rw [hh F hF]
  · congr 1
    refine sum_congr rfl fun e he => ?_
    congr 1
    exact sum_congr rfl fun F hF =>
      hh _ (mem_filter.mpr ⟨(mem_filter.mp hF).1,
        hp (mem_filter.mp hF).2 (mem_filter.mp he).2⟩)

/-- The link data may include arbitrary nonconnecting triples. -/
theorem connectedLinks (U : Finset V) (t D ξ : ℝ) (hm : 3 ≤ #U)
    (hd : (#U : ℝ) ≤ D) (ht : 0 < t) (ht' : t < 1)
    (P : Finset V → Prop) (hp : colors U P)
    (links : Finset (Finset V)) (hl : links ∩ triples U P ⊆ doubleTriples U P) :
    let L := #(links ∩ triples U P)
    eventMass U.powerset (tilted U t (linkedTilt D ξ links)) P -
      eventMass U.powerset (atom U t) P ≤ t^3 * (1-t)^(#U-3) *
        (-2 * (#(doubleTriples U P) * (ξ / D) + L * ξ) +
          (1 + 2 * (↑(#U-2) : ℝ) * (t / (1-t))) *
          (2*ξ^2 * ((#(goodPairs U P) : ℝ) / D + L))) := by
  intro L
  rw [ignoreOutside _ _ hm ht' _ hp.1 hp.2.1 _ (linkedTilt D ξ (links ∩ triples U P))
    (fun F hF => by simp [linkedTilt, hF])]
  exact linkedDelta _ _ _ _ hm hd ht ht' _ hp _ hl

end StarGap
