module

public import StarGap.Reach
public import StarGap.Signed

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StarGap

open Function

variable {B V I C : Type} [Fintype B] {U : B → Finset V}
    {w w' : B → Finset V → ℝ}

theorem mem_states {X : B → Finset V} :
    X ∈ states U ↔ ∀ x, X x ⊆ U x := by
  simp only [states, Fintype.mem_piFinset, mem_powerset]

theorem likelihood_nonneg (hw : ∀ x, ∀ S ∈ (U x).powerset, 0 ≤ w x S)
    (X : B → Finset V) (hX : X ∈ states U) : 0 ≤ likelihood w X :=
  prod_nonneg fun x _ => hw x _ (mem_powerset.mpr (mem_states.mp hX x))

theorem independent_sum (U : B → Finset V) (w : B → Finset V → ℝ)
    (f : B → Finset V → ℝ) :
    expectation U w (fun X => ∏ x, f x (X x)) =
      ∏ x, ∑ S ∈ (U x).powerset, w x S * f x S := by
  rw [prod_univ_sum]
  simp only [expectation, states, likelihood, prod_mul_distrib]

/-- Replace one coordinate, sampling the rest from the reference product. -/
theorem resample (x : B) (hn : ∑ S ∈ (U x).powerset, w x S = 1)
    (hw : ∀ y, y ≠ x → w' y = w y) (f : (B → Finset V) → ℝ) :
    expectation U w' f =
      expectation U w (fun X => ∑ S ∈ (U x).powerset, w' x S * f (update X x S)) := by
  let F := states U ×ˢ (U x).powerset
  let τ : (B → Finset V) × Finset V → (B → Finset V) × Finset V :=
    fun z => (update z.1 x z.2, z.1 x)
  have hτ (z) (hz : z ∈ F) : τ z ∈ F := by
    obtain ⟨hX, hS⟩ := mem_product.mp hz
    refine mem_product.mpr ⟨mem_states.mpr ?_,
      mem_powerset.mpr (mem_states.mp hX x)⟩
    intro y
    by_cases hy : y = x
    · subst y
      simpa [τ] using (mem_powerset.mp hS)
    · simpa [τ, update_of_ne hy] using mem_states.mp hX y
  have hi (z) : τ (τ z) = z := by simp [τ]
  calc
    _ = ∑ z ∈ F, likelihood w' z.1 * f z.1 * w x z.2 := by
      unfold F
      rw [sum_product]
      simp only [expectation, ← mul_sum, hn, mul_one]
    _ = ∑ z ∈ F, likelihood w z.1 * (w' x z.2 * f (update z.1 x z.2)) := by
      refine sum_bij' (fun z _ => τ z) (fun z _ => τ z) hτ hτ (fun z _ => hi z)
        (fun z _ => hi z) ?_
      rintro ⟨X,S⟩ _
      simp only [τ, update_idem, update_eq_self, likelihood]
      have hp :
          (∏ y ∈ univ.erase x, w' y (X y)) =
            ∏ y ∈ univ.erase x, w y (update X x S y) := by
        refine prod_congr rfl fun y hy => ?_
        rw [hw y (mem_erase.mp hy).1, update_of_ne (mem_erase.mp hy).1]
      rw [← mul_prod_erase _ (fun y => w' y (X y)) (mem_univ x),
        ← mul_prod_erase _ (fun y => w y (update X x S y)) (mem_univ x), hp, update_self]
      ring
    _ = _ := by
      unfold F
      rw [sum_product]
      simp only [expectation, mul_sum]

theorem coordinate_repair (x : B) (E H : (B → Finset V) → Prop) (κ : ℝ)
    (hn : ∑ S ∈ (U x).powerset, w x S = 1)
    (hw : ∀ y, ∀ S ∈ (U y).powerset, 0 ≤ w y S)
    (hk : ∀ S ∈ (U x).powerset, κ ≤ w x S)
    (h : ∀ X ∈ states U, E X → ∃ S ∈ (U x).powerset, H (update X x S)) :
    κ * expectation U w (fun X => hit (E X)) ≤ expectation U w (fun X => hit (H X)) := by
  rw [resample (w := w) x hn (fun _ _ => rfl) (fun X => hit (H X))]
  unfold expectation
  rw [mul_sum]
  refine sum_le_sum fun X hX => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (likelihood_nonneg hw X hX)
  dsimp only
  have hnn (S) (hS : S ∈ (U x).powerset) :
      0 ≤ w x S * hit (H (update X x S)) := mul_nonneg (hw x S hS) (hit_nonneg _)
  by_cases he : E X
  · obtain ⟨S,hS,hf⟩ := h X hX he
    rw [hit_true he, mul_one]
    refine le_trans ?_ (single_le_sum hnn hS)
    rw [hit_true hf, mul_one]
    exact hk S hS
  · rw [hit_false he, mul_zero]
    exact sum_nonneg hnn

theorem anchored_mass {κ : ℝ} (hk : 0 < κ)
    (hn : ∀ x, ∑ S ∈ (U x).powerset, w x S = 1)
    (hw : ∀ x, ∀ S ∈ (U x).powerset, κ ≤ w x S)
    {A Z : V → Prop} (hsq : squareCondition U A Z)
    (x : B) (r b : V) (hr : r ∈ U x) (hb : b ∈ U x) :
    κ * expectation U w (fun X => hit (anchored A Z X x r b)) ≤
      expectation U w (fun X => hit (rich U A Z x X)) := by
  have hnn : ∀ y, ∀ S ∈ (U y).powerset, 0 ≤ w y S :=
    fun y S hS => hk.le.trans (hw y S hS)
  let E := fun X => anchored A Z X x r b
  let H := rich U A Z x
  have always (h : ∀ X, E X → H X) :
      κ * expectation U w (fun X => hit (E X)) ≤ expectation U w (fun X => hit (H X)) :=
    coordinate_repair x E H κ (hn x) hnn (hw x) fun X hX he =>
      ⟨X x, mem_powerset.mpr (mem_states.mp hX x), by rw [update_eq_self]; exact h X he⟩
  by_cases hrb : r = b
  · exact always fun _ h => (anchored_ne h hrb).elim
  obtain ⟨y, hy, hyr, hyb, hcol|hcol|⟨u, hu, hur, huy⟩⟩ := hsq x r hr b hb hrb
  · exact always fun _ h => color_rich hr hb hy hyr hyb h (Or.inl (reach_base hcol))
  · exact always fun _ h => color_rich hr hb hy hyr hyb h (Or.inr (reach_base hcol))
  · exact coordinate_repair u E H κ (hn u) hnn (hw u)
      fun X hX h => paint_square hr hb hy hyr hyb hu hur huy (mem_states.mp hX u) h

theorem active_mass {κ : ℝ} (hk : 0 < κ)
    (hn : ∀ x, ∑ S ∈ (U x).powerset, w x S = 1)
    (hw : ∀ x, ∀ S ∈ (U x).powerset, κ ≤ w x S)
    {A Z : V → Prop} (hsq : squareCondition U A Z)
    (x : B) {D : ℕ} (hD : #(U x) ≤ D) :
    κ * expectation U w (fun X => hit (active U A Z x X)) ≤
      (D : ℝ)^2 * expectation U w (fun X => hit (rich U A Z x X)) := by
  have hnn : ∀ y, ∀ S ∈ (U y).powerset, 0 ≤ w y S :=
    fun y S hS => hk.le.trans (hw y S hS)
  have hu (X) : hit (active U A Z x X) ≤
      ∑ r ∈ U x, ∑ b ∈ U x, hit (anchored A Z X x r b) := by
    by_cases h : active U A Z x X
    · obtain ⟨r, hr, b, hb, he⟩ := anchors h.1 h.2
      refine le_trans ?_ (single_le_sum (f := fun v => ∑ z ∈ U x, hit (anchored A Z X x v z))
        (fun _ _ => sum_nonneg fun _ _ => hit_nonneg _) hr)
      refine le_trans ?_ (single_le_sum (f := fun z => hit (anchored A Z X x r z))
        (fun _ _ => hit_nonneg _) hb)
      rw [hit_true h, hit_true he]
    · rw [hit_false h]
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => hit_nonneg _
  let c := expectation U w (fun X => hit (rich U A Z x X))
  have hc : 0 ≤ c := sum_nonneg fun X hX =>
    mul_nonneg (likelihood_nonneg hnn X hX) (hit_nonneg _)
  calc
    _ ≤ κ * expectation U w (fun X => ∑ r ∈ U x, ∑ b ∈ U x,
          hit (anchored A Z X x r b)) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) hk.le
      exact fun X hX => mul_le_mul_of_nonneg_left (hu X) (likelihood_nonneg hnn X hX)
    _ = ∑ r ∈ U x, ∑ b ∈ U x, κ *
        expectation U w (fun X => hit (anchored A Z X x r b)) := by
      simp only [expectation, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ _ ∈ U x, ∑ _ ∈ U x, c :=
      sum_le_sum fun r hr => sum_le_sum fun b hb => anchored_mass hk hn hw hsq x r b hr hb
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul, ← mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hD) _) hc

theorem product_energy [Fintype I] (U : B → Finset V) (A Z : V → Prop)
    (h : B → Finset V → ℝ) (t : ℝ) (ht : 0 < t) (ht' : t < 1)
    (hw : ∀ x, ∀ S ∈ (U x).powerset, 0 ≤ tilted (U x) t (h x) S)
    (hs : ∀ x, ∀ S ∈ (U x).powerset, 0 < 1 + shift (U x) t (h x) S)
    (hm : ∀ x, 3 ≤ #(U x))
    (P : I → B → Finset V) (extra : I → Finset C) (a : I → ℝ)
    (hP : ∀ i, trace U A Z (P i)) (ha : ∑ i, a i = 1) :
    1 ≤ expectation U (fun x => tilted (U x) t (h x)) (fun X => hit (crosses A Z X)) *
      energy a t (contacts P extra) := by
  let W : B → Finset V → ℝ := fun x => tilted (U x) t (h x)
  let Y : I → (B → Finset V) → ℝ :=
    fun i X => ∏ x, localVar (U x) t (h x) (P i x) (X x)
  have hh : ∀ X ∈ states U, 0 ≤ likelihood W X := likelihood_nonneg hw
  have hmean (i) : ∑ X ∈ states U, likelihood W X * Y i X = 1 := by
    refine (independent_sum U W (fun x S => localVar (U x) t (h x) (P i x) S)).trans ?_
    exact prod_eq_one fun x _ => (starGram _ t (h x) (hm x) ht ht' (hs x) _ _
      ((hP i).2 x) ((hP i).2 x)).2.1
  have hjoint (i j) :
      (∑ X ∈ states U, likelihood W X * (Y i X * Y j X)) =
      (t⁻¹)^(∑ x, #(P i x ∩ P j x)) := by
    unfold Y
    simp only [← prod_mul_distrib]
    refine (independent_sum U W (fun x S =>
      localVar (U x) t (h x) (P i x) S * localVar (U x) t (h x) (P j x) S)).trans ?_
    rw [← prod_pow_eq_pow_sum]
    refine prod_congr rfl fun x _ => ?_
    exact (starGram _ t (h x) (hm x) ht ht' (hs x) _ _
      ((hP i).2 x) ((hP j).2 x)).2.2
  have hsupp : ∀ X ∈ states U, ¬ crosses A Z X → ∀ i, Y i X = 0 := by
    intro X _ hX i
    have hn : ¬ ∀ x, P i x ⊆ X x := fun he => hX (crosses_mono he (hP i).1)
    obtain ⟨x,hx⟩ := not_forall.mp hn
    have he : P i x ≠ ∅ := fun h0 => hx (by rw [h0]; exact empty_subset _)
    exact prod_eq_zero (mem_univ x) (by simp [localVar, he, hx])
  refine (moments_cs (states U) (likelihood W) (crosses A Z) a Y hh ha hmean hsupp).trans ?_
  have hi : ∀ _ : C, 1 ≤ t⁻¹ := fun _ => (one_le_inv₀ ht).mpr ht'.le
  refine mul_le_mul_of_nonneg_left ((gram_lift _ _ a Y extra (fun _ => t⁻¹) hh hi).trans ?_)
    (eventMass_nonneg _ _ _ hh)
  refine le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  rw [hjoint, overlapCost, prod_const, contacts, pow_add]

end StarGap
