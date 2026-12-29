module

public import StarGap.Bounds

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StarGap

variable {V B I C : Type} {D : ℕ} {r t b ε η : ℝ}

theorem Control.product_switch [Fintype B] (p : Control D r t b ε η)
    (U : B → Finset V) (A Z : V → Prop)
    (hU : ∀ x, 3 ≤ #(U x) ∧ #(U x) ≤ D) (hsq : squareCondition U A Z) :
    expectation U (fun x => tilted (U x) t (fun _ => ε)) (fun X => hit (crosses A Z X)) ≤
      connectProb U A Z r := by
  let W : Finset B → B → Finset V → ℝ :=
    fun L x => if x ∈ L then tilted (U x) t (fun _ => ε) else atom (U x) r
  have hn (L) (y) : ∑ S ∈ (U y).powerset, W L y S = 1 := by
    unfold W
    split_ifs
    · exact tilted_normal _ _ _
    · exact atom_normal _ _
  have hw (L y S) (hS : S ∈ (U y).powerset) : b^D/4 ≤ W L y S := by
    unfold W
    split_ifs
    · exact p.tilted_lower (hU y).2 hS
    · exact p.atom_lower (hU y).2 hS
  have bound (L : Finset B) :
      expectation U (W L) (fun X => hit (crosses A Z X)) ≤ connectProb U A Z r := by
    induction L using Finset.induction_on with
    | empty => simp [W, connectProb]
    | @insert x L hx ih =>
      refine le_trans (p.averaged_switch hsq x (hU x) (W L) (W (insert x L))
        (hn L) (hw L) ?_ ?_ ?_) ih
      · exact fun y hy => by simp [W, hy]
      · simp [W, hx]
      · simp [W]
  simpa [W] using bound univ

theorem Control.square_bound (p : Control D r t b ε η) : squareBound D r t := by
  intro V B I C _ _ U A Z hU hsq P extra a hP ha
  have hw (x) (S) (hS : S ∈ (U x).powerset) :
      0 ≤ tilted (U x) t (fun _ => ε) S :=
    p.κpos.le.trans (p.tilted_lower (hU x).2 hS)
  have hlow := product_energy U A Z (fun _ _ => ε) t p.rt.2.1 p.rt.2.2.2 hw
    (fun x _ hS => p.shift_positive (hU x).2 hS) (fun x => (hU x).1) P extra a hP ha
  have hnonneg : 0 ≤ energy a t (contacts P extra) := by
    by_contra! h
    have hh := eventMass_nonneg (states U) _ (crosses A Z) (likelihood_nonneg hw)
    exact (not_lt_of_ge hlow) ((mul_nonpos_of_nonneg_of_nonpos hh h.le).trans_lt zero_lt_one)
  exact hlow.trans (mul_le_mul_of_nonneg_right (p.product_switch U A Z hU hsq) hnonneg)

/-- A uniform strict comparison for the finite square condition. See `prop:square`. -/
theorem squareGap (D : ℕ) (p : ℝ) (hD : 3 ≤ D) (hp : 0 < p) (hp' : p < 1) :
    ∃ r t : ℝ, 0 < r ∧ r < p ∧ p < t ∧ t < 1 ∧ squareBound D r t := by
  let b := min p (1-p) / 2
  have hb : 0 < b := div_pos (lt_min hp (sub_pos.mpr hp')) (by norm_num)
  have hb₁ : 2*b ≤ p := by
    unfold b
    linarith only [min_le_left p (1-p)]
  have hb₂ : 2*b ≤ 1-p := by
    unfold b
    linarith only [min_le_right p (1-p)]
  have hD' : 0 < (D:ℝ) := Nat.cast_pos.mpr (by omega)
  let M := 1 + (D:ℝ)/b
  have hM : 0 < M := by unfold M; positivity
  let ε := min (b^D/(4*M)) ((b^D)^2 / (4 * (D:ℝ)^2 * M^2))
  have he : 0 < ε := lt_min (by positivity) (by positivity)
  have he₁ : ε * (4*M) ≤ b^D :=
    (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have he₂ : ε * (4 * (D:ℝ)^2 * M^2) ≤ (b^D)^2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let δ := min b ((b^D)^2 * ε / (8 * (D:ℝ)^3 * 2^D))
  have hd : 0 < δ := lt_min hb (by positivity)
  have hd₁ : δ ≤ b := min_le_left _ _
  have hd₂ : δ * (8 * (D:ℝ)^3 * 2^D) ≤ (b^D)^2 * ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hc : Control D (p-δ) (p+δ) b ε (M*ε) := by
    refine ⟨hD, hb, by linarith, by linarith, by linarith, he, ?_, ?_, ?_, ?_⟩
    · apply le_mul_of_one_le_left he.le
      exact le_add_of_nonneg_right (by positivity)
    · have h : (D:ℝ) ≤ b*M := by
        unfold M
        rw [mul_add, mul_one, mul_div_cancel₀ _ hb.ne']
        linarith
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h he.le
    · linarith only [he₁]
    · linarith only [mul_le_mul_of_nonneg_right he₂ he.le, hd₂]
  exact ⟨p-δ, p+δ, hc.rt.1, sub_lt_self _ hd, lt_add_of_pos_right _ hd,
    hc.rt.2.2.2, hc.square_bound⟩

end StarGap
