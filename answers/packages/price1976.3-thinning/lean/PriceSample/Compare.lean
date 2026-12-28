module

public import PriceSample.Endpoint

@[expose] public section
open Set Function Topology Filter
open scoped Classical
noncomputable section

namespace PriceSample


private lemma same_root {F Q u v : ℝ}
    (hu : Q*u < F) (hv : Q*v < F)
    (h : F*u - Q*u^2/2 = F*v - Q*v^2/2) : u = v := by
  have ht : 0 < F - Q*(u+v)/2 := by linarith
  apply mul_left_cancel₀ ht.ne'
  linear_combination h

/-- The terminal ratios determine the sampling rate and the beta parameter. See `thm:identify`. -/
theorem identify (d : ℕ) {p c p' c' : ℝ} {x x' : ℕ → ℝ} (hp : 0 < p) (hu : p ≤ 1)
    (hc : 0 < c) (hx : Profile c x) (hp' : 0 < p') (hu' : p' ≤ 1)
    (hc' : 0 < c') (hx' : Profile c' x') (j : ℕ)
    (h : ∀ k ∈ ({j, j+1} : Set ℕ),
      fit (sample d p (cut (j+3) x)) k = fit (sample d p' (cut (j+3) x')) k) :
    p = p' ∧ c = c' := by
  have h0 := h j (by simp)
  have h1 := h (j+1) (by simp)
  let y := sample d p (cut (j+3) x)
  let y' := sample d p' (cut (j+3) x')
  have hs : y (j+1)/y (j+2) = y' (j+1)/y' (j+2) := by
    have hj : 0 < ((j+1:ℕ):ℝ) + 1 := by positivity
    exact sub_left_inj.mp (mul_left_cancel₀ hj.ne' h1)
  obtain ⟨_,e,f,g⟩ := terminal d hp hu hc hx j
  obtain ⟨_,e',f',g'⟩ := terminal d hp' hu' hc' hx' j
  unfold y y' at hs
  rw [hs, h1, h0] at f
  rw [hs] at g
  have hh := same_root g g' (f.symm.trans f')
  have he : p = p' := by
    field_simp at hh
    linarith
  have ht : 0 < 1+(1-p)/p :=
    add_pos_of_pos_of_nonneg one_pos (div_nonneg (sub_nonneg.mpr hu) hp.le)
  refine ⟨he, mul_right_cancel₀ ht.ne' ?_⟩
  rw [h1] at e
  rw [← he] at e e'
  linear_combination e' - e

/-- A nontrivial thinning strictly raises the final fitted value above its predecessor. See `cor:finite`. -/
theorem finiteGap (d : ℕ) {p c : ℝ} {x : ℕ → ℝ} (hp : 0 < p) (hu : p < 1)
    (hc : 0 < c) (hx : Profile c x) (j : ℕ) :
    fit (sample d p (cut (j+3) x)) j < fit (sample d p (cut (j+3) x)) (j+1) := by
  obtain ⟨hs,_,eq,lt⟩ := terminal d hp hu.le hc hx j
  have t := div_pos (sub_pos.mpr hu) hp
  have v := mul_pos (sub_pos.mpr lt) t
  have w := mul_pos (show 0 < ((j:ℝ)+2+d)*((j:ℝ)+2+1)*((j:ℝ)+2+d+1) by positivity)
    (pow_pos t 2)
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ hs.le
  rw [eq]
  linarith only [v,w]

/-- No single fitted beta argument works in the infinite law or at any cutoff of at least three. See `cor:noShift`. -/
theorem noShift {d : ℕ} {p c : ℝ} {x : ℕ → ℝ} (hp : 0 < p) (hu : p < 1)
    (hd : (d : ℝ) < c) (hx : Profile c x) :
    (¬ ∃ b, ∀ i, fit (sample d p x) i = b) ∧
    ∀ M : ℕ, 3 ≤ M → ¬ ∃ b, ∀ i, i+1 < M → fit (sample d p (cut M x)) i = b := by
  constructor
  · rintro ⟨b,h⟩
    have t := (whole hp hu hd hx 0).2.1
    rw [h, h] at t
    exact lt_irrefl _ t
  intro M hM
  obtain ⟨j,rfl⟩ : ∃ j : ℕ, M = j+3 := ⟨M-3, by omega⟩
  rintro ⟨b,h⟩
  have t := finiteGap d hp hu (lt_of_le_of_lt (Nat.cast_nonneg _) hd) hx j
  rw [h _ (by omega), h _ (by omega)] at t
  exact lt_irrefl _ t

end PriceSample
