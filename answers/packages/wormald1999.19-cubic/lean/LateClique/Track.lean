module

public import LateClique.Exposure

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {V : Type} [Fintype V] {d b i M t : ℕ} {G : Graph V} {x y : ℝ}

variable {f g : Graph V → ℝ → ℝ}


lemma track_mono (d t : ℕ) (G : Graph V) (x : ℝ)
    (h : ∀ G x, f G x ≤ g G x) : track d f t G x ≤ track d g t G x := by
  induction t generalizing G x with
  | zero => exact h _ _
  | succ t ih =>
    rw [track,track]
    split
    · exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ => ih _ _) (by positivity)
    exact ih G x

lemma track_run (d t : ℕ) (f : Graph V → ℝ) (G : Graph V) (x : ℝ) :
    track d (fun J _ => f J) t G x = run d f t G := by
  induction t generalizing G x with
  | zero => rfl
  | succ t ih =>
    rw [track,run]
    simp only [ih]

lemma track_const (d t : ℕ) (c : ℝ) (G : Graph V) (x : ℝ) :
    track d (fun _ _ => c) t G x = c := by rw [track_run d t (fun _ => c),run_const]

lemma track_plus (d t : ℕ) (f g : Graph V → ℝ → ℝ) (G : Graph V) (x : ℝ) :
    track d (fun J y => f J y + g J y) t G x = track d f t G x + track d g t G x := by
  induction t generalizing G x with
  | zero => rfl
  | succ t ih =>
    rw [track,track,track]
    split <;> simp only [ih,sum_add_distrib,add_div]

lemma track_scale (d t : ℕ) (f : Graph V → ℝ → ℝ) (G : Graph V) (x c : ℝ) :
    track d (fun J y => c * f J y) t G x = c * track d f t G x := by
  induction t generalizing G x with
  | zero => rfl
  | succ t ih =>
    rw [track,track]
    split <;> simp only [ih,← mul_sum,mul_div_assoc]

lemma track_shift (d t : ℕ) (f : Graph V → ℝ → ℝ) (G : Graph V) (x y : ℝ) :
    track d (fun J z => f J (z+y)) t G x = track d f t G (x+y) := by
  induction t generalizing G x with
  | zero => rfl
  | succ t ih =>
    rw [track,track]
    split <;> simp only [ih,sub_add_eq_add_sub]

lemma observe_plus (d t : ℕ) (f g : Graph V → ℝ → ℝ) (G : Graph V) (x : ℝ) :
    observe d (fun J y => f J y + g J y) t G x =
      observe d f t G x + observe d g t G x := by
  induction t generalizing G x with
  | zero => rfl
  | succ t ih =>
    rw [observe,observe,observe]
    split <;> simp only [ih,sum_add_distrib,add_div]

lemma track_observe (s : Stage d (M+t) G) (hm : 100*d^2 ≤ M) (hx : 0 ≤ x)
    (last : ∀ G, Stage d M G → ∀ y, 0 ≤ y → f G y ≤ g G y)
    (early : ∀ i G, Stage d (M+(i+1)) G → ∀ y, 0 ≤ y → y < stepSize d G →
      track d f (i+1) G y ≤ g G y) : track d f t G x ≤ observe d g t G x := by
  induction t generalizing G x with
  | zero => exact last _ s _ hx
  | succ t ih =>
    rw [observe]
    split
    · rename_i h
      rw [track,ite_eq_left s.live]
      apply div_le_div_of_nonneg_right _ s.card_pos.le
      apply sum_le_sum
      rintro ⟨v,w⟩ hp
      exact ih (s.next (hm.trans (Nat.le_add_right M t)) hp) (sub_nonneg.mpr h.2)
    rename_i h
    exact early t G s x hx (lt_of_not_ge fun he => h ⟨s.live,he⟩)

lemma track_left_zero (d t : ℕ) (G : Graph V) (hx : x < 0) :
    track d (fun _ z => if 0 ≤ z then 1 else 0) t G x = 0 := by
  induction t generalizing G x with
  | zero => simp [track,not_le.mpr hx]
  | succ t ih =>
    rw [track]
    split
    · have h := sub_neg.mpr (hx.trans_le (step_nonneg d G))
      simp only [ih _ h,sum_const_zero,zero_div]
    exact ih G hx

lemma last_mass (s : Stage d M G) (hx : 0 ≤ x) :
    mass d 0 G x ≤ 2*M+1 := by
  rw [mass_active]
  apply le_trans (sum_le_sum (fun _ _ => poisson_le _ hx))
  simp
  have h := s.index
  have h' := (active_bounds d univ G).1
  exact_mod_cast (by omega : #(active d univ G) ≤ 2*M+1)

/-- Lower tail of the exposure at a fixed index. See `cor:fast`. -/
theorem rapidExposure {V : Type} [Fintype V] (d M t : ℕ) (hd : 1 ≤ d)
    (hm : 100*d^2 ≤ M) (ht : t+M = d * Fintype.card V / 2)
    (T c : ℝ) (hT : 0 ≤ T) (hc : 0 < c) (hc' : c ≤ 1/2) :
    track d (fun _ x => if 0 ≤ x then 1 else 0) t (emptyGraph : Graph V) T ≤
      Real.exp (c*(2*M+1)/(2*(1-c)) - c*(Fintype.card V * poisson d T)/2) := by
  refine le_trans ?_ (exposureTail (V := V) d M t hd hm ht T _ c hT hc hc')
  apply track_observe (starting_stage V hd hm ht) hm hT
  · intro G s x hx
    simp [hx,last_mass s hx]
  intro i G s x hx h
  rw [track,ite_eq_left s.live]
  simp only [track_left_zero d i _ (sub_neg.mpr h),sum_const_zero,zero_div]
  split <;> simp

end LateClique
