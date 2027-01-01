module

public import Triples.Direct
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log

@[expose] public section
open Finset
open scoped Classical

namespace Triples

variable {r t m : ℕ} {a b c : Fin r → ℤ} {T : ℤ}

private lemma sharp_of_slack (hs : Source a b c t) (hm : r < m)
    (hT : 12*(8*(t:ℤ)) ≤ T - 18*m) : Sharp a b c t m T := by
  apply sharp r t m T a b c hs hm
  have hr := hs.1
  omega

private lemma direct_of_slack (hs : Source a b c t) (hm : r < m)
    (hT : 12*(8*(t:ℤ)) ≤ T - 24*m) : Direct a b c t m T := by
  apply direct r t m T a b c hs hm
  omega

private lemma rational_slack (u v B t : ℕ) (hu : B*v < u) :
    12*(8*(t:ℤ)) ≤ 12*(u:ℤ)*(8*t) - (B:ℤ)*((12*v*(8*t) : ℕ):ℤ) := by
  have h : (B:ℤ)*v + 1 ≤ u := by exact_mod_cast hu
  push_cast
  linarith only [mul_le_mul_of_nonneg_right h (Int.natCast_nonneg t)]

private lemma power_cutoff (δ : ℝ) (hδ : 0 < δ) (h t m : ℕ) (hh : 1 ≤ (h:ℝ)*δ)
    (hm : (96*(1+t))^h ≤ m) :
    12*(8*(t:ℝ)) ≤ (m:ℝ)^δ := by
  let x := 96*(1+(t:ℝ))
  have hx : 1 ≤ x := by unfold x; linarith [Nat.cast_nonneg (α := ℝ) t]
  have hx' : 0 ≤ x := zero_le_one.trans hx
  have hm' : x^h ≤ (m:ℝ) := by unfold x; exact_mod_cast hm
  calc
    _ ≤ x := by unfold x; linarith
    _ = x^(1:ℝ) := (Real.rpow_one _).symm
    _ ≤ x^((h:ℝ)*δ) := Real.rpow_le_rpow_of_exponent_le hx hh
    _ = (x^h)^δ := Real.rpow_natCast_mul hx' _ _
    _ ≤ _ := Real.rpow_le_rpow (pow_nonneg hx' _) hm' hδ.le

private lemma trial_lower (r j : ℕ) : r < trial r j ∧ j ≤ Nat.log 2 (trial r j) :=
  ⟨Nat.le_mul_of_pos_right _ (by positivity),
    Nat.le_log_of_pow_le (by decide) (Nat.le_mul_of_pos_left _ (by omega))⟩

private lemma first_bound (T : ℕ → ℤ) (B : ℤ) (r t h M j : ℕ) (hr : r ≤ t) (hh : 0 < h)
    (ok : ∀ m, M+(96*(1+t))^h ≤ m → 12*(8*(t:ℤ)) ≤ T m - B*m)
    (fail : ∀ i : ℕ, i < j → T (trial r i) - B*trial r i < 12*(8*(t:ℤ))) :
    trial r j ≤ 2*(M+96^h)*(1+t)^h := by
  let L := M+(96*(1+t))^h
  have hL : L ≤ (M+96^h)*(1+t)^h := by
    unfold L
    rw [mul_pow,add_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by positivity)) _
  rw [mul_assoc 2]
  refine le_trans ?_ (Nat.mul_le_mul_left 2 hL)
  cases j with
  | zero =>
    have hp : 96*(1+t) ≤ (96*(1+t))^h := by
      simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ 96*(1+t) by omega) hh
    simp only [trial,pow_zero,mul_one,L]
    omega
  | succ i =>
    have hi : trial r i < L := by
      exact lt_of_not_ge fun him => (not_le.mpr (fail i (Nat.lt_succ_self _))) (ok _ him)
    rw [show trial r (i+1) = 2*trial r i by unfold trial; rw [pow_succ]; ring]
    omega

/-- An infeasible source and a source with one solution. See `lem:sourceFallback`. -/
theorem sourceFallback :
    let a := fun i : Fin 2 => if i = 0 then (1:ℤ) else 2
    let b := fun i : Fin 2 => if i = 0 then (3:ℤ) else 4
    let c := fun i : Fin 2 => if i = 0 then (5:ℤ) else 9
    let p := fun _ : Fin 1 => (1:ℤ)
    let q := fun _ : Fin 1 => (2:ℤ)
    let s := fun _ : Fin 1 => (3:ℤ)
    Source a b c 12 ∧ IsEmpty (Pairings a b (fun i => 12-c i)) ∧
      Source p q s 6 ∧ Nonempty (Unique (Pairings p q (fun i => 6-s i))) := by
  dsimp only
  refine ⟨⟨by decide,?_,by decide,?_⟩,⟨?_⟩,⟨by decide,?_,by decide,?_⟩,?_⟩
  · unfold Function.Injective
    decide
  · norm_num [Fin.sum_univ_two]
  · rintro ⟨⟨π,σ⟩,h⟩
    have he := h 1
    norm_num at he
    split_ifs at he <;> omega
  · unfold Function.Injective
    decide
  · norm_num [Fin.sum_univ_one]
  exact ⟨uniqueOfSubsingleton ⟨(Equiv.refl _,Equiv.refl _),fun _ => by norm_num⟩⟩

/-- Exact rational targets for both matching constructions. See `thm:rational`. -/
theorem rationalOrder (r t u v : ℕ) (a b c : Fin r → ℤ) (hs : Source a b c t)
    (hv : 0 < v) (hu : 18*v < u) :
    let m := 12*v*(8*t)
    let T : ℤ := 12*(u:ℤ)*(8*t)
    r < m ∧ (v:ℤ)*T = (u:ℤ)*m ∧ Sharp a b c t m T ∧
      (24*v < u → Direct a b c t m T) := by
  have hm : r < 12*v*(8*t) := by
    have h := sourceBound hs
    exact lt_of_lt_of_le (show r < 8*t by omega) (Nat.le_mul_of_pos_left _ (by positivity))
  refine ⟨hm,?_,sharp_of_slack hs hm ?_,fun h => direct_of_slack hs hm ?_⟩
  · push_cast
    ring
  · simpa only [Nat.cast_ofNat] using rational_slack u v 18 t hu
  · simpa only [Nat.cast_ofNat] using rational_slack u v 24 t h

/-- A polynomial bound on the first successful doubling trial. See `thm:prescribed`. -/
theorem prescribedOrder (T : ℕ → ℤ) (B : ℤ) (δ : ℝ) (hδ : 0 < δ)
    (hT : ∃ M : ℕ, ∀ m : ℕ, M ≤ m → (B:ℝ)*m + (m:ℝ)^δ ≤ (T m:ℝ)) :
    (∀ r t : ℕ, ∃ j : ℕ, 12*(8*(t:ℤ)) ≤ T (trial r j) - B*trial r j) ∧
    ∃ K h : ℕ, 0 < K ∧ 0 < h ∧ ∀ (r t : ℕ) (a b c : Fin r → ℤ), Source a b c t →
      ∀ hit : ∃ j : ℕ, 12*(8*(t:ℤ)) ≤ T (trial r j) - B*trial r j,
      let j := firstTrial T B r t hit
      let m := trial r j
      r < m ∧ m ≤ K*(1+t)^h ∧ j ≤ Nat.log 2 m ∧
        12*(8*(t:ℤ)) ≤ T m - B*m ∧
        (∀ i : ℕ, i < j → T (trial r i) - B*trial r i < 12*(8*(t:ℤ))) ∧
        (B = 18 → Sharp a b c t m (T m)) ∧
        (B = 24 → Direct a b c t m (T m)) := by
  obtain ⟨M,hM⟩ := hT
  obtain ⟨h,hh⟩ := exists_nat_gt (1/δ)
  have hh' : 1 ≤ (h:ℝ)*δ := ((div_lt_iff₀ hδ).mp hh).le
  have hp : 0 < h := by
    have : 0 < (h:ℝ) := lt_trans (by positivity) hh
    exact_mod_cast this
  have ok (t m : ℕ) (hm : M+(96*(1+t))^h ≤ m) :
      12*(8*(t:ℤ)) ≤ T m - B*m := by
    have h₁ := power_cutoff δ hδ h t m hh' (by omega)
    have h₂ := hM m (by omega)
    have h₃ : 12*(8*(t:ℝ)) ≤ (T m:ℝ) - (B:ℝ)*m := by linarith
    exact_mod_cast h₃
  constructor
  · intro r t
    let j := M+(96*(1+t))^h
    have hj : j ≤ trial r j :=
      Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ (by omega))
    exact ⟨j,ok t _ hj⟩
  refine ⟨2*(M+96^h),h,by positivity,hp,?_⟩
  intro r t a b c hs hit
  let j := firstTrial T B r t hit
  have hsl : 12*(8*(t:ℤ)) ≤ T (trial r j) - B*trial r j := Nat.find_spec hit
  have fail (i : ℕ) (hi : i < j) : T (trial r i) - B*trial r i < 12*(8*(t:ℤ)) :=
    lt_of_not_ge (Nat.find_min hit hi)
  obtain ⟨hm,hj⟩ := trial_lower r j
  have hrt : r ≤ t := by have := sourceBound hs; omega
  refine ⟨hm,first_bound T B r t h M j hrt hp (ok t) fail,hj,hsl,fail,?_,?_⟩
  · intro hB
    exact sharp_of_slack hs hm (by rw [← hB]; exact hsl)
  intro hB
  exact direct_of_slack hs hm (by rw [← hB]; exact hsl)

end Triples
