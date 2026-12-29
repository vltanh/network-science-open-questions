module

public import Critical.Peeling

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Critical

variable {V : Type} [Fintype V]

private lemma supportSize {I E : Type} (P : Finset E) (a b : E → I → ℝ)
    (i : I) (hp : projects P a b i 1 0 ∧ projects P a b i 0 1) :
    2 ≤ #(P.filter (fun e => a e i ≠ 0 ∨ b e i ≠ 0)) := by
  obtain ⟨⟨w,h₁,h₂⟩,⟨v,h₃,h₄⟩⟩ := hp
  by_contra! hn
  have single := card_le_one.mp (Nat.le_of_lt_succ hn)
  obtain ⟨e,he,hne⟩ := exists_ne_zero_of_sum_ne_zero (h₁.trans_ne one_ne_zero)
  have ha := right_ne_zero_of_mul hne
  have h (d : E) (hd : d ∈ P) (hne : d ≠ e) : a d i = 0 ∧ b d i = 0 := by
    by_contra! hh
    have h' : a d i ≠ 0 ∨ b d i ≠ 0 := by
      by_cases hz : a d i = 0
      · exact .inr (hh hz)
      · exact .inl hz
    exact hne (single d (mem_filter.mpr ⟨hd,h'⟩) e (mem_filter.mpr ⟨he,.inl ha⟩))
  rw [sum_eq_single_of_mem e he (fun d hd hn => by rw [(h d hd hn).1,mul_zero])] at h₃
  rw [sum_eq_single_of_mem e he (fun d hd hn => by rw [(h d hd hn).2,mul_zero])] at h₄
  have hv := (mul_eq_zero.mp h₃).resolve_right ha
  simp [hv] at h₄

/-- Local spanning forces two touches per row. See `lem:touches`. -/
theorem touches (I E : Type) (R : Finset I) (P : Finset E) (a b : E → I → ℝ)
    (he : ∀ e ∈ P, #(rows R a b e) ≤ 3)
    (hp : ∀ i ∈ R, projects P a b i 1 0 ∧ projects P a b i 0 1) :
    2 * #R ≤ 3 * #P := by
  calc
    _ = ∑ _i ∈ R, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ R, #(P.filter (fun e => a e i ≠ 0 ∨ b e i ≠ 0)) :=
      sum_le_sum fun i hi => supportSize P a b i (hp i hi)
    _ = ∑ e ∈ P, #(rows R a b e) := by
      unfold rows
      simpa only [sum_boole,Nat.cast_id] using (sum_comm (s := R) (t := P)
        (f := fun i e => if a e i ≠ 0 ∨ b e i ≠ 0 then (1 : ℕ) else 0))
    _ ≤ ∑ _e ∈ P, 3 := sum_le_sum he
    _ = _ := by simp [Nat.mul_comm]

/-- Projection to the free variables bounds the number of integral assignments. See `lem:pivot`. -/
theorem pivotBound (Y : Type) (B k d t : ℕ) (hd : d+t = 2*k)
    (A : (Fin t → ℝ) → Y) (ha : Function.Injective A)
    (v : (Fin d → Fin (B+1)) → Y)
    (S : Finset ((Fin d → Fin (B+1)) × (Fin t → Fin (B+1))))
    (h : ∀ x ∈ S, A (fun i => ((x.2 i).val : ℝ)) = v x.1) :
    #S * (B+1)^t ≤ (B+1)^(2*k) := by
  have le : #S ≤ (B+1)^d := by
    have card : #(univ : Finset (Fin d → Fin (B+1))) = (B+1)^d := by
      simp
    rw [← card]
    refine card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _) ?_
    intro x hx y hy e
    apply Prod.ext e
    have hxy := ha ((h x hx).trans ((congrArg v e).trans (h y hy).symm))
    funext i
    apply Fin.ext
    have ex := congrFun hxy i
    exact_mod_cast ex
  rw [← hd,pow_add]
  exact Nat.mul_le_mul_right _ le

/-- Cubed bound for a small support in the union estimate. See `lem:small`. -/
theorem smallSet (z C : ℝ) (k t : ℕ) (hz : 0 < z) (hu : z ≤ 1)
    (hc : 1 ≤ C) (hl : 2*k ≤ 3*t) (ht : t ≤ 2*k) :
    ((C*z^2)^t / z^k)^3 ≤ (C^6*z)^k := by
  rw [div_pow, div_le_iff₀ (by positivity : 0 < (z ^ k)^3)]
  have ca : C^(3*t) ≤ C^(6*k) := pow_le_pow_right₀ hc (by omega)
  have za : z^(6*t) ≤ z^(4*k) := pow_le_pow_of_le_one hz.le hu (by omega)
  have cp : 0 ≤ C := by linarith
  calc
    _ = C^(3*t) * z^(6*t) := by ring
    _ ≤ C^(6*k) * z^(4*k) := mul_le_mul ca za (by positivity) (by positivity)
    _ = _ := by ring

end Critical
