module

public import BridgeRows.Separation

@[expose] public section
open MeasureTheory Filter Finset
open scoped RealInnerProductSpace
open scoped Classical
noncomputable section

namespace BridgeRows

variable {I Z S H : Type} [MeasurableSpace Z] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {ν : Measure Z} {M : ℝ} {b : I → H}
  {letter : Z → I → S} {v : Z → I → H}

/-- A centered family admits a simultaneous nonpositive direction. See `lem:descent`. -/
theorem descent [Fintype I] [IsProbabilityMeasure ν] [CompleteSpace H]
    (e : Encoding ν b letter v M) (r : I → H) :
    ∃ z, (∑ i, inner ℝ (r i) (v z i - b i)) ≤ 0 := by
  let f (i : I) (z : Z) := inner ℝ (r i) (v z i - b i)
  have h (i : I) : Integrable (fun z => v z i - b i) ν :=
    (e.integ i).sub (integrable_const _)
  have hf (i : I) (_ : i ∈ univ) : Integrable (f i) ν :=
    (h i).const_inner (r i)
  have hz : (∫ z, ∑ i, f i z ∂ν) = 0 := by
    rw [integral_finsetSum _ hf]
    apply sum_eq_zero
    intro i _
    unfold f
    rw [integral_inner (h i), integral_sub (e.integ i) (integrable_const _),
      e.mean, integral_const]
    simp
  by_contra! hn
  have hnn : 0 ≤ᵐ[ν] fun z => ∑ i, f i z := Eventually.of_forall fun z => (hn z).le
  have z0 := (integral_eq_zero_iff_of_nonneg_ae hnn (integrable_finsetSum _ hf)).mp hz
  obtain ⟨z,hz'⟩ := z0.exists
  exact (hn z).ne' hz'

/-- A bounded step increases the squared error by at most its squared size. See `lem:update`. -/
theorem update [Fintype I] (r h : I → H)
    (hb : ∀ i, ‖h i‖ ≤ M) (hs : (∑ i, inner ℝ (r i) (h i)) ≤ 0) :
    loss (fun i => r i + h i) ≤ loss r + Fintype.card I * M^2 := by
  have h2 : ∑ i, ‖h i‖^2 ≤ Fintype.card I * M^2 :=
    calc
      _ ≤ ∑ _i : I, M^2 := sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hb i) _
      _ = _ := by simp
  simp only [loss, norm_add_sq_real, sum_add_distrib, ← mul_sum]
  linarith

/-- A common choice of samples gives short descriptions with small total error. See `thm:compression`. -/
theorem compress [Fintype I] [IsProbabilityMeasure ν] [CompleteSpace H]
    (e : Encoding ν b letter v M) (m : ℕ) :
    ∃ (tag : I → Fin m → S) (a : I → H),
      (∀ i j, tag i = tag j → a i = a j) ∧
      loss (residual b a m) ≤ m * (Fintype.card I : ℝ) * M^2 := by
  induction m with
  | zero =>
      refine ⟨fun _ => Fin.elim0, fun _ => 0, fun _ _ _ => rfl, ?_⟩
      simp [loss, residual]
  | succ m ih =>
      obtain ⟨tag,a,hs,hl⟩ := ih
      obtain ⟨z,hz⟩ := descent e (residual b a m)
      let t (i : I) : Fin (m+1) → S :=
        Fin.cons (α := fun _ => S) (letter z i) (tag i)
      refine ⟨t, fun i => a i + v z i, ?_, ?_⟩
      · intro i j hij
        have head : letter z i = letter z j := by
          simpa [t] using congrFun hij 0
        have tail : tag i = tag j := by
          funext k
          simpa [t] using congrFun hij k.succ
        exact congrArg₂ (· + ·) (hs i j tail) (e.same z i j head)
      · have he : residual b (fun i => a i + v z i) (m+1) =
            fun i => residual b a m i + (v z i - b i) := by
          funext i
          simp only [residual, Nat.cast_add, Nat.cast_one, add_smul, one_smul,
            sub_add_sub_comm]
        rw [he]
        refine (update _ _ (e.bound z) hz).trans ?_
        push_cast
        linarith

end BridgeRows
