module

public import CutAdvice.Rounding

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CutAdvice

variable {V : Type} [Fintype V]

/-- A parallel path projects the entire set of maximizers. See `thm:path`. -/
theorem pathProjection (I : Type) (U : I → Prop) (v : I → ℝ) (u : I)
    (r b : ℝ) (hr : 0 ≤ r) (hu : U u) (hb : b ≤ r) :
    (∀ i, U i → ∀ z : ℝ, -r ≤ z → z ≤ r → v i + z ≤ v u + b) ↔
    b = r ∧ ∀ i, U i → v i ≤ v u := by
  constructor
  · intro he
    have hx := (parallelPath (v u) (v u) b r le_rfl hb
      (he u hu r (by linarith) le_rfl)).2
    refine ⟨hx, fun i hi => ?_⟩
    linarith [he i hi r (by linarith) le_rfl]
  · rintro ⟨hb',ho⟩ i hi c _ hc
    linarith [ho i hi]

/-- A feasible projected flow of the translated value is maximum. See `thm:opt`. -/
theorem maximum (I : Type) [Fintype I] (w : I → I → ℝ)
    (x y h F G : I → ℝ) (z D V M : ℝ) (R : I → I → ℝ)
    (hh : ∀ i, 0 ≤ h i) (hd : 0 ≤ D)
    (hmax : ∀ r f g v, feasible w (x+h) (y+h) (z+D) r f g v → value f v ≤ M)
    (hp : feasible w x y z R F G V ∧ value F V = M - (D + ∑ i, h i)) :
    feasible w x y z R F G V ∧
    ∀ r f g v, feasible w x y z r f g v → value f v ≤ value F V := by
  refine ⟨hp.1, ?_⟩
  intro r f g v hf
  obtain ⟨hb,he⟩ := lift I w r x y f g h z v D hf hh hd
  linarith [hp.2, hmax r (f+h) (g+h) (v+D) hb]

end CutAdvice
