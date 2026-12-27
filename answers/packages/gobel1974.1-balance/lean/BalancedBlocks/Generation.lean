module

public import BalancedBlocks.Drawing

@[expose] public section
open Finset Module Filter
open scoped Classical Topology
noncomputable section

namespace BalancedBlocks

variable {V E C : Type} [Fintype V] [Fintype E] [Fintype C]

namespace Drawing

variable {G : Net V E} {Z : Submodule ℝ (C → ℝ)} {a : E → C} {s : E → ℝ}
variable [Nonempty V] [Nonempty E]

theorem extract_shape (D : Drawing G Z a s) (h : G.Connected) (T : Template Z)
    (bal : G.Balanced) : ∃ t : ℝ, 0 < t ∧ Shape Z (fun i => t * mass a i) := by
  obtain ⟨P, p, _⟩ := walk_projection G h
  let b := Classical.arbitrary E
  let t := P b b
  have pos : 0 < t := positive_diagonal G h p bal (D.nontrivial T) b
  have eq (e : E) : P e e = t := (balanced_response G h p).mp bal e b
  obtain ⟨r, inv⟩ := D.onto.hasRightInverse
  choose y hy rows using fun i => D.exhaustive h _ (p (r i)).1
  let R (i : C) := (s (r i) / t) • y i
  refine ⟨t, pos, fun i => mul_pos pos (mass_pos D.onto i), R,
    fun i => ⟨Z.smul_mem _ (hy i), ?_⟩, ?_⟩
  · intro z hz
    calc
      _ = s (r i) * ∑ j, mass a j * y i j * z j := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        simp only [R, Pi.smul_apply, smul_eq_mul]
        field_simp
      _ = s (r i) * liftRows a s z (r i) := by
        rw [D.pairing, rows]
        have row := (p (r i)).2 _ (D.localFlow z hz)
        simp only [one_mul] at row
        exact congrArg _ row
      _ = z i := by
        change s (r i) * (s (r i) * z (a (r i))) = _
        rw [← mul_assoc, ← pow_two, D.signs, one_mul, inv]
  · intro i
    have val : s (r i) * y i (a (r i)) = P (r i) (r i) := congrFun (rows i) (r i)
    rw [inv, eq] at val
    change (s (r i) / t) * y i i = 1
    rw [div_mul_eq_mul_div, val, div_self pos.ne']

theorem realize (D : Drawing G Z a s) (h : G.Connected) {w : C → ℝ} (hw : Shape Z w)
    (t : ℝ) (prop : ∀ i, w i = t * mass a i) : G.Balanced := by
  obtain ⟨_, R, resp, diag⟩ := hw
  let P (e : E) := (t * s e) • liftRows a s (R (a e))
  have p : Response G.cycles (fun _ => 1) P := by
    refine fun e => ⟨G.cycles.smul_mem _ (D.localFlow _ (resp (a e)).1), ?_⟩
    intro z hz
    obtain ⟨y, hy, rfl⟩ := D.exhaustive h z hz
    calc
      _ = (t * s e) * ∑ f, liftRows a s (R (a e)) f * liftRows a s y f := by
        simp only [P, Pi.smul_apply, smul_eq_mul, one_mul, mul_sum, mul_assoc]
      _ = s e * ∑ i, w i * R (a e) i * y i := by
        rw [← D.pairing, mul_sum, mul_sum]
        exact sum_congr rfl fun i _ => by rw [prop]; ring
      _ = _ := by rw [(resp (a e)).2 y hy]; rfl
  have constant (e : E) : P e e = t := by
    change t * s e * (s e * R (a e) (a e)) = t
    rw [diag, mul_one, mul_assoc, ← pow_two, D.signs, mul_one]
  exact (balanced_response G h p).mpr fun e f => (constant e).trans (constant f).symm

end Drawing

/-- A drawing is balanced precisely for class sizes proportional to its shape. See `thm:generation`. -/
theorem generation (G : Net V E) [Nonempty V] [Nonempty E] (h : G.Connected)
    (Z : Submodule ℝ (C → ℝ)) (T : Template Z) (w : C → ℝ) (hw : Shape Z w)
    (a : E → C) (s : E → ℝ) (D : Drawing G Z a s) :
    G.Balanced ↔ ∃ t : ℝ, 0 < t ∧ ∀ i, w i = t * mass a i := by
  constructor
  · intro hb
    obtain ⟨t, pos, ht⟩ := D.extract_shape h T hb
    exact ⟨t, pos, congrFun (shape_unique Z T w _ hw ht)⟩
  · rintro ⟨t, _, prop⟩
    exact D.realize h hw t prop

end BalancedBlocks
