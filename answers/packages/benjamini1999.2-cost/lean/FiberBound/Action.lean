module

public import FiberBound.Adjacency

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Incidence

variable {Q : Type}

variable {M : Type} [Group M]

open Monoid.CoprodI

def relabel (a : Equiv.Perm Q) : Bags M Q →* Bags M Q :=
  lift (M := fun _ : Q => M) (fun i => of (M := fun _ : Q => M) (i := a i))

@[simp] lemma relabel_hop (a : Equiv.Perm Q) (i : Q) (b : M) :
    relabel a (hop i b) = hop (a i) b := by
  unfold relabel hop
  rw [lift_of]

lemma relabel_mul (a b : Equiv.Perm Q) (x : Bags M Q) :
    relabel (a*b) x = relabel a (relabel b x) := by
  induction x using Monoid.CoprodI.induction_left with
  | one => simp
  | @mul i c y ih =>
    change relabel (a*b) (hop i c * y) = relabel a (relabel b (hop i c * y))
    simp [ih, Equiv.Perm.mul_apply]

lemma relabel_id (x : Bags M Q) : relabel 1 x = x := by
  induction x using Monoid.CoprodI.induction_left with
  | one => simp
  | @mul i c y ih =>
    change relabel 1 (hop i c * y) = hop i c * y
    simp [ih]

def action (M Q : Type) [Group M] : Equiv.Perm Q →* MulAut (Bags M Q) where
  toFun a :=
    { toFun := relabel a
      invFun := relabel a⁻¹
      left_inv := fun x => by simp [← relabel_mul, relabel_id]
      right_inv := fun x => by simp [← relabel_mul, relabel_id]
      map_mul' := map_mul _ }
  map_one' := MulEquiv.ext relabel_id
  map_mul' a b := MulEquiv.ext (relabel_mul a b)

abbrev Act (M Q : Type) [Group M] := (Bags M Q) ⋊[action M Q] Equiv.Perm Q

def frame (M Q : Type) [Group M] : Act M Q ≃ Flag M Q where
  toFun g := (g.left⁻¹, g.right)
  invFun v := ⟨v.1⁻¹, v.2⟩
  left_inv g := by simp
  right_inv v := by simp

@[simp] lemma frame_one : frame M Q 1 = (1,1) := by simp [frame]

lemma frame_mul (g t : Act M Q) : frame M Q (g*t) =
    (relabel g.right (t.left⁻¹) * g.left⁻¹, g.right * t.right) := by
  change ((g.left * relabel g.right t.left)⁻¹, g.right*t.right) = _
  rw [mul_inv_rev, map_inv]

lemma frame_invariant (J : Finset Q) (g u v : Act M Q) :
    joined J (frame M Q u) (frame M Q v) → joined J (frame M Q (g*u)) (frame M Q (g*v)) := by
  rintro ⟨i,hi,hj,b,hb,h⟩
  change v.left⁻¹ = hop i b * u.left⁻¹ at h
  rw [frame_mul, frame_mul]
  exact ⟨g.right i,(chosen_mul _ _ _ _).mpr hi,(chosen_mul _ _ _ _).mpr hj,b,hb,
    by simp [h,mul_assoc]⟩

lemma frame_shift (x : Bags M Q) : ∃ g, move (frame M Q) g = shift x := by
  let g : Act M Q := ⟨x⁻¹,1⟩
  refine ⟨g, Equiv.ext fun v => ?_⟩
  obtain ⟨u,rfl⟩ := (frame M Q).surjective v
  rw [move_apply, Equiv.symm_apply_apply]
  change frame M Q (g * u) = (u.left⁻¹*x,u.right)
  rw [frame_mul]
  change (relabel (1 : Equiv.Perm Q) u.left⁻¹ * (x⁻¹)⁻¹, 1*u.right) = _
  simp [relabel_id]

lemma frame_model [Fintype M] [Fintype Q] (hm : 1 < Fintype.card M)
    (J : Finset Q) (hj : 1 < J.card) :
    ∃ S : Finset (Act M Q), cayley (joined J) (frame M Q) S ∧
      (S.card:ℝ) = J.card * ((Fintype.card M:ℝ)-1) * width J := by
  let e := frame M Q
  let S := (neighbors J (e 1)).map e.symm.toEmbedding
  have mem : ∀ g : Act M Q, g ∈ S ↔ joined J (e 1) (e g) := by
    intro g
    simp [S]
  have adj : ∀ g h : Act M Q, joined J (e g) (e h) ↔ g⁻¹ * h ∈ S := by
    intro g h
    rw [mem]
    constructor
    · intro hv
      simpa [e] using frame_invariant J g⁻¹ g h hv
    · intro hv
      simpa [e] using frame_invariant J g 1 (g⁻¹*h) hv
  refine ⟨S,⟨fun h => joined_irrefl _ _ ((mem _).mp h), ?_, ?_, adj⟩, ?_⟩
  · intro g hg
    simpa using (adj g 1).mp (joined_symm ((mem _).mp hg))
  · let H := Subgroup.closure (S : Set (Act M Q))
    apply H.eq_top_iff'.mpr
    intro g
    have hP := connected hm J hj (fun v => e.symm v ∈ H)
      (by rw [← frame_one, show frame M Q = e by rfl,Equiv.symm_apply_apply]; exact H.one_mem)
    have stepP : ∀ v w, joined J v w → e.symm v ∈ H → e.symm w ∈ H := by
      intro v w hv hH
      have hS : (e.symm v)⁻¹ * e.symm w ∈ S :=
        (adj _ _).mp (by simpa using hv)
      simpa using H.mul_mem hH (Subgroup.subset_closure hS)
    simpa using hP stepP (e g)
  · unfold S
    rw [card_map]
    exact degree_card _ _

end Incidence

end FiberBound
