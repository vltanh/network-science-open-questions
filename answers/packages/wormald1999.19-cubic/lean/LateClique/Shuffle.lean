module

public import LateClique.BlockMass

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

abbrev Pattern (L : ℕ) := Slot L → Bool
abbrev Shuffle (b L : ℕ) :=
  {e : Equiv.Perm (Slot L) // ∀ p, block b (e p) = block b p}

variable {n L t b d i j W : ℕ} {ω : Drawing n L} {p : Slot L} {v : Fin n}

variable {χ ψ : Pattern L} {r : Block b L}

instance shuffle_nonempty (b L : ℕ) : Nonempty (Shuffle b L) :=
  ⟨⟨Equiv.refl _,fun _ => rfl⟩⟩

def Shuffle.undo (e : Shuffle b L) : Shuffle b L :=
  ⟨e.val.symm,fun p => by simpa only [Equiv.apply_symm_apply] using (e.property (e.val.symm p)).symm⟩

def Shuffle.after (e : Shuffle b L) : Equiv.Perm (Shuffle b L) where
  toFun f := ⟨f.val.trans e.val,fun p => (e.property _).trans (f.property p)⟩
  invFun f := ⟨f.val.trans e.val.symm,fun p =>
    (show block b (e.val.symm (f.val p)) = block b (f.val p) from
      e.undo.property _).trans (f.property p)⟩
  left_inv f := by ext p <;> simp
  right_inv f := by ext p <;> simp

def Shuffle.action (e : Shuffle b L) (A : Type) : Equiv.Perm (Slot L → A) where
  toFun f := f ∘ e.val
  invFun f := f ∘ e.val.symm
  left_inv f := by funext p; simp
  right_inv f := by funext p; simp

lemma shuffle_count (e : Shuffle b L) (ω : Drawing n L) (v : Fin n) :
    countAt (ω ∘ e.val) (2*L) v = countAt ω (2*L) v := by
  simp only [countAt,earlier_all,card_filter,Function.comp_apply]
  exact Equiv.sum_comp e.val (fun p => if ω p = v then (1:ℕ) else 0)

lemma shuffle_before (hb : 0 < b) (e : Shuffle b L) (ω : Drawing n L)
    (p : Slot L) (v : Fin n) :
    countAt (ω ∘ e.val) (start b (position p)) v =
      countAt ω (start b (position (e.val p))) v := by
  simp only [countAt,earlier,filter_filter,card_filter,Function.comp_apply]
  rw [← Equiv.sum_comp e.val (fun q => if position q < start b (position (e.val p)) ∧
    ω q = v then (1:ℕ) else 0)]
  simp only [before_block hb,e.property]

lemma shuffle_mass (hb : 0 < b) (e : Shuffle b L) (ω : Drawing n L) (d : ℕ) :
    blockMass d b (ω ∘ e.val) (2*L) = blockMass d b ω (2*L) := by
  simp only [blockMass,withinCap,shuffle_count,earlier_all]
  split
  · rw [← Equiv.prod_comp e.val (fun q => blockFactor d b ω (position q))]
    simp only [blockFactor,available,shuffle_before hb]
  rfl

lemma shuffle_mean (hb : 0 < b) (e : Shuffle b L) (f : Drawing n L → ℝ) :
    blockMean d b (2*L) (fun ω => f (ω ∘ e.val)) = blockMean d b (2*L) f := by
  simp only [blockMean,uniformMean]
  rw [← Equiv.sum_comp (e.action (Fin n)) (fun ω => blockMass d b ω (2*L) * f ω)]
  congr 1
  apply sum_congr rfl
  intro ω _
  rw [show e.action (Fin n) ω = ω ∘ e.val by rfl,shuffle_mass hb]

lemma blockMean_shuffle (hb : 0 < b) (f : Drawing n L → ℝ) :
    blockMean d b (2*L) f = blockMean d b (2*L) (fun ω =>
      uniformMean fun e : Shuffle b L => f (ω ∘ e.val)) := by
  have h : uniformMean (fun e : Shuffle b L =>
      blockMean d b (2*L) (fun ω => f (ω ∘ e.val))) = blockMean d b (2*L) f := by
    simp only [shuffle_mean hb,mean_const]
  refine h.symm.trans ?_
  simp only [blockMean,← mean_scale]
  exact mean_comm _

end LateClique
