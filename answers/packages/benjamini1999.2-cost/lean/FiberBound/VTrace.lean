module

public import FiberBound.VAlarms
public import FiberBound.VObservations

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Virtual

namespace Phase.Model

open Virtual.Tree Marginal

variable {A H Ω : Type} {B : Window A} {n : ℕ} [NeZero n]
  {R : Site A H → Site A H → Prop} (M : Model B H Ω n)

/-- Transport every label, including unused labels. Reverse edges use inverse
permutations. The free group furnishes path independence. -/
def carry : FreeGroup A →* Equiv.Perm (Ω × Slot B H) :=
  FreeGroup.lift fun a => Equiv.prodShear (M.act (letter (a,true)))
    (fun ω => M.mate ω (a,true))

lemma carry_pos (ω : Ω) (a : A) (u v : Slot B H) (h : overlap (a,true) u v) :
    M.carry (letter (a,true)) (ω,(M.tag ω).1 u) =
      (M.act (letter (a,true)) ω,(M.tag (M.act (letter (a,true)) ω)).1 v) := by
  unfold carry
  rw [show letter (a,true) = FreeGroup.of a from rfl,FreeGroup.lift_apply_of]
  exact Prod.ext rfl (((M.pair ω (a,true)).choose_spec u v h).1)

lemma carry_step (ω : Ω) (d : Dir A) (u v : Slot B H) (h : overlap d u v) :
    M.carry (letter d) (ω,(M.tag ω).1 u) =
      (M.act (letter d) ω,(M.tag (M.act (letter d) ω)).1 v) := by
  rcases d with ⟨a,b⟩
  cases b
  · apply (M.carry (letter (a,true))).injective
    have he : letter (a,true) * letter (a,false) = 1 := back_right (a,true)
    rw [← Equiv.Perm.mul_apply,← map_mul,he,map_one,Equiv.Perm.one_apply,
      carry_pos _ _ _ _ _ (undo _ h),← Equiv.Perm.mul_apply,← map_mul,he,map_one,
      Equiv.Perm.one_apply]
  · exact M.carry_pos _ _ _ _ h

def trace (ω : Ω) (x : FreeGroup A) (u : Slot B H) : Ω × Slot B H :=
  M.carry x⁻¹ (M.act x ω,(M.tag (M.act x ω)).1 u)

lemma next_trace (ω : Ω) (x : FreeGroup A) (d : Dir A)
    (u v : Slot B H) (h : overlap d u v) :
    M.trace ω x u = M.trace ω (letter d * x) v := by
  rw [trace,trace,mul_inv_rev,map_mul,map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,
    ← carry_step _ _ _ _ _ h,← Equiv.Perm.mul_apply (M.carry (letter d)⁻¹),← map_mul,inv_mul_cancel,
    map_one,Equiv.Perm.one_apply]

def signature (ω : Ω) (v : Site A H) := M.trace ω v.1 (center B v.2)

lemma signature_shift (ω : Ω) (x : FreeGroup A) (v : Site A H) :
    M.signature (M.act x⁻¹ ω) (shift x v) = M.carry x⁻¹ (M.signature ω v) := by
  simp only [signature,trace,shift_apply,act_shift]
  simp only [mul_inv_rev,map_mul,Equiv.Perm.mul_apply]


lemma read_signature (hb : covers R B) (ω : Ω) (u : Slot B H) :
    M.signature ω (site u) = (ω,(M.tag ω).1 u) := by
  have hh := read_home hb (M.trace ω) (fun _ => True) (fun _ _ => trivial)
    (fun x d u v h _ _ => M.next_trace ω x d u v h) u
  simp only [trace,map_one,inv_one,Equiv.Perm.one_apply] at hh
  exact hh.symm

variable [Fintype A] [Fintype H]

/-- A phase cell refined by its transported label cannot identify distinct
parts of the same bag. -/
def partition (ω : Ω) (v : Site A H) :=
  (M.assign ω v).filter fun w => M.signature ω w = M.signature ω v

lemma partition_iff (ω : Ω) (v w : Site A H) :
    w ∈ M.partition ω v ↔ M.key ω w = M.key ω v ∧ M.signature ω w = M.signature ω v := by
  rw [partition,mem_filter,M.assign_iff]

lemma partition_cells (ω : Ω) : cells (M.partition ω) := by
  refine ⟨fun v => by simp [partition_iff],fun v w h => ?_⟩
  obtain ⟨h₁,h₂⟩ := (M.partition_iff ω v w).mp h
  ext u
  rw [partition_iff,partition_iff,h₁,h₂]

lemma partition_shift (z : FreeGroup A) :
    ∃ τ : Equiv.Perm Ω, ∀ ω v, M.partition (τ ω) (shift z v) =
      (M.partition ω v).map (shift z).toEmbedding := by
  refine ⟨M.act z⁻¹,fun ω v => ?_⟩
  ext w
  obtain ⟨u,rfl⟩ := (shift z).surjective w
  rw [mem_map_equiv,Equiv.symm_apply_apply,partition_iff,partition_iff,
    key_shift,key_shift,signature_shift,signature_shift]
  exact and_congr (shift z).injective.eq_iff (M.carry z⁻¹).injective.eq_iff

lemma preserve [Fact (1 < n)] (hb : covers R B) (ω : Ω) (hr : ∀ i, ¬ M.ring ω i)
    (u v : Slot B H) :
    site u ∈ M.partition ω (site v) ↔ (M.tag ω).1 u = (M.tag ω).1 v := by
  rw [partition_iff,← identify _ hb ω hr u,← identify _ hb ω hr v,
    read_signature _ hb,read_signature _ hb]
  simp only [atSlot,map_one,Equiv.Perm.one_apply]
  exact ⟨fun h => congrArg Prod.snd h.2,fun h => by rw [h]; exact ⟨rfl,rfl⟩⟩

lemma pattern_eq {I : Type} [Fact (1 < n)] (hb : covers R B) (ω : Ω)
    (hr : ∀ i, ¬ M.ring ω i) (T : H → I → Slot B H) (h : H) :
    pattern (site ∘ T h) (M.partition ω) = coded T (M.tag ω) h := by
  funext i j
  exact decide_eq_decide.mpr (M.preserve hb ω hr _ _)

end Phase.Model

end Virtual

end FiberBound
