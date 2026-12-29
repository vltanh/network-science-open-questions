module

public import FiberBound.VPhase

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Virtual

namespace Phase

open Virtual.Tree

variable {A H Ω : Type} {B : Window A} {n : ℕ} [NeZero n]

abbrev Index {A : Type} (B : Window A) (H : Type) := FreeGroup A × Slot B H

namespace Model

variable (M : Model B H Ω n)

def mate (ω : Ω) (d : Dir A) : Equiv.Perm (Slot B H) := (M.pair ω d).choose

def advance (ω : Ω) (p : Index B H) : Index B H :=
  let z := M.act p.1 ω
  match (M.tag z).2 p.2 with
  | some d => (letter d * p.1, M.mate z d p.2)
  | none => p

def anchor (ω : Ω) (p : Index B H) : Index B H :=
  (M.advance ω)^[(M.clock (M.act p.1 ω) p.2).val] p

def atSlot (ω : Ω) (x : FreeGroup A) (u : Slot B H) : Index B H :=
  M.anchor ω (x,(M.tag (M.act x ω)).1 u)

def key (ω : Ω) (v : Site A H) := M.atSlot ω v.1 (center B v.2)


lemma act_shift (ω : Ω) (x z : FreeGroup A) :
    M.act (x * z) (M.act z⁻¹ ω) = M.act x ω := by
  rw [← Equiv.Perm.mul_apply,← map_mul,mul_inv_cancel_right]

lemma advance_shift (ω : Ω) (z : FreeGroup A) :
    Function.Semiconj (shift z) (M.advance ω) (M.advance (M.act z⁻¹ ω)) := by
  rintro ⟨x,j⟩
  unfold advance
  simp only [shift_apply,act_shift]
  cases (M.tag (M.act x ω)).2 j <;> simp [mul_assoc]

lemma anchor_shift (ω : Ω) (z : FreeGroup A) (p : Index B H) :
    M.anchor (M.act z⁻¹ ω) (shift z p) = shift z (M.anchor ω p) := by
  unfold anchor
  have h : M.act (shift z p).1 (M.act z⁻¹ ω) = M.act p.1 ω := M.act_shift _ _ _
  rw [h]
  exact ((M.advance_shift ω z).iterate_right _ p).symm

lemma key_shift (ω : Ω) (z : FreeGroup A) (v : Site A H) :
    M.key (M.act z⁻¹ ω) (shift z v) = shift z (M.key ω v) := by
  unfold key atSlot
  rw [shift_apply]
  dsimp only
  rw [M.act_shift]
  exact M.anchor_shift ω z (v.1,(M.tag (M.act v.1 ω)).1 (center B v.2))

lemma follow [Fact (1 < n)] (ω : Ω) (x : FreeGroup A) (d : Dir A)
    (u v : Slot B H) (h : overlap d u v)
    (hp : (M.tag (M.act x ω)).2 ((M.tag (M.act x ω)).1 u) = some d)
    (hc : M.clock (M.act x ω) ((M.tag (M.act x ω)).1 u) ≠ 0) :
    M.atSlot ω x u = M.atSlot ω (letter d * x) v := by
  rw [atSlot,atSlot,map_mul,Equiv.Perm.mul_apply]
  let z := M.act x ω
  let j := (M.tag z).1 u
  let k := (M.tag (M.act (letter d) z)).1 v
  have hm : M.mate z d j = k := ((M.pair z d).choose_spec u v h).1
  have ha : M.advance ω (x,j) = (letter d * x,k) := by
    unfold advance
    dsimp only
    rw [show (M.tag (M.act x ω)).2 j = some d from hp]
    exact Prod.ext rfl hm
  have hn : 1 ≤ (M.clock z j).val := Nat.one_le_iff_ne_zero.mpr
    (fun he => hc ((ZMod.val_eq_zero _).mp he))
  have hr : (M.clock (M.act (letter d * x) ω) k).val + 1 = (M.clock z j).val := by
    rw [map_mul,Equiv.Perm.mul_apply]
    have h₁ : M.clock (M.act (letter d) z) k = M.clock z j - 1 := M.phase _ _ _ _ h hp
    rw [show M.act x ω = z from rfl,h₁,ZMod.val_sub (by rw [ZMod.val_one];exact hn),
      ZMod.val_one,Nat.sub_add_cancel hn]
  change (M.advance ω)^[(M.clock z j).val] (x,j) =
    (M.advance ω)^[(M.clock (M.act (letter d * x) ω) k).val] (letter d * x,k)
  rw [← hr,Function.iterate_succ_apply,ha]

lemma match_slots [Fact (1 < n)] (ω : Ω) (x : FreeGroup A) (d : Dir A)
    (u v : Slot B H) (h : overlap d u v)
    (hc : ∀ j, M.clock (M.act x ω) j ≠ 0)
    (ht : ∀ j, M.clock (M.act (letter d * x) ω) j ≠ 0) :
    M.atSlot ω x u = M.atSlot ω (letter d * x) v := by
  by_cases hp : (M.tag (M.act x ω)).2 ((M.tag (M.act x ω)).1 u) = some d
  · exact M.follow ω x d u v h hp (hc _)
  have hq := mt ((M.pair (M.act x ω) d).choose_spec u v h).2.mpr hp
  have h' : (M.tag (M.act (letter d * x) ω)).2 ((M.tag (M.act (letter d * x) ω)).1 v) =
      some (back d) := by
    rw [map_mul,Equiv.Perm.mul_apply]
    exact not_not.mp hq
  have hf := M.follow ω (letter d * x) (back d) v u (undo _ h) h' (ht _)
  rwa [← mul_assoc,back_left,one_mul,eq_comm] at hf

variable [Fintype A] [Fintype H]

lemma advance_finite (ω : Ω) (p : Index B H) : Set.Finite {q | M.advance ω q = p} := by
  refine (((Set.finite_range (fun i : Dir A => letter (back i) * p.1)).insert p.1).prod
    (Set.finite_univ (α := Slot B H))).subset ?_
  intro q h
  change M.advance ω q = p at h
  refine ⟨?_,Set.mem_univ _⟩
  unfold advance at h
  dsimp only at h
  split at h
  · rename_i d hd
    apply Set.mem_insert_of_mem
    exact ⟨d,by rw [← h]; simp only [← mul_assoc,back_left,one_mul]⟩
  · rw [h]
    exact Set.mem_insert _ _

lemma iter_finite (ω : Ω) (p : Index B H) (k : ℕ) :
    Set.Finite {q | (M.advance ω)^[k] q = p} := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := ih.biUnion (t := fun z => {q | M.advance ω q = z})
      (fun z _ => M.advance_finite ω z)
    apply h.subset
    intro q hq
    exact Set.mem_iUnion₂.mpr ⟨M.advance ω q,hq,rfl⟩

lemma anchor_finite (ω : Ω) (p : Index B H) : Set.Finite {q | M.anchor ω q = p} := by
  refine (Set.finite_iUnion fun k : Fin n => M.iter_finite ω p k.val).subset ?_
  intro q h
  exact Set.mem_iUnion.mpr ⟨⟨_,(M.clock (M.act q.1 ω) q.2).val_lt⟩,h⟩

lemma key_finite (ω : Ω) (p : Index B H) : Set.Finite {v | M.key ω v = p} := by
  refine (((M.anchor_finite ω p).image Prod.fst).prod
    (Set.finite_univ (α := H))).subset ?_
  rintro ⟨x,h⟩ he
  exact ⟨⟨(x,(M.tag (M.act x ω)).1 (center B h)),he,rfl⟩,Set.mem_univ _⟩

def assign (ω : Ω) (v : Site A H) := (M.key_finite ω (M.key ω v)).toFinset

lemma assign_iff (ω : Ω) (v w : Site A H) :
    w ∈ M.assign ω v ↔ M.key ω w = M.key ω v := by
  exact Set.Finite.mem_toFinset _

lemma valid (ω : Ω) : cells (M.assign ω) := by
  simp only [cells,assign_iff]
  exact ⟨fun _ => trivial,fun v w h => by ext y; simp [assign_iff,h]⟩

lemma covariance (z : FreeGroup A) :
    ∃ τ : Equiv.Perm Ω, ∀ ω v, M.assign (τ ω) (shift z v) =
      (M.assign ω v).map (shift z).toEmbedding := by
  refine ⟨M.act z⁻¹,fun ω v => ?_⟩
  ext w
  obtain ⟨u,rfl⟩ := (shift z).surjective w
  rw [mem_map_equiv,Equiv.symm_apply_apply,assign_iff,assign_iff,key_shift,key_shift]
  exact (shift z).injective.eq_iff

end Model

end Phase

end Virtual

end FiberBound
