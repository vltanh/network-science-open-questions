module

public import FiberBound.VKey

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Virtual

namespace Phase

open Virtual.Tree Label

abbrev Alarm {A : Type} (B : Window A) (H : Type) := B.val × B.val × Slot B H

namespace Model

variable {A H Ω : Type} {B : Window A} {n : ℕ} [NeZero n]
  {R : Site A H → Site A H → Prop} (M : Model B H Ω n)

def ring (ω : Ω) (a : Alarm B H) := M.clock (M.act (a.1.val⁻¹ * a.2.1.val) ω) a.2.2 = 0

omit [NeZero n] in
lemma read_home {Y : Type} (hb : covers R B) (f : FreeGroup A → Slot B H → Y)
    (P : FreeGroup A → Prop) (hp : ∀ z g : B.val, P (z.val⁻¹ * g.val))
    (hm : ∀ x d u v, overlap d u v → P x → P (letter d*x) → f x u = f (letter d*x) v)
    (u : Slot B H) : f 1 u = f u.1.val (center B u.2) := by
  let g := u.1.val
  let h := u.2
  have hpath (z : FreeGroup A) (hz : z ∈ B.val) :
      ∃ hz : z ∈ B.val, f (z⁻¹ * g) (⟨z,hz⟩,h) = f u.1.val (center B u.2) := by
    have hh := hb.2 z hz
    clear hz
    induction hh with
    | refl =>
      refine ⟨B.property,?_⟩
      rw [inv_one,one_mul]
      rfl
    | @tail x y hx hy ih =>
      obtain ⟨hz,d,rfl⟩ := hy
      obtain ⟨hx',ih⟩ := ih
      have he : (x * letter d)⁻¹ * g = letter (back d) * (x⁻¹ * g) := by
        rw [mul_inv_rev,mul_assoc,inv_eq_of_mul_eq_one_left (back_left d)]
      have hov : overlap (back d) (⟨x,hx'⟩,h) (⟨x * letter d,hz⟩,h) := by
        simp only [overlap,site,shift_apply,mul_assoc,back_right,mul_one]
      refine ⟨hz,?_⟩
      rw [he,← ih,eq_comm]
      exact hm _ _ _ _ hov (hp ⟨x,hx'⟩ u.1) (by rw [← he];exact hp ⟨_,hz⟩ u.1)
  obtain ⟨_,he⟩ := hpath g u.1.property
  simpa [g,h] using he

lemma identify [Fact (1 < n)] (hb : covers R B) (ω : Ω)
    (hr : ∀ i, ¬ M.ring ω i) (u : Slot B H) :
    M.atSlot ω 1 u = M.key ω (site u) := by
  exact read_home hb (M.atSlot ω) (fun x => ∀ j, M.clock (M.act x ω) j ≠ 0)
    (fun z g j => hr (z,g,j)) (M.match_slots ω) u

variable [Fintype A] [Fintype H] {G : Type} [Group G] {e : G ≃ Site A H} {S : Finset G}

def incident (R : Site A H → Site A H → Prop) (ω : Ω) :=
  ∑ h, induced R (M.assign ω (1,h)) (1,h)

lemma faithful [Fact (1 < n)] (he : treeChart R e S) (hb : covers R B) (ω : Ω)
    (hr : ∀ i, ¬ M.ring ω i) : (reward R (M.tag ω) : ℝ) ≤ M.incident R ω := by
  rw [reward,Nat.cast_sum,incident]
  refine sum_le_sum fun h _ => ?_
  rw [← Patch.neighbor_count he hb,Nat.cast_le]
  refine card_le_card fun u hu => ?_
  obtain ⟨ha,hb'⟩ := (mem_filter.mp hu).2
  refine mem_filter.mpr ⟨mem_univ _,ha,(Patch.selected _ _ _).mpr ?_⟩
  have hk := M.identify hb ω hr u
  rw [atSlot,map_one,Equiv.Perm.one_apply,hb'] at hk
  have hs : shift (1 : FreeGroup A) (site u) = site u := by simp
  rw [hs,assign_iff,← hk]
  simp [key,atSlot]

def ceiling (B : Window A) (H : Type) [Fintype H] : ℝ :=
  Fintype.card H * (Fintype.card (Slot B H) : ℝ)

omit [Fintype A] in
lemma reward_bound (R : Site A H → Site A H → Prop) (s : Tag B H) :
    (reward R s : ℝ) ≤ ceiling B H := by
  rw [reward,Nat.cast_sum,ceiling]
  calc
    _ ≤ ∑ _ : H, (Fintype.card (Slot B H) : ℝ) :=
      sum_le_sum fun _ _ => by rw [Nat.cast_le]; exact card_le_univ _
    _ = _ := by simp

lemma error [Fact (1 < n)] (he : treeChart R e S) (hb : covers R B) (ω : Ω) :
    (reward R (M.tag ω) : ℝ) ≤ M.incident R ω +
      ceiling B H * ∑ i, bit (M.ring ω i) := by
  have hn : 0 ≤ ceiling B H := by unfold ceiling; positivity
  by_cases hr : ∀ i, ¬ M.ring ω i
  · exact (M.faithful he hb ω hr).trans (le_add_of_nonneg_right
      (mul_nonneg hn (sum_nonneg fun _ _ => bit_nn _)))
  push Not at hr
  obtain ⟨i,hi⟩ := hr
  have h0 : 1 ≤ ∑ i, bit (M.ring ω i) := by
    have ht := single_le_sum (f := fun i => bit (M.ring ω i))
      (fun _ _ => bit_nn _) (mem_univ i)
    simpa only [bit,ite_eq_left hi] using ht
  exact (reward_bound _ _).trans ((le_mul_of_one_le_right hn h0).trans
    (le_add_of_nonneg_left (sum_nonneg fun _ _ => Nat.cast_nonneg _)))

end Model

end Phase

end Virtual

end FiberBound
