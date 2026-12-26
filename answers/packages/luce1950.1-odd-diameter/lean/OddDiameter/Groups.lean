module

public import OddDiameter.Balance

@[expose] public section

open Finset
open scoped Classical

namespace OddDiameter.Search

variable {V : Type*} [Fintype V] {G : V → Finset V} {x v y b : V} {k : ℕ}
  {T : Search G x (2*k+1)}

def owner (T : Search G x (2*k+1)) (v : V) : V :=
  T.parent^[T.level v - (k+1)] v

noncomputable def group (T : Search G x (2*k+1)) (y : V) : Finset V :=
  univ.filter fun v => T.owner v = y

noncomputable def cost (T : Search G x (2*k+1)) (y : V) : ℕ :=
  ∑ v ∈ T.group y, T.charge k v

noncomputable def free (T : Search G x (2*k+1)) (b : V) :=
  (T.children b).filter fun y => T.cost y = 0

lemma mem_group : v ∈ T.group y ↔ T.owner v = y := by simp [group]

lemma mem_free : v ∈ T.free b ↔ v ∈ T.children b ∧ T.cost v = 0 := mem_filter

omit [Fintype V] in
lemma owner_self (hv : T.level v ≤ k+1) : T.owner v = v := by simp [owner, Nat.sub_eq_zero_of_le hv]

lemma owner_child (hv : k+1 ≤ T.level v) (he : y ∈ T.children v) : T.owner y = T.owner v := by
  have hd := next_level he
  unfold owner
  rw [show T.level y - (k+1) = (T.level v - (k+1))+1 by omega,
    Function.iterate_succ_apply, (child.mp he).2]

lemma owner_level (hv : k+1 ≤ T.level v) : T.level (T.owner v) = k+1 := by
  suffices hh : ∀ t : ℕ, ∀ v, T.level v = k+1+t → T.level (T.owner v) = k+1 from
    hh (T.level v - (k+1)) v (by omega)
  intro t
  induction t with
  | zero =>
    intro u hu
    rw [owner_self (by omega)]
    omega
  | succ t ih =>
    intro u hu
    have hx : u ≠ x := by intro e; subst u; have := T.start; omega
    have hl := T.earlier u hx
    have hm : u ∈ T.children (T.parent u) := child.mpr ⟨hx, rfl⟩
    rw [owner_child (by omega) hm]
    exact ih _ (by omega)

lemma cost_sum (T : Search G x (2*k+1)) :
    (∑ v, T.cost v) = ∑ v, T.charge k v := sum_fiberwise univ T.owner (T.charge k)

lemma cost_le (hv : T.owner v = y) : T.charge k v ≤ T.cost y :=
  single_le_sum (f := T.charge k) (fun _ _ => Nat.zero_le _) (mem_group.mpr hv)

lemma unused_le (hb : T.level b = k) : T.unused b ≤ T.cost b := by
  apply le_trans _ (cost_le (owner_self (T := T) (v := b) (by omega)))
  unfold charge
  rw [hb, show 2*k+1-k = k+1 by omega, Nat.add_mul, one_mul]
  omega

lemma charge_zero (h : T.cost y = 0) (he : T.owner v = y) : T.charge k v = 0 :=
  Nat.eq_zero_of_le_zero ((cost_le he).trans h.le)

lemma retained (h : T.cost y = 0) (he : T.owner v = y) (hv : T.level v < 2*k+1) :
    T.children v = G v := by
  have hh := charge_zero h he
  unfold charge at hh
  apply all_children
  by_contra hne
  have hp := Nat.mul_pos (show 0 < 2*k+1-T.level v by omega) (show 0 < T.unused v by omega)
  omega

lemma linear (h : T.cost y = 0) (he : T.owner v = y) (hv : k+1 < T.level v) :
    ¬ Branch G v := by
  have hh := charge_zero h he
  unfold charge at hh
  intro hb
  unfold Branch at hb
  have hp := Nat.mul_pos (show 0 < T.level v - (k+1) by omega)
    (show 0 < load G v by unfold load; omega)
  omega

lemma advance (h : T.cost y = 0) (he : T.owner v = y) (hl : k+1 ≤ T.level v)
    (hv : T.level v < 2*k+1) {w : V} (e : w ∈ G v) :
    T.level w = T.level v + 1 ∧ T.owner w = y := by
  have hw : w ∈ T.children v := by rwa [retained h he hv]
  exact ⟨next_level hw, (owner_child hl hw).trans he⟩

end OddDiameter.Search
