module

public import FiberBound.AxisDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Axis

namespace Cycle

def state (T : Set ℤ) (M i : ℕ) (t : Fin M) : Bool :=
  decide ((i:ℤ)-1-t.val ∈ T)

lemma collision (T : Set ℤ) (M : ℕ) :
    ∃ i P : ℕ, 0 < P ∧ i+P ≤ 2^M ∧ state T M i = state T M (i+P) := by
  obtain ⟨x,y,hxy,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (2^M+1) => state T M k) (by simp)
  change state T M x = state T M y at he
  have h : ∀ u v : Fin (2^M+1), u.val < v.val → state T M u = state T M v →
      ∃ i P : ℕ, 0 < P ∧ i+P ≤ 2^M ∧ state T M i = state T M (i+P) := by
    intro u v huv h'
    exact ⟨u,v.val-u.val,by omega,by omega,by rwa [Nat.add_sub_of_le huv.le]⟩
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact h x y hlt he
  exact h y x hgt he.symm

def norm (i P : ℕ) (x : ℤ) : ℤ :=
  i+(((x-i : ℤ) : ZMod P).val : ℤ)

variable {i P M : ℕ} {T : Set ℤ}

lemma norm_bounds [NeZero P] (x : ℤ) : i ≤ norm i P x ∧ norm i P x < (i:ℤ)+P := by
  have := ZMod.val_lt ((x-i : ℤ) : ZMod P)
  unfold norm
  omega

lemma norm_cast [NeZero P] (x : ℤ) : (norm i P x : ZMod P) = x := by
  unfold norm
  push_cast
  rw [ZMod.natCast_zmod_val]
  ring

lemma norm_period (i P : ℕ) (x : ℤ) : norm i P (x+P) = norm i P x := by
  simp [norm]

lemma agrees [NeZero P] (he : state T M i = state T M (i+P))
    (x : ℤ) (hl : (i:ℤ)-M ≤ x) (hu : x < (i:ℤ)+P) : norm i P x ∈ T ↔ x ∈ T := by
  by_cases hx : (i:ℤ) ≤ x
  · have hh : norm i P x = x := by
      rw [norm,ZMod.val_intCast,Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    rw [hh]
  let t : Fin M := ⟨((i:ℤ)-1-x).toNat,by omega⟩
  have ht := congrFun he t
  have h₁ : (i:ℤ)-1-t.val = x := by unfold t; dsimp; omega
  have h₂ : ((i+P:ℕ):ℤ)-1-t.val = x+P := by omega
  simp only [state,h₁,h₂,decide_eq_decide] at ht
  have h := agrees he (x+P) (by omega) (by omega)
  rw [norm_period] at h
  exact h.trans ht.symm
termination_by ((i:ℤ)-x).toNat
decreasing_by
  have : 0 < P := Nat.pos_of_ne_zero (NeZero.ne _)
  omega

lemma transfer [NeZero P] (he : state T M i = state T M (i+P))
    (x : ℤ) {j : ℕ} (hj : j ≤ M) : norm i P (x-j) ∈ T ↔ norm i P x - j ∈ T := by
  obtain ⟨hl,hu⟩ := norm_bounds (i:=i) (P:=P) x
  have hh : norm i P (x-j) = norm i P (norm i P x - j) := by
    have eq : ((norm i P x - j - i : ℤ) : ZMod P) = ((x-j-i : ℤ) : ZMod P) := by
      push_cast
      rw [norm_cast]
    unfold norm at eq ⊢
    rw [eq]
  rw [hh]
  exact agrees he _ (by omega) (by omega)

lemma repeat_window {A : Finset ℕ} (hp : packing A T)
    (ht : ∀ z ∈ range (2^(A.sup id)), hit A T z) :
    ∃ (U : Set ℤ) (P : ℕ), packing A U ∧ (∀ x, hit A U x) ∧
      0 < P ∧ P ≤ 2^(A.sup id) ∧ repeats U P := by
  obtain ⟨i,P,hP,hb,he⟩ := collision T (A.sup id)
  let : NeZero P := ⟨hP.ne'⟩
  let U : Set ℤ := {x | norm i P x ∈ T}
  have h (x : ℤ) (j : ℕ) (hj : j ∈ A) :
      x-j ∈ U ↔ norm i P x - j ∈ T := transfer he x (le_sup (f:=id) hj)
  refine ⟨U,P,?_,?_,hP,by omega,?_⟩
  · exact fun x j hj k hk hj' hk' => hp _ _ hj _ hk ((h x j hj).mp hj') ((h x k hk).mp hk')
  · intro x
    obtain ⟨hl,hu⟩ := norm_bounds (i:=i) (P:=P) x
    have hx := ht (norm i P x).toNat (mem_range.mpr (by omega))
    rw [Int.toNat_of_nonneg (by omega)] at hx
    obtain ⟨j,hj,hj'⟩ := hx
    exact ⟨j,hj,(h x j hj).mpr hj'⟩
  intro x
  exact iff_of_eq (congrArg (· ∈ T) (norm_period i P x))

end Cycle

/-- Companion Lemma 24 `lem:tilePeriod`.
Newman's integer tiling period bound follows by repeating a finite state. -/
theorem tilePeriod (A : Finset ℕ) :
    tiles A ↔ ∃ (T : Set ℤ) (P : ℕ), packing A T ∧ (∀ x, hit A T x) ∧
      0 < P ∧ P ≤ 2^(A.sup id) ∧ repeats T P := by
  constructor
  · rintro ⟨T,hp,ht⟩
    exact Cycle.repeat_window hp (fun _ _ => ht _)
  rintro ⟨T,P,hp,ht,_⟩
  exact ⟨T,hp,ht⟩

end Axis

end FiberBound
