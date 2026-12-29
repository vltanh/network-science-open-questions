module

public import EdgeOrders.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

namespace Circle

def neighbours {V : Type} [Fintype V] (R : V → V → Prop) (u : V) : Finset V :=
  univ.filter (R u)

/-- A colouring without surviving edges between unlike colours is constant. -/
def solid {V : Type} (R : V → V → Prop) (d : ℕ) : Prop :=
  ∀ S : Finset V, S.card < d → ∀ f : V → Bool,
    (∀ u, u ∉ S → ∀ v, v ∉ S → R u v → f u = f v) →
    ∀ u, u ∉ S → ∀ v, v ∉ S → f u = f v

variable {m d : ℕ}

def step (d : ℕ) (u : Fin m) : Prop :=
  u.val ≠ 0 ∧ (u.val ≤ d/2 ∨ m-d/2 ≤ u.val ∨ d%2=1 ∧ 2*u.val=m)

def relation (d : ℕ) (u v : Fin m) : Prop := step d (v-u)

variable [NeZero m]

theorem loopless (d : ℕ) (u : Fin m) : ¬ relation d u u := by simp [relation,step]

theorem symmetric (d : ℕ) (u v : Fin m) (h : relation d u v) : relation d v u := by
  have hn : v-u ≠ 0 := fun he => h.1 (congrArg Fin.val he)
  unfold relation step at *
  rw [← neg_sub,Fin.val_neg,ite_eq_right hn]
  have := (v-u).isLt
  omega

omit [NeZero m] in
theorem forward (d : ℕ) {a b : Fin m} (h : a.val < b.val)
    (hr : b.val-a.val ≤ d/2 ∨ m-d/2 ≤ b.val-a.val ∨ d%2=1 ∧ 2*(b.val-a.val)=m) :
    relation d a b := by
  unfold relation step
  rw [Fin.sub_val_of_le (Fin.le_def.mpr h.le)]
  exact ⟨by omega,hr⟩

theorem ring_degree (hd : 2 ≤ d) (hm : d < m) (hp : d%2=1 → m%2=0) (u : Fin m) :
    (neighbours (relation d) u).card = d := by
  let L : Finset (Fin m) := Icc ⟨1,by omega⟩ ⟨d/2,by omega⟩
  let R : Finset (Fin m) := Icc ⟨m-d/2, by omega⟩ ⟨m-1,by omega⟩
  let T : Finset (Fin m) := if d%2=1 then {⟨m/2,by omega⟩} else ∅
  have hL (v : Fin m) : v ∈ L ↔ 1 ≤ v.val ∧ v.val ≤ d/2 := by
    simp [L,Fin.le_def]
  have hR (v : Fin m) : v ∈ R ↔ m-d/2 ≤ v.val := by
    simp only [R,mem_Icc,Fin.le_def]
    omega
  have hT (v : Fin m) : v ∈ T ↔ d%2=1 ∧ 2*v.val=m := by
    unfold T
    split
    · simp only [mem_singleton,Fin.ext_iff]
      omega
    rename_i hn
    simp [hn]
  have hh : Disjoint L R := disjoint_left.mpr fun v hl hr => by
    have := hL v |>.mp hl
    have := hR v |>.mp hr
    omega
  have ht : Disjoint (L ∪ R) T := by
    refine disjoint_left.mpr fun v hs hv => ?_
    rw [mem_union,hL,hR] at hs
    rw [hT] at hv
    omega
  have hs : univ.filter (step (m:=m) d) = L ∪ R ∪ T := by
    ext v
    simp only [mem_filter,mem_univ,true_and,step,mem_union,hL,hR,hT]
    omega
  have hdeg : (neighbours (relation d) u).card = (univ.filter (step (m:=m) d)).card := by
    refine card_bij' (fun a _ => a-u) (fun b _ => b+u) (fun a ha => ?_)
      (fun b hb => ?_) (by simp) (by simp)
    · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩
    simpa [neighbours,relation] using hb
  rw [hdeg,hs,card_union_of_disjoint ht,card_union_of_disjoint hh]
  simp only [L,R,T,Fin.card_Icc]
  split <;> simp only [card_singleton,card_empty] <;> omega

end Circle

end EdgeOrders
