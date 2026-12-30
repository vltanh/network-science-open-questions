module

public import GlobalFlow.Split

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace GlobalFlow

variable {V : Type}

/-- `thm:combine`. The pivot transfer combines child routings with all capacities and divergences. -/
theorem combine (R : V → V → Prop) (c : V → V → ℤ) (b : V → ℤ)
    (U A : Finset V) (u v : V) (M : ℤ) (f g : V → V → ℤ)
    (pos : ∀ x y, 0 ≤ c x y) (ok : good R c b U M) (opt : pivot R c b U A u v)
    (lf : routes R c (left c b (U \ A) u (slack c b U A)) A M f)
    (rg : routes R c (right c b A v (slack c b U A)) (U \ A) M g) :
    routes R c b U M (splice c f g A u v (slack c b U A)) := by
  obtain ⟨a,ua,vb,vu,_⟩ := opt
  have ra := ok.2 _ a
  have m := ra.1.trans ra.2
  constructor
  · intro x hx y hy
    by_cases xa : x ∈ A
    · by_cases ya : y ∈ A
      · simpa [splice,xa,ya] using lf.1 x xa y ya
      · have no : ¬R x y := fun h => ya (a.2 x xa y hy h)
        simp [splice,xa,ya,no,pos]
    · by_cases ya : y ∈ A
      · by_cases slot : x = v ∧ y = u
        · obtain ⟨rfl,rfl⟩ := slot
          simpa [splice,xa,ya,vu] using ra
        · simp [splice,xa,ya,slot]
          split <;> [exact m; exact pos _ _]
      · simpa [splice,xa,ya] using rg.1 x (mem_sdiff.mpr ⟨hx,xa⟩) y (mem_sdiff.mpr ⟨hy,ya⟩)
  intro x hx
  let r := slack c b U A
  let h := splice c f g A u v r
  let p y := h x y - h y x
  have all := sum_sdiff (f := p) a.1
  change ∑ y ∈ U, p y = b x
  rw [← all]
  by_cases xa : x ∈ A
  · have fa : ∑ y ∈ A, p y = left c b (U \ A) u r x := by
      apply Eq.trans _ (lf.2 _ xa)
      exact sum_congr rfl fun y ya => by simp [p,h,splice,xa,ya]
    have gb : ∑ y ∈ U \ A, p y = (∑ y ∈ U \ A, c x y) - port u r x := by
      have e : ∑ y ∈ U \ A, p y =
          ∑ y ∈ U \ A, (c x y - if y = v then port u r x else 0) := by
        apply sum_congr rfl
        intro y hy
        simp [p,h,splice,xa,(mem_sdiff.mp hy).2,port,ite_and]
      rw [e,sum_sub_distrib,sum_ite_eq',ite_eq_left vb]
    rw [gb,fa]
    unfold left
    ring
  · have gb : ∑ y ∈ U \ A, p y = right c b A v r x := by
      apply Eq.trans _ (rg.2 _ (mem_sdiff.mpr ⟨hx,xa⟩))
      exact sum_congr rfl fun y hy => by simp [p,h,splice,xa,(mem_sdiff.mp hy).2]
    have fa : ∑ y ∈ A, p y = port v r x - ∑ y ∈ A, c y x := by
      have e : ∑ y ∈ A, p y =
          ∑ y ∈ A, ((if y = u then port v r x else 0) - c y x) := by
        apply sum_congr rfl
        intro y hy
        simp [p,h,splice,xa,hy,port,ite_and]
        by_cases hv : x = v <;> simp [hv]
      rw [e,sum_sub_distrib,sum_ite_eq',ite_eq_left ua]
    rw [gb,fa]
    unfold right
    ring

end GlobalFlow
