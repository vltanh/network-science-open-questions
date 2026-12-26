module

public import ParallelElements.Leaf

public section

namespace ParallelElements

open Finset
variable {V : Type*} [DecidableEq V] {d : V → ℕ} {S A B : Finset V}
  {g f : Net V} {x y : V} {b p k m : ℕ}

private def reserved (g : Net V) (x y : V) : Bool := decide (2 ≤ g x y)

private def active (S : Finset V) (g : Net V) : ℕ :=
  mass S (fun x y ↦ if 2 ≤ g x y then 1 else 0)

variable {r s : Net V}

omit [DecidableEq V] in
private theorem step (x0 : x ∈ S) (y0 : y ∈ S) (a : 0 < r x y) (g : Net V) :
    ∃ (k : ℕ) (u : V), u ∈ S ∧ ∃ v ∈ S, 0 < r u v ∧
      g u v - k*r u v < r u v ∧ (∀ i ∈ S, ∀ j ∈ S, k*r i j ≤ g i j) := by
  let T := (S ×ˢ S).filter fun e ↦ 0 < r e.1 e.2
  let h := fun e : V × V ↦ g e.1 e.2 / r e.1 e.2
  have n : T.Nonempty := ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨x0,y0⟩,a⟩⟩
  obtain ⟨⟨u,v⟩,ht,minimal⟩ := T.exists_min_image h n
  obtain ⟨q,p⟩ := mem_filter.mp ht
  change 0 < r u v at p
  obtain ⟨hu,hv⟩ := mem_product.mp q
  refine ⟨g u v/r u v,u,hu,v,hv,p,?_,?_⟩
  · have z := Nat.mod_add_div (g u v) (r u v)
    have l := Nat.mod_lt (g u v) p
    rw [Nat.mul_comm]
    omega
  · intro i hi j hj
    by_cases z : 0 < r i j
    · exact (Nat.le_div_iff_mul_le z).mp
        (minimal (i,j) (mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,z⟩))
    · simp [show r i j = 0 by omega]

omit [DecidableEq V] in
private theorem trade (a : Realizes d S g) (hr : Legal S r) (hs : Legal S s)
    (eq : ∀ i ∈ S, (∑ j ∈ S, r i j) = ∑ j ∈ S, s i j)
    (cap : ∀ i ∈ S, ∀ j ∈ S, k*r i j ≤ g i j) :
    Realizes d S (fun i j ↦ g i j - k*r i j + k*s i j) := by
  let f := fun i j ↦ g i j - k*r i j + k*s i j
  constructor
  · intro i hi
    obtain ⟨g0,gs⟩ := a.1 i hi
    obtain ⟨r0,rs⟩ := hr i hi
    obtain ⟨s0,ss⟩ := hs i hi
    exact ⟨by simp [g0,r0,s0],fun j hj ↦ by simp [gs j hj,rs j hj,ss j hj]⟩
  · intro i hi
    have u : ∀ j ∈ S, f i j + k*r i j = g i j + k*s i j := by
      intro j hj
      unfold f
      have := cap i hi j hj
      omega
    have h := sum_congr (s₁ := S) rfl u
    simp only [f,sum_add_distrib,← mul_sum,eq i hi,a.2 i hi] at h ⊢
    exact Nat.add_right_cancel h

omit [DecidableEq V] in
private theorem fewer (keep : ∀ i ∈ S, ∀ j ∈ S, g i j ≤ 1 → f i j = g i j)
    (hx : x ∈ S) (hy : y ∈ S) (big : 2 ≤ g x y) (small : f x y ≤ 1) :
    singles S g ≤ singles S f ∧ active S f < active S g := by
  constructor
  · apply mass_mono
    intro i hi j hj
    have t := keep i hi j hj
    split_ifs <;> omega
  · have weak (i) (hi : i ∈ S) (j) (hj : j ∈ S) :
        (if 2 ≤ f i j then 1 else 0) ≤ (if 2 ≤ g i j then (1 : ℕ) else 0) := by
      have t := keep i hi j hj
      split_ifs <;> omega
    refine sum_lt_sum (fun i hi ↦ sum_le_sum (weak i hi)) ?_
    exact ⟨x,hx,sum_lt_sum (weak x hx) ⟨y,hy,by simp [big,show ¬2 ≤ f x y by omega]⟩⟩


omit [DecidableEq V] in
private theorem minimal (a : Realizes d S g) (b : parallels S g ≤ 2*k)
    (least : ∀ f, Realizes d S f → parallels S f ≤ 2*k → active S g ≤ active S f) :
    Rigid S (reserved g) := by
  intro r s hr hs eq mask x hx y hy
  by_contra nz
  obtain ⟨m,u,hu,v,hv,p,bound,cap⟩ := step hx hy (Nat.pos_of_ne_zero nz) g
  let f := fun i j ↦ g i j - m*r i j + m*s i j
  have h : Realizes d S f := trade a hr hs eq cap
  have keep (i) (hi : i ∈ S) (j) (hj : j ∈ S) (small : g i j ≤ 1) : f i j = g i j := by
    obtain ⟨l,t⟩ := (mask i hi j hj).2.2.2 (by simp [reserved]; omega)
    simp [f,l,t]
  obtain ⟨ru,_,dis,q⟩ := mask u hu v hv
  have big : 2 ≤ g u v := by
    by_contra low
    have := (q (by simp [reserved,low])).1
    omega
  have small : f u v ≤ 1 := by
    have z : s u v = 0 := dis.resolve_left p.ne'
    simp only [f,z,mul_zero,add_zero]
    omega
  obtain ⟨more,lt⟩ := fewer keep hu hv big small
  have a' := counts h
  have b' := counts a
  exact lt.not_ge (least f h (by omega))

omit [DecidableEq V] in
theorem minimum_test :
    FewParallels d S k ↔ ∃ (H : V → V → Bool) (g : Net V),
      Mask S H ∧ Rigid S H ∧ Realizes d S g ∧
      (∀ x ∈ S, ∀ y ∈ S, H x y = false → g x y ≤ 1) ∧
      mass S (fun x y ↦ if H x y then g x y else 0) ≤ 2*k := by
  classical
  constructor
  · rintro ⟨g,a,c⟩
    have ex : ∃ m, ∃ f, Realizes d S f ∧ parallels S f ≤ 2*k ∧ active S f = m :=
      ⟨_,g,a,c,rfl⟩
    obtain ⟨f,r,p,e⟩ := Nat.find_spec ex
    refine ⟨reserved f,f,?_,minimal r p ?_,r,?_,?_⟩
    · intro x hx
      obtain ⟨t,v⟩ := r.1 x hx
      exact ⟨by simp [reserved,t],fun y hy ↦ by simp [reserved,v y hy]⟩
    · intro h w t
      rw [e]
      exact Nat.find_min' ex ⟨h,w,t,rfl⟩
    · intro x _ y _ h
      simp [reserved] at h
      omega
    · simpa [reserved,parallels] using p
  · rintro ⟨H,g,_,_,r,cap,t⟩
    refine ⟨g,r,le_trans (mass_mono ?_) t⟩
    intro x hx y hy
    have := cap x hx y hy
    cases q : H x y
    · simp [q] at this ⊢
      omega
    · simp
      split <;> omega

end ParallelElements
