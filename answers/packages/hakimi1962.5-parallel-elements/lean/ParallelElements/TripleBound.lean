module

public import ParallelElements.Layers

public section

namespace ParallelElements

open Finset
variable {V : Type*} [DecidableEq V] {d : V → ℕ} {S A B : Finset V}
  {g f : Net V} {x y : V} {b p k m : ℕ}

/-- Subtract a bundle of size two or three, without creating a degree one. -/
private def Step (d : V → ℕ) (A : Finset V) (m : ℕ) : Prop :=
  ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ∃ t : ℕ, 2 ≤ t ∧ t ≤ d x ∧ t ≤ d y ∧
    d x - t ≠ 1 ∧ d y - t ≠ 1 ∧ ∀ z ∈ A, z ≠ x → z ≠ y → d z + t ≤ m

private theorem high_pair (size : 4 ≤ A.card) (sum : ∑ v ∈ A, d v = 2*m)
    (low : ∀ v ∈ A, 2 ≤ d v) (two : 2 ≤ (A.filter (fun v ↦ d v ≠ 3)).card) :
    Step d A m := by
  let T := A.filter fun v ↦ d v ≠ 3
  change 2 ≤ T.card at two
  obtain ⟨x,hx,l⟩ := T.exists_max_image d (card_pos.mp (by omega))
  obtain ⟨y,hy,r⟩ := (T.erase x).exists_max_image d (card_pos.mp (by
    rw [card_erase_of_mem hx]
    omega))
  obtain ⟨a,nx⟩ := mem_filter.mp hx
  obtain ⟨ne,hyt⟩ := mem_erase.mp hy
  obtain ⟨b,ny⟩ := mem_filter.mp hyt
  have u := low x a
  have v := low y b
  refine ⟨x,a,y,b,Ne.symm ne,2,le_rfl,u,v,by omega,by omega,?_⟩
  intro z hz zx zy
  by_cases e : d z = 3
  · have many : 2*(A.erase z).card ≤ ∑ w ∈ A.erase z, d w := by
      simpa [mul_comm] using sum_le_sum (s := A.erase z)
        (fun w hw ↦ low w (mem_of_mem_erase hw))
    have := card_erase_of_mem hz
    have := sum_erase_add A d hz
    omega
  have mz : z ∈ T := mem_filter.mpr ⟨hz,e⟩
  have t := l z mz
  have t' := r z (mem_erase.mpr ⟨zx,mz⟩)
  have more : 2*A.card ≤ ∑ w ∈ A, d w := by simpa [mul_comm] using sum_le_sum low
  have yn := mem_erase.mpr ⟨ne,b⟩
  have := sum_erase_add A d a
  have := sum_erase_add (A.erase x) d yn
  have := single_le_sum (f := d) (fun _ _ ↦ Nat.zero_le _)
    (mem_erase.mpr ⟨zy,mem_erase.mpr ⟨zx,hz⟩⟩)
  omega

private theorem many_threes (size : 4 ≤ A.card) (sum : ∑ v ∈ A, d v = 2*m)
    (low : ∀ v ∈ A, 2 ≤ d v) (few : (A.filter (fun v ↦ d v ≠ 3)).card < 2) :
    Step d A m := by
  have one : ∃ x ∈ A, ∀ v ∈ A.erase x, d v = 3 := by
    by_cases ex : ∃ x ∈ A, d x ≠ 3
    · obtain ⟨x,hx,nx⟩ := ex
      refine ⟨x,hx,?_⟩
      intro v hv
      obtain ⟨ne,ht⟩ := mem_erase.mp hv
      by_contra e
      have members : ({v,x} : Finset V) ⊆ A.filter (fun v ↦ d v ≠ 3) := by
        intro z hz
        rcases mem_insert.mp hz with rfl | h
        · exact mem_filter.mpr ⟨ht,e⟩
        · obtain rfl := mem_singleton.mp h
          exact mem_filter.mpr ⟨hx,nx⟩
      have := card_le_card members
      rw [card_pair ne] at this
      omega
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < A.card)
    push Not at ex
    exact ⟨x,hx,fun v hv ↦ ex v (mem_of_mem_erase hv)⟩
  obtain ⟨x,hx,t⟩ := one
  have a := sum_erase_add A d hx
  rw [sum_const_nat t,card_erase_of_mem hx] at a
  have u := low x hx
  have nz : 2 ≤ (A.erase x).card := by rw [card_erase_of_mem hx]; omega
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (A.erase x).card by omega)
  have e := t y hy
  by_cases big : 5 ≤ d x
  · refine ⟨x,hx,y,mem_of_mem_erase hy,Ne.symm (mem_erase.mp hy).1,3,by omega,
      by omega,by omega,by omega,by omega,?_⟩
    intro z hz zx _
    rw [t z (mem_erase.mpr ⟨zx,hz⟩)]
    omega
  obtain ⟨z,hz,ne⟩ := exists_mem_ne nz y
  have g := t z hz
  refine ⟨y,mem_of_mem_erase hy,z,mem_of_mem_erase hz,Ne.symm ne,3,by omega,
    by omega,by omega,by omega,by omega,?_⟩
  intro v hv _ _
  by_cases q : v = x
  · subst v
    omega
  rw [t v (mem_erase.mpr ⟨q,hv⟩)]
  omega

private theorem small_support (h : Realizes d S g)
    (small : (S.filter fun v ↦ 0 < d v).card ≤ 3) :
    singles S g ≤ 2*3 := by
  let A := S.filter fun v ↦ 0 < d v
  let u := fun x y ↦ if g x y = 1 then 1 else (0 : ℕ)
  have absent (x) (hx : x ∈ S) (nx : x ∉ A) (y) (hy : y ∈ S) : g x y = 0 := by
    have z : ¬0 < d x := fun a ↦ nx (mem_filter.mpr ⟨hx,a⟩)
    have t := single_le_sum (s := S) (f := g x) (fun _ _ ↦ Nat.zero_le _) hy
    rw [h.2 _ hx] at t
    omega
  have eq : singles S g = ∑ x ∈ A, ∑ y ∈ A.erase x, u x y := by
    unfold singles mass
    rw [← sum_subset (show A ⊆ S from filter_subset _ _) (by
      intro x hx nx
      exact sum_eq_zero fun y hy ↦ by simp [absent x hx nx y hy])]
    refine sum_congr rfl fun x hx ↦ ?_
    have sx := (mem_filter.mp hx).1
    symm
    refine sum_subset ((erase_subset x A).trans (filter_subset _ _)) ?_
    intro y hy nb
    by_cases e : y = x
    · subst y
      simp [u,(h.1 x sx).1]
    · have n : y ∉ A := fun a ↦ nb (mem_erase.mpr ⟨e,a⟩)
      simp [u,(h.1 x sx).2 y hy,absent y hy n x sx]
  rw [eq]
  have bd (x) (hx : x ∈ A) : (∑ y ∈ A.erase x, u x y) ≤ 2 := by
    have t := sum_le_card_nsmul (A.erase x) (fun y ↦ u x y) 1 (by intro z _; simp [u]; split <;> omega)
    rw [card_erase_of_mem hx] at t
    simp at t
    change A.card ≤ 3 at small
    omega
  have t := sum_le_sum bd
  simp at t
  change A.card ≤ 3 at small
  omega


theorem no_leaves (h : Layer d S m) (lo : ∀ x ∈ S, d x ≠ 1) : FewSingles d S 3 := by
  induction m using Nat.strong_induction_on generalizing d with
  | ind m ih =>
    let A := S.filter fun v ↦ 0 < d v
    by_cases small : A.card ≤ 3
    · obtain ⟨g,r⟩ := h.realizable
      exact ⟨g,r,small_support r small⟩
    have sub : A ⊆ S := filter_subset _ _
    have out (v) (hv : v ∈ S) (nv : v ∉ A) : d v = 0 := by
      by_contra nz
      exact nv (mem_filter.mpr ⟨hv,by omega⟩)
    have sum : ∑ v ∈ A, d v = 2*m := (sum_subset sub out).trans h.1
    have low (v) (hv : v ∈ A) : 2 ≤ d v := by
      have e : 0 < d v := (mem_filter.mp hv).2
      have := lo _ (sub hv)
      omega
    have step : Step d A m := by
      by_cases n : 2 ≤ (A.filter (fun v ↦ d v ≠ 3)).card
      · exact high_pair (by omega) sum low n
      · exact many_threes (by omega) sum low (by omega)
    obtain ⟨x,hx,y,hy,ne,t,big,l,r,nx,ny,other⟩ := step
    have high := h.2 _ (sub hx)
    obtain ⟨reduced,eq⟩ := h.reduce (sub hx) (sub hy) ne l r (by
      intro z hz zx zy
      by_cases v : z ∈ A
      · exact other z v zx zy
      · rw [out z hz v]
        omega)
    refine (ih (m-t) (by omega) reduced ?_).extend (sub hx) (sub hy) ne big eq
    intro z hz
    unfold trim
    by_cases a : x = z
    · subst z
      simpa [Ne.symm ne] using nx
    by_cases b : y = z
    · subst z
      simpa [ne] using ny
    simpa [a,b] using lo z hz

end ParallelElements
