module

public import ParallelElements.Sparse

public section

namespace ParallelElements

open Finset
variable {T L C : Finset ℕ} {m q : ℕ} {g : Net ℕ} {x y : ℕ}

private def changed (T : Finset ℕ) (g : Net ℕ) (x : ℕ) :=
  T.filter fun y ↦ x ≠ y ∧ g x y ≠ 1

private def bumped (T : Finset ℕ) (x : ℕ) := T.card-1+x

private theorem row (h : Realizes (bumped T) T g) (hx : x ∈ T) :
    (∑ y ∈ T, if g x y = 1 then 1 else 0) + (changed T g x).card = T.card - 1 ∧
      (∑ y ∈ changed T g x, g x y) = x + (changed T g x).card := by
  have zero := (h.1 x hx).1
  have a (y) (_ : y ∈ T) :
      (if g x y = 1 then 1 else 0) + (if x ≠ y ∧ g x y ≠ 1 then 1 else 0) +
        (if x = y then 1 else 0) = (1 : ℕ) := by
    by_cases e : x = y
    · subst y
      simp [zero]
    · split_ifs <;> omega
  have s := sum_congr (s₁ := T) rfl a
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq,ite_eq_left hx] at s
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one] at s
  have b (y) (_ : y ∈ T) :
      (if g x y = 1 then 1 else 0) + (if x ≠ y ∧ g x y ≠ 1 then g x y else 0) =
      g x y := by
    by_cases e : x = y
    · subst y
      simp [zero]
    · split_ifs <;> omega
  have t := sum_congr (s₁ := T) rfl b
  rw [sum_add_distrib,h.2 x hx] at t
  unfold bumped at t
  unfold changed
  rw [card_filter,sum_filter]
  omega

private theorem total (h : Realizes (bumped T) T g) (sum : (∑ x ∈ T, x) = 2*m) :
    parallels T g = 2*m + ∑ x ∈ T, (changed T g x).card := by
  have s := counts h
  have t := sum_congr (s₁ := T) rfl (fun x hx ↦ (row h hx).1)
  rw [sum_add_distrib] at t
  unfold bumped singles mass at s
  rw [sum_add_distrib,sum] at s
  simp only at s
  omega

private def fiber (L : Finset ℕ) (f : ℕ → ℕ) (z : ℕ) := L.filter fun x ↦ f x = z

private theorem fiber_sum {f : ℕ → ℕ} (sub : ∀ x ∈ L, f x ∈ C) :
    (∑ z ∈ C, (fiber L f z).card) = L.card := by
  unfold fiber
  simp only [card_filter]
  rw [sum_comm]
  have e (x) (hx : x ∈ L) : (∑ z ∈ C, if f x = z then (1 : ℕ) else 0) = 1 := by
    simp [sub x hx]
  rw [sum_const_nat e,mul_one]

private theorem tight {a b : ℕ → ℕ} (le : ∀ x ∈ C, a x ≤ b x)
    (e : (∑ x ∈ C, a x) = ∑ x ∈ C, b x) (x) (hx : x ∈ C) : a x = b x := by
  by_contra n
  exact (sum_lt_sum le ⟨x,hx,lt_of_le_of_ne (le x hx) n⟩).ne e


private theorem forced (pos : ∀ x ∈ T, 0 < x) (size : T.card = 3*q)
    (sum : (∑ x ∈ T, x) = 2*m) (few : FewParallels (bumped T) T (m+2*q)) :
    Paired T q := by
  obtain ⟨g,h,budget⟩ := few
  rw [total h sum] at budget
  let L := T.filter fun x ↦ (changed T g x).card = 1
  let C := T \ L
  have sub : L ⊆ T := filter_subset _ _
  have rest : C ⊆ T := sdiff_subset
  have dis : Disjoint L C := disjoint_left.mpr fun _ hx hy ↦ (mem_sdiff.mp hy).2 hx
  have part : T = L ∪ C := (union_sdiff_of_subset sub).symm
  have leaf (x) (hx : x ∈ L) : (changed T g x).card = 1 := (mem_filter.mp hx).2
  have two (z) (hz : z ∈ C) : 2 ≤ (changed T g z).card := by
    have n : (changed T g z).card ≠ 1 := fun e ↦
      (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨rest hz,e⟩)
    by_contra a
    have e := card_eq_zero.mp (show (changed T g z).card = 0 by omega)
    have t := (row h (rest hz)).2
    rw [e,sum_empty,card_empty] at t
    have := pos _ (rest hz)
    omega
  have find (x) : ∃ y, x ∈ L → changed T g x = {y} := by
    by_cases hx : x ∈ L
    · obtain ⟨y,e⟩ := card_eq_one.mp (leaf x hx)
      exact ⟨y,fun _ ↦ e⟩
    · exact ⟨0,by simp [hx]⟩
  choose f hf using find
  have adj (x) (hx : x ∈ L) : f x ∈ T ∧ x ∈ changed T g (f x) ∧ g x (f x) = x+1 := by
    have a : f x ∈ changed T g x := by simp [hf x hx]
    obtain ⟨ft,ne,n⟩ := mem_filter.mp a
    have e := (row h (sub hx)).2
    rw [hf _ hx,sum_singleton,card_singleton] at e
    exact ⟨ft,mem_filter.mpr ⟨sub hx,Ne.symm ne,by rwa [(h.1 _ ft).2 _ (sub hx)]⟩,e⟩
  have into (x) (hx : x ∈ L) : f x ∈ C := by
    obtain ⟨ft,a,e⟩ := adj x hx
    refine mem_sdiff.mpr ⟨ft,?_⟩
    intro b
    have n := (mem_filter.mp a).2.1
    rw [hf _ b] at a
    have fx := mem_singleton.mp a
    have t := (adj _ b).2.2
    rw [← fx,(h.1 _ ft).2 _ (sub hx)] at t
    omega
  have included (z) : fiber L f z ⊆ changed T g z := by
    intro x hx
    obtain ⟨a,rfl⟩ := mem_filter.mp hx
    exact (adj x a).2.1
  have totalL := fiber_sum into
  have lo : 2*C.card ≤ ∑ z ∈ C, (changed T g z).card := by
    simpa [mul_comm] using sum_le_sum two
  have cap (z) (_ : z ∈ C) : (fiber L f z).card ≤ (changed T g z).card :=
    card_le_card (included z)
  have totalC := sum_le_sum cap
  have a : T.card = L.card + C.card := by rw [← card_union_of_disjoint dis,← part]
  have e : (∑ x ∈ T, (changed T g x).card) =
      L.card + ∑ z ∈ C, (changed T g z).card := by
    have u := sum_union (f := fun x ↦ (changed T g x).card) dis
    rw [← part,sum_const_nat leaf,mul_one] at u
    exact u
  have c : C.card = q := by omega
  have tight1 := tight two (by rw [sum_const,Nat.nsmul_eq_mul]; omega)
  have tight2 := tight cap (by omega)
  refine ⟨L,C,part,dis,c,f,into,?_⟩
  intro z hz
  have eq := eq_of_subset_of_card_le (included z) (tight2 z hz).ge
  refine ⟨(tight2 z hz).trans (tight1 z hz).symm,?_⟩
  have s := (row h (rest hz)).2
  rw [← eq] at s
  have u (x) (hx : x ∈ fiber L f z) : g z x = x+1 := by
    obtain ⟨a,rfl⟩ := mem_filter.mp hx
    rw [(h.1 _ (adj x a).1).2 _ (sub a)]
    exact (adj x a).2.2
  rw [sum_congr rfl u,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,mul_one] at s
  exact Nat.add_right_cancel s


private theorem witness (size : T.card = 3*q)
    (sum : (∑ x ∈ T, x) = 2*m) (grp : Paired T q) :
    FewParallels (bumped T) T (m+2*q) := by
  obtain ⟨L,C,part,dis,count,f,into,test⟩ := grp
  have sub : L ⊆ T := by rw [part]; exact subset_union_left
  have fc (x) (hx : x ∈ L) : f x ∈ T := by rw [part]; exact mem_union_right _ (into x hx)
  have no (x) (hx : x ∈ L) : x ≠ f x :=
    fun e ↦ disjoint_left.mp dis hx (e.symm ▸ into x hx)
  let r (x y : ℕ) := if x ∈ L ∧ f x = y then x else 0
  let a (x y : ℕ) := if x ∈ L ∧ f x = y then 1 else 0
  let base (x y : ℕ) := if x = y then 0 else 1
  let u (x y : ℕ) := r x y + r y x
  let G (x y : ℕ) := base x y + u x y
  have rr (x) (hx : x ∈ T) : (∑ y ∈ T, u x y) = x := by
    simp only [u,sum_add_distrib]
    have col : (∑ y ∈ T, r y x) = ∑ y ∈ fiber L f x, y := by
      unfold r fiber
      have e : T.filter (fun y ↦ y ∈ L ∧ f y = x) = L.filter (fun y ↦ f y = x) := by
        ext y
        by_cases h : y ∈ L
        · simp [sub h,h]
        · simp [h]
      rw [← sum_filter,e]
    rw [col]
    rw [part] at hx
    rcases mem_union.mp hx with h|h
    · have empty : fiber L f x = ∅ := by
        ext y
        simp only [fiber,mem_filter,notMem_empty,iff_false]
        rintro ⟨hy,rfl⟩
        exact disjoint_left.mp dis h (into y hy)
      simp [r,h,fc _ h,empty]
    · have z : x ∉ L := disjoint_right.mp dis h
      have m : (∑ y ∈ fiber L f x, y) = x := (test x h).2
      simp [r,z,m]
  have h : Realizes (bumped T) T G := by
    constructor
    · intro x hx
      have ne : ¬(x ∈ L ∧ f x = x) := fun e ↦ no x e.1 e.2.symm
      refine ⟨by simp [G,u,r,base,ne],?_⟩
      intro y hy
      by_cases q : x = y
      · subst y
        rfl
      simp [G,base,q,Ne.symm q,u,add_comm]
    · intro x hx
      unfold G bumped
      rw [sum_add_distrib,rr x hx]
      have t : (∑ y ∈ T, base x y) = T.card-1 := by
        rw [← sum_erase_add T _ hx]
        have e (y) (hy : y ∈ T.erase x) : base x y = 1 := by
          simp [base,Ne.symm (mem_erase.mp hy).1]
        rw [sum_const_nat e,card_erase_of_mem hx]
        simp [base]
      rw [t]
  have ma : mass T a = L.card := by
    have eq (x) (_ : x ∈ T) : (∑ y ∈ T, a x y) = if x ∈ L then 1 else 0 := by
      by_cases hx : x ∈ L
      · simp [a,hx,fc _ hx]
      · simp [a,hx]
    unfold mass
    rw [sum_congr rfl eq,← sum_filter]
    have e : T.filter (fun v ↦ v ∈ L) = L := by
      ext v
      by_cases hv : v ∈ L
      · simp [sub hv,hv]
      · simp [hv]
    simp [e]
  have mu : mass T u = 2*m := (sum_congr rfl rr).trans sum
  have swap : mass T (fun x y ↦ a y x) = mass T a := sum_comm
  have n : T.card = L.card + C.card := by rw [← card_union_of_disjoint dis,← part]
  have cost : parallels T G ≤ mass T (fun x y ↦ u x y + a x y + a y x) := by
    apply mass_mono
    intro x _ y _
    simp only [G,u,r,base,a]
    split_ifs <;> omega
  have e : mass T (fun x y ↦ u x y + a x y + a y x) =
      mass T u + mass T a + mass T (fun x y ↦ a y x) := by
    simp only [mass,sum_add_distrib]
  rw [e,swap,ma,mu] at cost
  exact ⟨G,h,by omega⟩

theorem matching (pos : ∀ x ∈ T, 0 < x)
    (size : T.card = 3*q) (sum : (∑ x ∈ T, x) = 2*m) :
    FewParallels (fun x ↦ T.card - 1 + x) T (m+2*q) ↔ Paired T q :=
  ⟨forced pos size sum,witness size sum⟩

end ParallelElements
