module

public import ParallelElements.Sparse

public section

namespace ParallelElements

open Finset
variable {T W L C : Finset ℕ} {m q : ℕ} {g : Net ℕ} {x y : ℕ}

private def changed (T : Finset ℕ) (g : Net ℕ) (x : ℕ) :=
  T.filter fun y ↦ x ≠ y ∧ g x y ≠ 1

private def extra (T : Finset ℕ) (x : ℕ) := if x ∈ T then x else 0

private def bumped (T W : Finset ℕ) (x : ℕ) := W.card-1 + extra T x

private theorem extra_sum (sub : T ⊆ W) : (∑ x ∈ W, extra T x) = ∑ x ∈ T, x := by
  have z : W.filter (fun x ↦ x ∈ T) = T := by
    ext v
    by_cases t : v ∈ T
    · simp [t,sub t]
    · simp [t]
  unfold extra
  rw [← sum_filter,z]

private theorem row (h : Realizes (bumped T W) W g) (hx : x ∈ W) :
    (∑ y ∈ W, if g x y = 1 then 1 else 0) + (changed W g x).card = W.card - 1 ∧
      (∑ y ∈ changed W g x, g x y) = extra T x + (changed W g x).card := by
  have zero := (h.1 x hx).1
  have a (y) (_ : y ∈ W) :
      (if g x y = 1 then 1 else 0) + (if x ≠ y ∧ g x y ≠ 1 then 1 else 0) +
        (if x = y then 1 else 0) = (1 : ℕ) := by
    by_cases e : x = y
    · subst y
      simp [zero]
    · split_ifs <;> omega
  have s := sum_congr (s₁ := W) rfl a
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq,ite_eq_left hx] at s
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one] at s
  have b (y) (_ : y ∈ W) :
      (if g x y = 1 then 1 else 0) + (if x ≠ y ∧ g x y ≠ 1 then g x y else 0) =
      g x y := by
    by_cases e : x = y
    · subst y
      simp [zero]
    · split_ifs <;> omega
  have t := sum_congr (s₁ := W) rfl b
  rw [sum_add_distrib,h.2 x hx] at t
  unfold bumped at t
  unfold changed
  rw [card_filter,sum_filter]
  omega

private theorem total (sub : T ⊆ W) (h : Realizes (bumped T W) W g) (sum : (∑ x ∈ T, x) = 2*m) :
    parallels W g = 2*m + ∑ x ∈ W, (changed W g x).card := by
  have s := counts h
  have t := sum_congr (s₁ := W) rfl (fun x hx ↦ (row h hx).1)
  rw [sum_add_distrib] at t
  unfold bumped singles mass at s
  rw [sum_add_distrib,extra_sum sub,sum] at s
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


private theorem forced (cover : T ⊆ W) (pos : ∀ x ∈ T, 0 < x) (size : T.card = 3*q)
    (sum : (∑ x ∈ T, x) = 2*m) (few : FewParallels (bumped T W) W (m+2*q)) :
    Paired T q := by
  obtain ⟨g,h,budget⟩ := few
  rw [total cover h sum] at budget
  let L := T.filter fun x ↦ (changed W g x).card = 1
  let C := T \ L
  let R := W \ L
  have sub : L ⊆ T := filter_subset _ _
  have rest : C ⊆ T := sdiff_subset
  have inside : R ⊆ W := sdiff_subset
  have wide : L ⊆ W := sub.trans cover
  have dis : Disjoint L C := disjoint_left.mpr fun _ hx hy ↦ (mem_sdiff.mp hy).2 hx
  have dr : Disjoint L R := disjoint_left.mpr fun _ hx hy ↦ (mem_sdiff.mp hy).2 hx
  have part : T = L ∪ C := (union_sdiff_of_subset sub).symm
  have leaves (x) (hx : x ∈ L) : (changed W g x).card = 1 := (mem_filter.mp hx).2
  have two (z) (hz : z ∈ C) : 2 ≤ (changed W g z).card := by
    have n : (changed W g z).card ≠ 1 := fun e ↦
      (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨rest hz,e⟩)
    by_contra a
    have e := card_eq_zero.mp (show (changed W g z).card = 0 by omega)
    have t := (row h (cover (rest hz))).2
    simp only [e,sum_empty,card_empty,extra,ite_eq_left (rest hz)] at t
    have := pos _ (rest hz)
    omega
  have find (x) : ∃ y, x ∈ L → changed W g x = {y} := by
    by_cases hx : x ∈ L
    · obtain ⟨y,e⟩ := card_eq_one.mp (leaves x hx)
      exact ⟨y,fun _ ↦ e⟩
    · exact ⟨0,by simp [hx]⟩
  choose f hf using find
  have adj (x) (hx : x ∈ L) : f x ∈ W ∧ x ∈ changed W g (f x) ∧ g x (f x) = x+1 := by
    have a : f x ∈ changed W g x := by simp [hf x hx]
    obtain ⟨ft,ne,n⟩ := mem_filter.mp a
    have e := (row h (wide hx)).2
    rw [hf _ hx,sum_singleton,card_singleton] at e
    simp only [extra,ite_eq_left (sub hx)] at e
    exact ⟨ft,mem_filter.mpr ⟨wide hx,Ne.symm ne,by rwa [(h.1 _ ft).2 _ (wide hx)]⟩,e⟩
  have into (x) (hx : x ∈ L) : f x ∈ R := by
    obtain ⟨ft,a,e⟩ := adj x hx
    refine mem_sdiff.mpr ⟨ft,?_⟩
    intro b
    have n := (mem_filter.mp a).2.1
    rw [hf _ b] at a
    have fx := mem_singleton.mp a
    have t := (adj _ b).2.2
    rw [← fx,(h.1 _ ft).2 _ (wide hx)] at t
    omega
  have included (z) : fiber L f z ⊆ changed W g z := by
    intro x hx
    obtain ⟨a,rfl⟩ := mem_filter.mp hx
    exact (adj x a).2.1
  have totalL := fiber_sum into
  let bound (z) := if z ∈ T then 2 else 0
  have bound_sum : (∑ z ∈ R, bound z) = 2*C.card := by
    have a : R.filter (fun z ↦ z ∈ T) = C := by
      ext z
      by_cases mem : z ∈ T
      · simp [R,C,mem,cover mem]
      · simp [R,C,mem]
    unfold bound
    rw [← sum_filter,a]
    simp [mul_comm]
  have localBound (z) (hz : z ∈ R) : bound z ≤ (changed W g z).card := by
    by_cases t : z ∈ T
    · simpa [bound,t] using two z (mem_sdiff.mpr ⟨t,(mem_sdiff.mp hz).2⟩)
    · simp [bound,t]
  have lo := sum_le_sum localBound
  have cap (z) (_ : z ∈ R) : (fiber L f z).card ≤ (changed W g z).card :=
    card_le_card (included z)
  have totalC := sum_le_sum cap
  have a : T.card = L.card + C.card := by rw [← card_union_of_disjoint dis,← part]
  have e : (∑ x ∈ W, (changed W g x).card) =
      L.card + ∑ z ∈ R, (changed W g z).card := by
    have u := sum_union (f := fun x ↦ (changed W g x).card) dr
    have all : W = L ∪ R := (union_sdiff_of_subset wide).symm
    rw [← all,sum_const_nat leaves,mul_one] at u
    exact u
  have c : C.card = q := by omega
  have tight1 := tight localBound (by omega)
  have tight2 := tight cap (by omega)
  have reach (x) (hx : x ∈ L) : f x ∈ C := by
    have hit := into x hx
    have nz := card_pos.mpr (show (changed W g (f x)).Nonempty from ⟨x,(adj _ hx).2.1⟩)
    have s := tight1 (f x) hit
    have t : f x ∈ T := by
      by_contra no
      simp [bound,no] at s
      omega
    exact mem_sdiff.mpr ⟨t,(mem_sdiff.mp hit).2⟩
  refine ⟨L,C,part,dis,c,f,reach,?_⟩
  intro z hz
  have zr : z ∈ R := mem_sdiff.mpr ⟨cover (rest hz),(mem_sdiff.mp hz).2⟩
  have eq := eq_of_subset_of_card_le (included z) (tight2 z zr).ge
  refine ⟨by simpa [fiber,bound,rest hz] using
    (tight2 z zr).trans (tight1 z zr).symm,?_⟩
  have s := (row h (inside zr)).2
  rw [← eq] at s
  simp only [extra,ite_eq_left (rest hz)] at s
  have u (x) (hx : x ∈ fiber L f z) : g z x = x+1 := by
    obtain ⟨a,rfl⟩ := mem_filter.mp hx
    rw [(h.1 _ (adj x a).1).2 _ (wide a)]
    exact (adj x a).2.2
  rw [sum_congr rfl u,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,mul_one] at s
  exact Nat.add_right_cancel s

private theorem witness (cover : T ⊆ W) (size : T.card = 3*q)
    (sum : (∑ x ∈ T, x) = 2*m) (grp : Paired T q) :
    FewParallels (bumped T W) W (m+2*q) := by
  obtain ⟨L,C,part,dis,count,f,into,test⟩ := grp
  have sub : L ⊆ W := by apply Subset.trans _ cover; rw [part]; exact subset_union_left
  have fc (x) (hx : x ∈ L) : f x ∈ W := by apply cover; rw [part]; exact mem_union_right _ (into x hx)
  have no (x) (hx : x ∈ L) : x ≠ f x :=
    fun e ↦ disjoint_left.mp dis hx (e.symm ▸ into x hx)
  let r (x y : ℕ) := if x ∈ L ∧ f x = y then x else 0
  let a (x y : ℕ) := if x ∈ L ∧ f x = y then 1 else 0
  let base (x y : ℕ) := if x = y then 0 else 1
  let u (x y : ℕ) := r x y + r y x
  let G (x y : ℕ) := base x y + u x y
  have rr (x) (_ : x ∈ W) : (∑ y ∈ W, u x y) = extra T x := by
    simp only [u,sum_add_distrib]
    have col : (∑ y ∈ W, r y x) = ∑ y ∈ fiber L f x, y := by
      unfold r fiber
      have e : W.filter (fun y ↦ y ∈ L ∧ f y = x) = L.filter (fun y ↦ f y = x) := by
        ext y
        by_cases h : y ∈ L
        · simp [sub h,h]
        · simp [h]
      rw [← sum_filter,e]
    rw [col]
    by_cases hx : x ∈ T
    case neg =>
      have miss : x ∉ L := fun h ↦ hx (by rw [part]; exact mem_union_left _ h)
      have empty : fiber L f x = ∅ := by
        ext y
        simp only [fiber,mem_filter,notMem_empty,iff_false]
        rintro ⟨hy,rfl⟩
        exact hx (by rw [part]; exact mem_union_right _ (into y hy))
      simp [r,miss,empty,extra,hx]
    simp only [extra,ite_eq_left hx]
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
  have h : Realizes (bumped T W) W G := by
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
      have t : (∑ y ∈ W, base x y) = W.card-1 := by
        rw [← sum_erase_add W _ hx]
        have e (y) (hy : y ∈ W.erase x) : base x y = 1 := by
          simp [base,Ne.symm (mem_erase.mp hy).1]
        rw [sum_const_nat e,card_erase_of_mem hx]
        simp [base]
      rw [t]
  have ma : mass W a = L.card := by
    have eq (x) (_ : x ∈ W) : (∑ y ∈ W, a x y) = if x ∈ L then 1 else 0 := by
      by_cases hx : x ∈ L
      · simp [a,hx,fc _ hx]
      · simp [a,hx]
    unfold mass
    rw [sum_congr rfl eq,← sum_filter]
    have e : W.filter (fun v ↦ v ∈ L) = L := by
      ext v
      by_cases hv : v ∈ L
      · simp [sub hv,hv]
      · simp [hv]
    simp [e]
  have mu : mass W u = 2*m := (sum_congr rfl rr).trans ((extra_sum cover).trans sum)
  have swap : mass W (fun x y ↦ a y x) = mass W a := sum_comm
  have n : T.card = L.card + C.card := by rw [← card_union_of_disjoint dis,← part]
  have cost : parallels W G ≤ mass W (fun x y ↦ u x y + a x y + a y x) := by
    apply mass_mono
    intro x _ y _
    simp only [G,u,r,base,a]
    split_ifs <;> omega
  have e : mass W (fun x y ↦ u x y + a x y + a y x) =
      mass W u + mass W a + mass W (fun x y ↦ a y x) := by
    simp only [mass,sum_add_distrib]
  rw [e,swap,ma,mu] at cost
  exact ⟨G,h,by omega⟩


theorem padded (sub : T ⊆ W) (pos : ∀ x ∈ T, 0 < x)
    (size : T.card = 3*q) (sum : (∑ x ∈ T, x) = 2*m) :
    FewParallels (fun x ↦ W.card - 1 + if x ∈ T then x else 0) W (m+2*q) ↔
      Paired T q :=
  ⟨forced sub pos size sum,witness sub size sum⟩

theorem matching (pos : ∀ x ∈ T, 0 < x)
    (size : T.card = 3*q) (sum : (∑ x ∈ T, x) = 2*m) :
    FewParallels (fun x ↦ T.card - 1 + x) T (m+2*q) ↔ Paired T q := by
  rw [← padded (W := T) (Subset.refl T) pos size sum]
  unfold FewParallels Realizes
  exact exists_congr fun g ↦ and_congr_left' (and_congr_right' (by
    exact forall_congr' fun x ↦ forall_congr' fun hx ↦ by simp [hx]))

end ParallelElements
