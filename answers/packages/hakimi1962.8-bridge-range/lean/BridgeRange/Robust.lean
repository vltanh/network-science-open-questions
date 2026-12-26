module

public import BridgeRange.Graph

public section

namespace BridgeRange

open Finset
variable {V : Type*} [DecidableEq V] {d : V → ℕ} {S A B : Finset V}
  {E F : List (V × V)} {x y : V} {b p k : ℕ}

private theorem grow {G : List (V × V)} (r : Robust E A)
    (mono : ∀ f, cut E f ≤ cut G f)
    (new : ∀ f : V → Bool, (∀ v ∈ A, f v ≠ f x) → 2 ≤ cut G f) :
    Robust G (insert x A) := by
  intro f u hu v hv diff
  by_cases eq : ∃ y ∈ A, f y = f x
  · obtain ⟨y,hy,eq⟩ := eq
    have find (z : V) (hz : z ∈ insert x A) : ∃ w ∈ A, f w = f z := by
      rcases mem_insert.mp hz with rfl|s
      · exact ⟨y,hy,eq⟩
      · exact ⟨z,s,rfl⟩
    obtain ⟨a,ha,u⟩ := find u hu
    obtain ⟨b,hb,v⟩ := find v hv
    exact (r f _ ha _ hb (by rwa [u,v])).trans (mono f)
  · exact new f (by simpa using eq)

private theorem double (w : Within E A) (r : Robust E A) (hy : y ∈ A) (hx : x ∉ A) :
    Within ((x,y)::(x,y)::E) (insert x A) ∧ Robust ((x,y)::(x,y)::E) (insert x A) := by
  have ne : x ≠ y := fun e ↦ hx (e.symm ▸ hy)
  have z := mem_insert_self x A
  have t : y ∈ insert x A := mem_insert_of_mem hy
  refine ⟨((w.mono (subset_insert _ _)).cons z t ne).cons z t ne,grow r ?_ ?_⟩
  · intro f
    simp only [cut_cons]
    omega
  · intro f h
    simp [cross,Ne.symm (h y hy)]
    omega

private theorem subdivide (w : Within ((x,y)::E) A) (r : Robust ((x,y)::E) A)
    {z : V} (hz : z ∉ A) :
    Within ((z,x)::(z,y)::E) (insert z A) ∧ Robust ((z,x)::(z,y)::E) (insert z A) := by
  obtain ⟨hx,hy,_⟩ := w (x,y) (by simp)
  change x ∈ A at hx
  change y ∈ A at hy
  have ne (v) (hv : v ∈ A) : z ≠ v := fun e ↦ hz (e.symm ▸ hv)
  have t : Within E A := fun e he ↦ w e (List.mem_cons_of_mem _ he)
  have u := mem_insert_self z A
  refine ⟨((t.mono (subset_insert _ _)).cons u (mem_insert_of_mem hy) (ne y hy)).cons
    u (mem_insert_of_mem hx) (ne x hx),grow r ?_ ?_⟩
  · intro f
    simp only [cut_cons,cross]
    split_ifs <;> first | omega | grind
  · intro f h
    simp [cross,Ne.symm (h x hx),Ne.symm (h y hy)]
    omega

private theorem base_two (hx : x ∉ A) (hy : y ∈ A) (size : A.card = 1)
    (low : ∀ z ∈ A, 2 ≤ d z) (dx : d x = 2) (sum : (∑ v ∈ A, d v)+2 = 2*k)
    (high : d y ≤ k) : ∃ E, Realizes d (insert x A) E ∧ Robust E (insert x A) := by
  obtain ⟨v,rfl⟩ := card_eq_one.mp size
  obtain rfl := mem_singleton.mp hy
  have u := low y (by simp)
  rw [sum_singleton] at sum
  have eq : d y = 2 := by omega
  have r : Robust [] {y} := by simp [Robust]
  obtain ⟨w,c⟩ := double (by simp [Within]) r (mem_singleton_self _) hx
  refine ⟨_,⟨w,?_⟩,c⟩
  intro z hz
  have ne : x ≠ y := by simpa using hx
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl <;> simp [degree,dx,eq,ne,Ne.symm ne]


private abbrev Smaller (V : Type*) [DecidableEq V] (k : ℕ) : Prop :=
  ∀ j, j < k → ∀ (S : Finset V) (d : V → ℕ), 2 ≤ S.card →
    (∑ x ∈ S, d x) = 2*j → (∀ x ∈ S, 2 ≤ d x) → (∀ x ∈ S, d x ≤ j) →
    ∃ E, Realizes d S E ∧ Robust E S

private theorem with_two (hx : x ∉ A) (size : 1 ≤ A.card)
    (sum : (∑ v ∈ A, d v)+2 = 2*k) (dx : d x = 2)
    (lo : ∀ v ∈ A, 2 ≤ d v) (hi : ∀ v ∈ A, d v ≤ k) (ih : Smaller V k) :
    ∃ E, Realizes d (insert x A) E ∧ Robust E (insert x A) := by
  have nz : 0 < k := by omega
  by_cases eq : A.card = 1
  · obtain ⟨y,hy⟩ := card_pos.mp size
    exact base_two hx hy eq lo dx sum (hi y hy)
  have two : 2 ≤ A.card := by omega
  by_cases big : ∃ y ∈ A, d y = k
  · obtain ⟨y,hy,dy⟩ := big
    have m := sum_erase_add A d hy
    obtain ⟨z,hz,ne⟩ := exists_mem_ne two y
    have z := single_le_sum (f := d) (fun _ _ ↦ Nat.zero_le _) (mem_erase.mpr ⟨ne,hz⟩)
    have l := lo _ hz
    have four : 4 ≤ k := by omega
    let r (v : V) := if y = v then d v - 2 else d v
    have rsum : (∑ v ∈ A, r v) = 2*(k-2) := by
      rw [← sum_erase_add A r hy]
      have diff : ∑ v ∈ A.erase y, r v = ∑ v ∈ A.erase y, d v :=
        sum_congr rfl fun v hv ↦ by simp [r,Ne.symm (mem_erase.mp hv).1]
      rw [diff]
      simp only [r,↓reduceIte]
      omega
    have rc (v) (hv : v ∈ A) : 2 ≤ r v ∧ r v ≤ k-2 := by
      by_cases h : y = v
      · subst v
        simp only [r,↓reduceIte]
        omega
      · have a := single_le_sum (f := d) (fun _ _ ↦ Nat.zero_le _)
          (mem_erase.mpr ⟨Ne.symm h,hv⟩)
        exact by simp [r,h,lo _ hv]; omega
    obtain ⟨E,⟨w,h⟩,t⟩ := ih (k-2) (by omega) A r two rsum
      (fun v hv ↦ (rc v hv).1) (fun v hv ↦ (rc v hv).2)
    obtain ⟨out,rob⟩ := double w t hy hx
    refine ⟨_,⟨out,?_⟩,rob⟩
    intro v hv
    rcases mem_insert.mp hv with rfl|hv
    · have n : y ≠ v := fun e ↦ hx (e ▸ hy)
      simp [n,dx,outside w hx]
    · have n : x ≠ v := fun e ↦ hx (e.symm ▸ hv)
      simp only [degree_cons,n,↓reduceIte,h _ hv,r]
      split
      · rename_i h'
        subst v
        omega
      · omega
  · have high (v) (hv : v ∈ A) : d v ≤ k-1 := by
      have q : d v ≠ k := fun e ↦ big ⟨v,hv,e⟩
      have := hi v hv
      omega
    obtain ⟨E,⟨w,h⟩,t⟩ := ih (k-1) (by omega) A d two (by omega) lo high
    cases E with
    | nil =>
      obtain ⟨u,hu⟩ := card_pos.mp size
      have a := h _ hu
      have := lo _ hu
      simp [degree] at a
      omega
    | cons e E =>
      obtain ⟨u,v⟩ := e
      obtain ⟨out,rob⟩ := subdivide w t hx
      refine ⟨_,⟨out,?_⟩,rob⟩
      intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · have m := outside w hx
        simp only [degree_cons] at m ⊢
        simp only [↓reduceIte,dx]
        omega
      · have n : x ≠ z := fun e ↦ hx (e.symm ▸ hz)
        have a := h _ hz
        simp only [degree_cons,n,↓reduceIte] at a ⊢
        omega


private theorem large_entries (size : 2 ≤ S.card) (sum : ∑ v ∈ S, d v = 2*k)
    (lo : ∀ v ∈ S, 3 ≤ d v) (hi : ∀ v ∈ S, d v ≤ k) (ih : Smaller V k) :
    ∃ E, Realizes d S E ∧ Robust E S := by
  obtain ⟨x,hx,maxX⟩ := S.exists_max_image d (card_pos.mp (by omega))
  obtain ⟨y,hy,maxY⟩ := (S.erase x).exists_max_image d (card_pos.mp (by
    rw [card_erase_of_mem hx]
    omega))
  obtain ⟨ne,hys⟩ := mem_erase.mp hy
  let r (v : V) := d v - (if x = v then 1 else 0) - (if y = v then 1 else 0)
  have cap (v) (hv : v ∈ S) :
      d v = (if x = v then 1 else 0) + (if y = v then 1 else 0) + r v ∧
      2 ≤ r v ∧ r v ≤ k-1 := by
    have a := lo v hv
    have b := hi v hv
    unfold r
    split_ifs with u z z
    · exact False.elim (ne (z.trans u.symm))
    · omega
    · omega
    · have s := sum_erase_add S d hx
      have t := sum_erase_add (S.erase x) d hy
      have m : v ∈ S.erase x := mem_erase.mpr ⟨Ne.symm u,hv⟩
      have q := single_le_sum (f := d) (fun _ _ ↦ Nat.zero_le _)
        (mem_erase.mpr ⟨Ne.symm z,m⟩)
      have i := maxX v hv
      have j := maxY v m
      omega
  have nz : 0 < k := lt_of_lt_of_le (by have := lo x hx; omega : 0 < d x) (hi _ hx)
  have rsum : ∑ v ∈ S, r v = 2*(k-1) := by
    have c := sum_congr (s₁ := S) rfl (fun v hv ↦ (cap v hv).1)
    simp [sum_add_distrib,hx,hys] at c
    rw [c] at sum
    omega
  obtain ⟨E,⟨w,h⟩,t⟩ := ih (k-1) (by omega) S r size rsum
    (fun v hv ↦ (cap v hv).2.1) (fun v hv ↦ (cap v hv).2.2)
  refine ⟨_,⟨w.cons hx hys (Ne.symm ne),?_⟩,?_⟩
  · intro v hv
    rw [degree_cons,h v hv]
    exact (cap v hv).1.symm
  · intro f u hu v hv diff
    rw [cut_cons]
    exact (t f u hu v hv diff).trans (Nat.le_add_left _ _)

theorem construct (size : 2 ≤ S.card) (sum : ∑ v ∈ S, d v = 2*k)
    (lo : ∀ v ∈ S, 2 ≤ d v) (hi : ∀ v ∈ S, d v ≤ k) :
    ∃ E, Realizes d S E ∧ Robust E S := by
  induction k using Nat.strong_induction_on generalizing S d with
  | ind k ih =>
    have step : Smaller V k := fun j l A f n s a b ↦ ih j l n s a b
    by_cases two : ∃ x ∈ S, d x = 2
    · obtain ⟨x,hx,e⟩ := two
      have t := sum_erase_add S d hx
      have s := card_erase_of_mem hx
      rw [← insert_erase hx]
      exact with_two (notMem_erase x S) (by omega) (by omega) e
        (fun v hv ↦ lo v (mem_of_mem_erase hv)) (fun v hv ↦ hi v (mem_of_mem_erase hv)) step
    · refine large_entries size sum ?_ hi step
      intro v hv
      have n : d v ≠ 2 := fun h ↦ two ⟨v,hv,h⟩
      have := lo v hv
      omega

theorem bridgeless_iff (size : 2 ≤ S.card) :
    (∃ E, Realizes d S E ∧ Robust E S) ↔ Balanced d S ∧ ∀ x ∈ S, 2 ≤ d x := by
  constructor
  · rintro ⟨E,⟨w,h⟩,r⟩
    have sum := (sum_congr (s₁ := S) rfl (fun v hv ↦ (h v hv).symm)).trans (mass w)
    change (∑ v ∈ S, d v) = 2 * E.length at sum
    have len : edges d S = E.length := by unfold edges; omega
    have lo (v) (hv : v ∈ S) : 2 ≤ d v := h v hv ▸ robust_lower w r size hv
    refine ⟨⟨card_pos.mp (by omega),fun v hv ↦ lt_of_lt_of_le (by decide) (lo v hv),
      by rw [len,sum],?_⟩,lo⟩
    intro v hv
    rw [← h v hv,len]
    exact upper w
  · rintro ⟨h,lo⟩
    exact construct size h.2.2.1 lo h.2.2.2

end BridgeRange
