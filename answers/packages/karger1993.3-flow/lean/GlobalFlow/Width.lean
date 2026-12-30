module

public import GlobalFlow.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace GlobalFlow

variable {V : Type}

/-- `lem:parameters`. Numerical bounds on light mass and lifting congestion. -/
theorem bound (m n q k D : ℤ) (hm : 1 ≤ m) (hn : 2 ≤ n) (_hq : 1 ≤ q)
    (hs : 16 * m^2 * (n+4) * (2*m+1) * q ≤ k) (hd : 0 < D) (hb : D ≤ m*q) :
    8 * (2*m * ((n+4) * ((2*m+1)*D))) ≤ k ∧
    n * ((2*m+1)*D) + 4*m*D + 2*D < (n+4) * ((2*m+1)*D) := by
  have prod := mul_le_mul_of_nonneg_left hb (show 0 ≤ 16*m*(n+4)*(2*m+1) by positivity)
  constructor
  · linarith only [prod, hs]
  · have := mul_pos (show 0 < m by omega) hd
    linarith

private lemma mono {d : V → V → ℤ} (pos : ∀ x y, 0 ≤ d x y)
    {X X' Y Y' : Finset V} (hx : X ⊆ X') (hy : Y ⊆ Y') : cross d X Y ≤ cross d X' Y' := by
  unfold cross
  apply le_trans (b := ∑ x ∈ X, ∑ y ∈ Y', d x y)
  · exact sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg hy fun y _ _ => pos x y
  · exact sum_le_sum_of_subset_of_nonneg hx fun x _ _ => sum_nonneg fun y _ => pos x y

private lemma low [Fintype V] {R : V → V → Prop} {d : V → V → ℤ}
    (pos : ∀ x y, 0 ≤ d x y) (X Y : Finset V)
    (low : ∀ x ∈ X, ∀ y ∈ Y, R x y → d x y = 0) : cross d X Y ≤ thin R d := by
  let e (x y : V) : ℤ := if R x y then 0 else d x y
  have eq : cross d X Y = cross e X Y := by
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    by_cases h : R x y
    · simp [e,h,low x hx y hy h]
    · simp [e,h]
  rw [eq]
  have pe : ∀ x y, 0 ≤ e x y := by
    intro x y
    unfold e
    split <;> [exact le_rfl; exact pos _ _]
  exact mono pe (subset_univ X) (subset_univ Y)

private lemma revCross (d : V → V → ℤ) (X Y : Finset V) :
    cross (rev d) X Y = cross d Y X := by
  unfold cross rev
  rw [sum_comm]

private lemma surround [Fintype V] (d : V → V → ℤ) (pos : ∀ x y, 0 ≤ d x y)
    (C A : Finset V) (dis : Disjoint C A) :
    cross d A univ ≤ cut (rev d) C + cross d A A + cut d (C ∪ A) := by
  have sub : A ⊆ univ \ C := fun x h => mem_sdiff.mpr
    ⟨mem_univ _, disjoint_left.mp dis.symm h⟩
  have eq : cross d A univ =
      cross d A C + cross d A A + cross d A (univ \ (C ∪ A)) := by
    unfold cross
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [← sum_union dis, add_comm, sum_sdiff (subset_univ _)]
  rw [eq, cut, revCross]
  exact add_le_add (add_le_add_left (mono pos sub (Subset.refl C)) _)
    (mono pos subset_union_right (Subset.refl _))

/-- `thm:width`. A small total residual outside reachability precludes an antichain of size three. -/
theorem width [Fintype V] (R : V → V → Prop)
    (trans : ∀ x y z, R x y → R y z → R x z)
    (anti : ∀ x y, R x y → R y x → x = y)
    (d : V → V → ℤ) (pos : ∀ x y, 0 ≤ d x y) (zero : ∀ x, d x x = 0)
    (k : ℤ) (hk : 0 < k) (small : 8 * thin R d ≤ k)
    (deg : ∀ x, 2*k ≤ (∑ y, d x y) + ∑ y, d y x)
    (net : ∀ S, cut (rev d) S - cut d S ≤ 2*k)
    (A : Finset V) (free : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬R x y) :
    A.card ≤ 2 := by
  let C := univ.filter fun y => y ∉ A ∧ ∃ x ∈ A, R x y
  have mem (y : V) : y ∈ C ↔ y ∉ A ∧ ∃ x ∈ A, R x y := by simp [C]
  have dis : Disjoint C A := disjoint_left.mpr fun y h => ((mem y).mp h).1
  have bot : cut d C ≤ thin R d := by
    apply low pos
    intro x hx y hy xy
    obtain ⟨nx,a,ha,ax⟩ := (mem x).mp hx
    have ay := trans _ _ _ ax xy
    have ny : y ∉ A := by
      intro ya
      by_cases ne : a = y
      · subst y
        exact nx (anti _ _ ax xy ▸ ha)
      exact free a ha y ya ne ay
    exact ((mem_sdiff.mp hy).2 ((mem y).mpr ⟨ny,a,ha,ay⟩)).elim
  have top : cut d (C ∪ A) ≤ thin R d := by
    apply low pos
    intro x hx y hy xy
    have ny := (mem_sdiff.mp hy).2
    exfalso
    apply ny
    by_cases ya : y ∈ A
    · exact mem_union_right _ ya
    apply mem_union_left
    apply (mem y).mpr
    refine ⟨ya,?_⟩
    rcases mem_union.mp hx with xc | xa
    · obtain ⟨_,a,ha,ax⟩ := (mem x).mp xc
      exact ⟨a,ha,trans _ _ _ ax xy⟩
    · exact ⟨x,xa,xy⟩
  have mid : cross d A A ≤ thin R d := by
    apply low pos
    intro x hx y hy xy
    by_cases eq : x = y
    · subst y
      exact zero _
    exact (free _ hx _ hy eq xy).elim
  have lo : (A.card : ℤ) * (2*k) ≤ cross d A univ + cross (rev d) A univ := by
    unfold cross rev
    rw [← sum_add_distrib, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun x _ => deg x
  have h := surround d pos C A dis
  have g := surround (rev d) (fun x y => pos y x) C A dis
  rw [revCross d A A] at g
  have bot' := net C
  have top' := net (C ∪ A)
  change cross (rev d) A univ ≤ cut d C + cross d A A + cut (rev d) (C ∪ A) at g
  by_contra! hbad
  have three : 3 ≤ (A.card : ℤ) := by omega
  have bound := mul_le_mul_of_nonneg_right three (show 0 ≤ 2*k by omega)
  linarith

private lemma clipSum {α : Type} (S : Finset α) (f : α → ℤ)
    (D : ℤ) (h : 0 ≤ D) (p : ∀ x, 0 ≤ f x) :
    min D (∑ x ∈ S, f x) ≤ ∑ x ∈ S, min D (f x) := by
  by_cases all : ∀ x ∈ S, f x ≤ D
  · exact (min_le_right _ _).trans (sum_le_sum fun x hx => le_min (all x hx) le_rfl)
  push Not at all
  obtain ⟨x,hx,large⟩ := all
  have g := single_le_sum (f := fun y => min D (f y))
    (fun y _ => le_min h (p y)) hx
  rw [min_eq_left large.le] at g
  exact (min_le_left _ _).trans g

/-- `lem:clipping`. Clipping residual capacities preserves the cut inequalities with bounded slack. -/
theorem clipped [Fintype V] (R : V → V → Prop) (d : V → V → ℤ)
    (pos : ∀ x y, 0 ≤ d x y) (b : V → ℤ) (D m : ℤ) (hd : 0 ≤ D)
    (balance : (∑ x, b x) = 0) (lo : ∀ X : Finset V, -D ≤ ∑ x ∈ X, b x)
    (hi : ∀ X : Finset V, (∑ x ∈ X, b x) ≤ D)
    (fit : ∀ X, (∑ x ∈ X, b x) ≤ cut d X)
    (mass : (∑ x, ∑ y, min D (d x y)) ≤ 2*m*D) :
    good R (fun x y => min D (d x y)) b univ ((2*m+1)*D) := by
  refine ⟨balance, ?_⟩
  intro X _
  constructor
  · apply sub_nonneg.mpr
    apply (le_min (hi X) (fit X)).trans
    apply (clipSum X (fun x => ∑ y ∈ univ \ X, d x y) D hd
      (fun x => sum_nonneg fun y _ => pos x y)).trans
    exact sum_le_sum fun x _ => clipSum _ (d x) D hd (pos x)
  · unfold slack
    have h := mono (fun x y => le_min hd (pos x y)) (subset_univ X) (subset_univ (univ \ X))
    have eq : cross (fun x y => min D (d x y)) univ univ ≤ 2*m*D := mass
    linarith [lo X]

end GlobalFlow
