module

public import DimerLimit.Lifts

@[expose] public section

open Finset

namespace DimerLimit

variable {A Γ H : Type*} [DecidableEq A] [AddGroup Γ] [AddGroup H] [DecidableEq H]
    {D : Finset (A × A × Γ)} {b : A × A × Γ → ℝ} {φ : Γ →+ H}
    {G : Edges (A × H)} {y : Finset (A × H) → ℝ} {e f : Finset (A × H)}
variable {K : Type*} [AddGroup K] [DecidableEq K] {ψ : Γ →+ K}
    {F : Edges (A × K)} {w : Finset (A × K) → ℝ} {r : ℕ}

open Classical in
noncomputable def offsets (D : Finset (A × A × Γ)) : ℕ → Finset Γ
  | 0 => {0}
  | n+1 => offsets D n ∪ (offsets D n).biUnion fun z => D.image fun p => z+p.2.2

def zone (D : Finset (A × A × Γ)) (n : ℕ) : Set (A × Γ) :=
  {v | v.2 ∈ offsets D n}

def projectCell (φ : Γ →+ H) (x : H) (a : A × Γ) : A × H := (a.1,x+φ a.2)

omit [DecidableEq A] in
theorem zone_mono (D : Finset (A × A × Γ)) : Monotone (zone D) := by
  classical
  refine monotone_nat_of_le_succ (fun n v hv => ?_)
  change v.2 ∈ offsets D (n+1)
  rw [offsets]
  exact mem_union_left _ hv

omit [DecidableEq A] [DecidableEq H] in
theorem proj_inj (x : H) (t : Set.InjOn φ ↑(offsets D r)) :
    Set.InjOn (projectCell (A := A) φ x) (zone D r) := by
  intro a ha z hz eq
  obtain ⟨u,v⟩ := Prod.mk.inj eq
  exact Prod.ext u (t ha hz (add_left_cancel v))

variable [Fintype A] [Fintype H] [Fintype K]

theorem Periodic.lifts (s : Periodic D b φ G y) (t : Periodic D b ψ F w) (x : H) (z : K) :
    Lifts (zone D) r (projectCell φ x) (projectCell ψ z) G y F w := by
  classical
  rintro j _ ⟨i,a⟩ ha u hu
  change a ∈ offsets D j at ha
  have e := mem_links.mp hu
  rw [pair_comm] at e
  obtain ⟨p,hp,rfl,rfl⟩ := (s.2.1 _ _ _).mp e
  refine ⟨(p.2.1,a+p.2.2),?_,?_,?_,?_⟩
  · change a+p.2.2 ∈ offsets D (j+1)
    rw [offsets]
    exact mem_union_right _ (mem_biUnion.mpr ⟨a,ha,mem_image.mpr ⟨p,hp,rfl⟩⟩)
  · simp [projectCell,map_add,add_assoc]
  · rw [mem_links,pair_comm]
    simp only [projectCell,map_add,← add_assoc]
    exact t.edge hp _
  · rw [pair_comm,pair_comm (projectCell ψ z _)]
    simp only [projectCell,map_add,← add_assoc]
    exact (s.2.2 p hp _).trans (t.2.2 p hp _).symm

theorem Periodic.agree (s : Periodic D b φ G y) (t : Periodic D b ψ F w)
    (u : Set.InjOn φ ↑(offsets D r)) (v : Set.InjOn ψ ↑(offsets D r))
    (i : A) (x : H) (z : K) : Agree y w r G (i,x) F (i,z) := by
  have h : (i,(0 : Γ)) ∈ zone D 0 := by simp [zone,offsets]
  simpa only [projectCell,map_zero,add_zero] using
    lifting_agree (zone_mono D) (proj_inj x u) (proj_inj z v)
      (s.lifts t x z) (t.lifts s z x) (by omega : 0+r ≤ r) h

theorem Periodic.coupled [Nonempty A] (s : Periodic D b φ G y) (t : Periodic D b ψ F w)
    (u : Set.InjOn φ ↑(offsets D r)) (v : Set.InjOn ψ ↑(offsets D r))
    {δ : ℝ} (hd : 0 < δ) : Coupled G y F w r δ := by
  let c := 1 / (sizeOfGraph A * sizeOfGraph H * sizeOfGraph K)
  let π (x : A × H) (z : A × K) := if x.1 = z.1 then c else 0
  have p := size_positive A
  have q := size_positive H
  have m := size_positive K
  have row (x : A × H) : ∑ z, π x z = 1 / sizeOfGraph (A × H) := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp [π]
    unfold c sizeOfGraph
    rw [Fintype.card_prod,Nat.cast_mul]
    unfold sizeOfGraph at p q m
    field_simp
  have col (z : A × K) : ∑ x, π x z = 1 / sizeOfGraph (A × K) := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp [π]
    unfold c sizeOfGraph
    rw [Fintype.card_prod,Nat.cast_mul]
    unfold sizeOfGraph at p q m
    field_simp
  refine ⟨π,?_,fun x => (row x).le,fun z => (col z).le,?_,?_⟩
  · intro x z
    unfold π c
    split <;> positivity
  · simp only [row,sum_const,card_univ,nsmul_eq_mul]
    change 1-δ ≤ sizeOfGraph (A × H) * _
    rw [mul_one_div,div_self (size_positive (A × H)).ne']
    linarith
  · rintro ⟨i,x⟩ ⟨j,z⟩ h
    have eq : i = j := by
      by_contra ne
      simp [π,ne] at h
    subst j
    exact s.agree t u v i x z

end DimerLimit
