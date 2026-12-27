module

public import MatchingRatio.Bound

@[expose] public section

open Matrix Finset

namespace MatchingRatio.Linear

variable {I : Type*} [DecidableEq I] [Fintype I]

def atZero {R : Type*} [Zero R] (x : I → R) (a : Option I) :=
  a.elim 0 x

def row (a b c d : Option I) :=
  (site a - site c) + (site b - site d)

omit [Fintype I] in
theorem row_comparison (a b c d : Option I) : Comparison (row a b c d) :=
  ⟨_,_,⟨a,c,rfl⟩,⟨b,d,rfl⟩,rfl⟩

theorem site_value (a : Option I) (x : I → ℝ) :
    value (site a) x = atZero x a := by
  cases a <;> simp [site,atZero,value,Pi.single_apply]

theorem site_dot (a : Option I) (x : I → ℤ) :
    site a ⬝ᵥ x = atZero x a := by
  cases a <;> simp [site,atZero,dotProduct,Pi.single_apply]

theorem row_value (a b c d : Option I) (x : I → ℝ) :
    value (row a b c d) x =
    atZero x a + atZero x b - (atZero x c + atZero x d) := by
  simp only [← site_value,row,value,Pi.add_apply,Pi.sub_apply,Int.cast_add,Int.cast_sub,
    add_mul,sub_mul,sum_add_distrib,sum_sub_distrib]
  ring

theorem row_dot (a b c d : Option I) (x : I → ℤ) :
    row a b c d ⬝ᵥ x = atZero x a + atZero x b - (atZero x c + atZero x d) := by
  rw [row,add_dotProduct,sub_dotProduct,sub_dotProduct]
  simp only [site_dot]
  ring

/-- A large coordinate forces an integer direction preserving the weak comparisons. -/
theorem preserve {δ : ℝ} {m : I} {x : I → ℝ}
    (p : 0 ≤ δ) (big : degree (Fintype.card I) * δ < x m) :
    ∃ d : I → ℤ, d ≠ 0 ∧ ∀ a b c e,
      atZero x a + atZero x b ≤ atZero x c + atZero x e + δ →
      atZero d a + atZero d b ≤ atZero d c + atZero d e := by
  classical
  let R := (univ : Finset (Option I × Option I × Option I × Option I)).image
    (fun t => row t.1 t.2.1 t.2.2.1 t.2.2.2)
  let A := R.filter (fun a => value a x ≤ δ)
  have f : Feasible A δ x := fun _ ha => (mem_filter.mp ha).2
  have h (a) (ha : a ∈ A) : Comparison a := by
    obtain ⟨_,_,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
    exact row_comparison _ _ _ _
  have fail : ¬ Blocked A m := fun b => not_le_of_gt big (lp_bound p f b h)
  unfold Blocked at fail
  push Not at fail
  obtain ⟨d,ne,_,ok⟩ := fail
  refine ⟨d,ne,?_⟩
  intro a b c e l
  have mem : row a b c e ∈ R := mem_image.mpr ⟨(a,b,c,e),mem_univ _,rfl⟩
  have lim : value (row a b c e) x ≤ δ := by rw [row_value]; linarith
  have z := ok _ (mem_filter.mpr ⟨mem,lim⟩)
  rw [row_dot] at z
  exact sub_nonpos.mp z

end MatchingRatio.Linear
