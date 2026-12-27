module

public import MatchingRatio.Separate
public import MatchingRatio.Encode
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

open Finset

namespace MatchingRatio

variable {V : Type*} [DecidableEq V] [Fintype V] {G M N : Edges V} {b : Finset V → ℝ} {K : ℝ}
    {A B D E H S T : Finset V} {u v w x y z : V}

open Real

noncomputable def levels (G : Edges V) (b : Finset V → ℝ) : Finset ℝ := by
  classical
  exact univ.image (height G b)

theorem mem_levels (G : Edges V) (b : Finset V → ℝ) (x : V) :
    height G b x ∈ levels G b := by
  classical
  exact mem_image.mpr ⟨x,mem_univ _,rfl⟩

variable {f : V → ℕ} {m P : ℝ} {r : ℕ}

theorem order_to_gap (lim : ∀ x, f x ≤ r)
    (low : ∀ v x, f v + f x < r → height G b v * height G b x * P ≤ m)
    (top : ∀ v x, r < f v + f x → m * P ≤ height G b v * height G b x)
    (pair : ∀ v x a d, f a + f d < f v + f x →
      height G b a * height G b d * P ≤ height G b v * height G b x) :
    Separated G b f r m P := by
  classical
  refine ⟨lim,low,?_⟩
  intro i _
  let S := univ.filter (fun p : V × V => f p.1 + f p.2 ≤ r + i)
  let w := fun p : V × V => height G b p.1 * height G b p.2
  let T := insert m (S.image w)
  obtain ⟨t,ht,mx⟩ := exists_max_image T id ⟨m,mem_insert_self _ _⟩
  refine ⟨t,mx _ (mem_insert_self _ _),?_,?_⟩
  · intro v x hx
    exact mx _ (mem_insert_of_mem (mem_image.mpr
      ⟨(v,x),mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩))
  intro v x hx
  rcases mem_insert.mp ht with eq|mem
  · rw [eq]
    exact top v x (by omega)
  obtain ⟨⟨a,d⟩,ha,rfl⟩ := mem_image.mp mem
  exact pair v x a d (lt_of_le_of_lt (mem_filter.mp ha).2 hx)

end MatchingRatio
