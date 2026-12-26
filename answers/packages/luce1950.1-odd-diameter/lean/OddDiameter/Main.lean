module

public import OddDiameter.Uniform

public section

namespace OddDiameter

variable {k m : ℕ}

theorem triangle_attains (hk : 2 ≤ k) (he : k%3 = 0) :
    let s := 2*k/3
    Fintype.card (Triangle.Vertex s) = 4*k+3 ∧
      (∀ v, v ∉ Triangle.graph s v) ∧ Within (Triangle.graph s) (2*k+1) ∧
      ¬ Ordinary (Triangle.graph s) (2*k) ∧
      size (Triangle.graph s) = oddMinimum k (4*k+3) := by
  let s := 2*k/3
  have hs : 1 ≤ s := by unfold s; omega
  have ht : 3*s = 2*k := by unfold s; omega
  have hw := Triangle.within hs
  have hd := Triangle.exact_distance hs
  rw [ht] at hw hd
  refine ⟨(Triangle.order s).trans (by omega), Triangle.simple hs, hw, hd, ?_⟩
  change size (Triangle.graph s) = _
  rw [Triangle.arc_count hs, (exception_size hk he rfl).2]
  omega

theorem minimum_attained (hk : 2 ≤ k) (hm : 2*k+1 < m) :
    ∃ (W : Type) (_ : Fintype W) (A : W → Finset W),
      Fintype.card W = m ∧ (∀ a, a ∉ A a) ∧ Within A (2*k+1) ∧
      ¬ Ordinary A (2*k) ∧ size A = oddMinimum k m := by
  by_cases he : k%3 = 0 ∧ m = 4*k+3
  · obtain ⟨he, rfl⟩ := he
    exact ⟨_, inferInstance, _, triangle_attains hk he⟩
  obtain ⟨W, F, A, h₁, h₂, h₃, h₄, h₅, _⟩ := attain hk hm
  exact ⟨W, F, A, h₁, h₂, h₃, h₄, by rw [oddMinimum, ite_eq_right he, Nat.sub_zero, h₅]⟩

variable {V : Type*} [Fintype V] {G : V → Finset V}

theorem exceptional_unique (hk : 2 ≤ k) (h : Budget G (2*k+1))
    (he : k%3 = 0) (hm : Fintype.card V = 4*k+3)
    (hp : size G = oddMinimum k (Fintype.card V)) :
    ∃ f : Triangle.Vertex (2*k/3) ≃ V,
      ∀ u v, v ∈ Triangle.graph (2*k/3) u ↔ f v ∈ G (f u) := by
  obtain ⟨ha, hb⟩ := exception_size hk he hm
  exact below_flower_unique hk h (by omega) (by omega)

end OddDiameter
