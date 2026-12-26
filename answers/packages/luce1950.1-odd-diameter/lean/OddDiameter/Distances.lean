module

public import OddDiameter.Flower

@[expose] public section

open Finset
open scoped Classical

namespace OddDiameter

variable {s i j n : ℕ}

lemma potential {V : Type*} {G : V → Finset V} {x y : V} (d : V → ℕ)
    (he : ∀ a b, b ∈ G a → d b ≤ d a + 1) (hp : Walk G x y i) : d y ≤ d x + i := by
  induction hp with
  | stop => exact le_rfl
  | step h _ ih => have := he _ _ h; omega

lemma Run.match_walk {V : Type*} {G : V → Finset V} {x y z : V}
    (hr : Run G x y i) (hp : Walk G x z i) : y = z := by
  have := hr.remainder hp le_rfl
  rw [Nat.sub_self] at this
  exact this.zero

namespace Flower

variable {I : Type} [Fintype I] {D : I → ℕ} {k : ℕ}

def depth (D : I → ℕ) : Vertex D → ℕ
  | none => 0
  | some v => v.2.val+1

lemma depth_step (D : I → ℕ) (a b : Vertex D) (he : b ∈ graph D a) :
    depth D b ≤ depth D a + 1 := by
  cases a with
  | none =>
    obtain ⟨i, _, hi⟩ := mem_image.mp he
    subst b
    unfold point
    split <;> simp [depth]
  | some p =>
    obtain ⟨i, v⟩ := p
    rw [graph, mem_singleton] at he
    subst b
    unfold point
    split <;> simp [depth]

lemma exact_distance (hk : 1 ≤ k) {d a : I} (hd : D d = k+1) (ha : D a = k)
    (hne : d ≠ a) : ¬ Ordinary (graph D) (2*k) := by
  let v : Fin (D a) := ⟨k-1, by omega⟩
  intro h
  obtain ⟨i, hi, hp⟩ := h (point D d 0) (some ⟨a, v⟩)
  by_cases hs : i < D d
  · have hr := follow D d (s := 0) (t := i) (by omega)
    have := hr.match_walk hp
    simp [point, hs, hne] at this
  have hr := follow D d (s := 0) (t := D d) (by omega)
  rw [zero_add, finish] at hr
  have := potential (depth D) (depth_step D) (hr.remainder hp (by omega))
  simp [depth, v] at this
  omega

end Flower

end OddDiameter
