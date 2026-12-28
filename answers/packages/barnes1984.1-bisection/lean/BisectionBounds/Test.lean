module

public import BisectionBounds.Support
public import BisectionBounds.Geometry

@[expose] public section
open Finset
noncomputable section

namespace BisectionBounds

private lemma lengthCircle (n : ℕ) (x y : Vec) (hc : Circle n x y) :
    len n x + len n y = n := by
  unfold len
  rw [← sum_add_distrib]
  calc
    _ = ∑ _ ∈ range n, (1 : ℝ) := sum_congr rfl fun j hj => hc.1 j (mem_range.mp hj)
    _ = n := by simp

private lemma diagCircle (n : ℕ) (d x y : Vec) (h : ∑ j ∈ range n, d j = 0)
    (hc : Circle n x y) : diagonal n d x + diagonal n d y = 0 := by
  unfold diagonal
  rw [← sum_add_distrib]
  refine Eq.trans (sum_congr rfl ?_) h
  intro j hj
  rw [← mul_add, hc.1 j (mem_range.mp hj), mul_one]

/-- Balanced unit vectors give a test for every diagonal and eigenbasis. See `thm:circle`. -/
theorem circleTest (m : ℕ) (E : Energy) (B : ℝ) (x y : Vec)
    (hm : 0 < m) (he : E 1 = 0) (hb : BelowRows (2 * m) E B)
    (hc : Circle (2 * m) x y) : 4 * B ≤ E x + E y := by
  apply hb
  intro F
  let n := 2 * m
  let z : Vec := fun i => (inn n (F.u i) 1) ^ 2 +
    ((inn n (F.u i) x) ^ 2 + (inn n (F.u i) y) ^ 2)
  refine ⟨z, ⟨fun i hi => ?_, ?_⟩, ?_⟩
  · obtain ⟨s, hs, hcap⟩ := support m (F.u i) x y hm hc
    have h : z i ≤ (inn n (F.u i) 1) ^ 2 + (inn n (F.u i) s) ^ 2 :=
      add_le_add_right hcap _
    exact ⟨by unfold z; positivity, h.trans (capBessel n _ s (by unfold n; omega)
      (F.unit i hi) hs), s, hs, h⟩
  · have h : len n 1 = n := by simp [len]
    change ∑ i ∈ range n, z i = 2 * (n : ℝ)
    unfold z
    rw [sum_add_distrib, sum_add_distrib, F.parseval, F.parseval, F.parseval,
      h, lengthCircle n x y hc]
    ring
  · change ∑ i ∈ range n, F.val i * z i ≤ E x + E y
    have h : diagonal n F.d 1 = 0 := by simpa [diagonal, n] using F.trace
    simp only [z, mul_add, sum_add_distrib]
    rw [F.spectral, F.spectral, F.spectral, he, h]
    linarith [diagCircle n F.d x y F.trace hc]

/-- A complete graph bounds every simple graph in the energy order. See `cor:complete`. -/
theorem completeCap (m : ℕ) (E : Energy) (B : ℝ)
    (hm : 0 < m) (he : E 1 = 0) (hz : E 0 = 0)
    (hs : ∀ x, E x ≤ clique (range (2 * m)) x)
    (hb : BelowRows (2 * m) E B) : B ≤ (m : ℝ) ^ 2 := by
  let s : Vec := fun i => if i < m then 1 else -1
  have hs' : Balanced (2 * m) s := by
    constructor
    · intro j _
      unfold s
      split <;> norm_num
    · rw [two_mul, sum_range_add, ← sum_add_distrib]
      apply sum_eq_zero
      intro i hi
      have hi' := mem_range.mp hi
      simp [s, hi', Nat.not_lt_of_ge (Nat.le_add_right m i)]
  have hc : Circle (2 * m) s 0 := ⟨fun j hj => by simp [hs'.1 j hj], hs'.2, by simp⟩
  have hcap := circleTest m E B s 0 hm he hb hc
  have hlen : len (2 * m) s = 2 * (m : ℝ) := by
    simpa [len] using lengthCircle (2 * m) s 0 hc
  have h := hs s
  rw [cliqueIdentity, card_range, hs'.2] at h
  unfold len at hlen
  rw [hlen] at h
  push_cast at h
  linarith

end BisectionBounds
