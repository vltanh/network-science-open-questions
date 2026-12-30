module

public import MayerRatios.RodsDefs

@[expose] public section

namespace MayerRatios.Rods

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

namespace Phase

open scoped ComplexConjugate

/-- Oriented area of a pair of complex vectors. -/
def area (x y : ℂ) := (conj x * y).im

lemma coords (x y : ℂ) : area x y = x.re*y.im - x.im*y.re := by
  simp only [area,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

lemma swap (x y : ℂ) : area x y = -area y x := by
  rw [coords,coords]
  ring

lemma diagonal (x : ℂ) : area x x = 0 := by rw [coords,mul_comm,sub_self]

lemma cross (x y u v : ℂ) :
    area x y * area u v = area x u * area y v + area x v * area u y := by
  simp only [coords]
  ring

lemma rotate (z x y : ℂ) : area (z*x) (z*y) = Complex.normSq z * area x y := by
  simp only [coords,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
  ring

lemma basis {z x : ℂ} (hz : 0 < z.im) (hx : x ≠ 0) : 0 < area x (z*x) := by
  have he : area x (z*x) = Complex.normSq x * z.im := by
    simp only [coords,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
    ring
  rw [he]
  exact mul_pos (Complex.normSq_pos.mpr hx) hz

lemma parts {z x u : ℂ} (hu : Turn z x u) : 0 ≤ area x u ∧ 0 ≤ area u (z*x) := hu

lemma side (z x u : ℂ) : area (x-z*x) u = area x u + area u (z*x) := by
  simp only [coords,Complex.sub_re,Complex.sub_im]
  ring

variable {z x u v t : ℂ}

/-- A linear functional strictly positive on the punctured sector. -/
lemma side_pos (hz : 0 < z.im) (hx : x ≠ 0) (hu : u ≠ 0) (ht : Turn z x u) :
    0 < area (x-z*x) u := by
  rw [side]
  obtain ⟨ha,hb⟩ := parts ht
  by_contra! he
  have h₁ : area x u = 0 := by linarith
  have h₂ : area u (z*x) = 0 := by linarith
  have h := mul_pos (basis hz hx) (basis hz hu)
  rw [cross,h₁,h₂,zero_mul,mul_zero,add_zero] at h
  exact h.false

/-- Orientation is transitive in any fixed sector of aperture less than π. -/
lemma transitive (hz : 0 < z.im) (hx : x ≠ 0) (ht : t ≠ 0)
    (hu : Turn z x u) (hw : Turn z x t) (hv : Turn z x v)
    (hut : 0 ≤ area u t) (htv : 0 ≤ area t v) : 0 ≤ area u v := by
  have hside {a : ℂ} (ha : Turn z x a) : 0 ≤ area (x-z*x) a := by
    rw [side]
    exact add_nonneg ha.1 ha.2
  apply nonneg_of_mul_nonneg_right _ (side_pos hz hx ht hw)
  rw [cross]
  exact add_nonneg (mul_nonneg (hside hu) htv) (mul_nonneg (hside hv) hut)

/-- Ordered vectors within a common sector differ by at most its aperture. -/
lemma within (hz : 0 < z.im) (hx : x ≠ 0) (hu : u ≠ 0)
    (ha : Turn z x u) (hb : Turn z x v) (ho : 0 ≤ area u v) : Turn z u v := by
  obtain ⟨ha₁,ha₂⟩ := parts ha
  obtain ⟨hb₁,hb₂⟩ := parts hb
  refine ⟨ho,show 0 ≤ area v (z*u) from ?_⟩
  rcases ha₂.eq_or_lt with he | hp
  · have ha' := side_pos hz hx hu ha
    rw [side,← he,add_zero] at ha'
    have hv : area u v = 0 := by
      refine le_antisymm ?_ ho
      apply nonpos_of_mul_nonpos_right _ (basis hz hx)
      rw [cross,← he,mul_zero,add_zero,swap (z*x) v]
      exact mul_nonpos_of_nonneg_of_nonpos ha₁ (neg_nonpos.mpr hb₂)
    apply nonneg_of_mul_nonneg_right _ ha'
    rw [cross,swap v u,hv,neg_zero,mul_zero,add_zero]
    exact mul_nonneg hb₁ (basis hz hu).le
  · apply nonneg_of_mul_nonneg_right _ hp
    rw [cross,rotate]
    exact add_nonneg (mul_nonneg ho (mul_nonneg (Complex.normSq_nonneg _) ha₁))
      (mul_nonneg (basis hz hu).le hb₂)

lemma add_right (x y t : ℂ) (b : ℝ) :
    area x (y + (b:ℂ)*t) = area x y + b * area x t := by
  simp only [coords,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

lemma add_left (x y t : ℂ) (b : ℝ) :
    area (y + (b:ℂ)*t) x = area y x + b * area t x := by
  rw [swap,add_right,swap x y,swap x t]
  ring

lemma refl (hz : 0 < z.im) (hx : x ≠ 0) : Turn z x x :=
  ⟨(diagonal x).ge,(basis hz hx).le⟩

/-- A step towards the upper edge stays inside the sector and avoids zero. -/
lemma advance {b : ℝ} (hz : 0 < z.im) (hb : 0 ≤ b) (hx : x ≠ 0)
    (hv : v ≠ 0) (ht : Turn z x v) :
    v + (b:ℂ) * (z*x) ≠ 0 ∧ Turn z x (v + (b:ℂ) * (z*x)) := by
  constructor
  · have hp : 0 < area (x-z*x) (v + (b:ℂ) * (z*x)) := by
      rw [add_right,side z x (z*x),diagonal,add_zero]
      exact add_pos_of_pos_of_nonneg (side_pos hz hx hv ht)
        (mul_nonneg hb (basis hz hx).le)
    intro h
    rw [h] at hp
    simp [area] at hp
  · change 0 ≤ area x _ ∧ 0 ≤ area _ _
    rw [add_right,add_left,diagonal,mul_zero,add_zero]
    exact ⟨add_nonneg ht.1 (mul_nonneg hb (basis hz hx).le),ht.2⟩

lemma advance_from {b : ℝ} (hb : 0 ≤ b) (ha : Turn z x u) (ht : Turn z u v) :
    Turn z u (v + (b:ℂ) * (z*x)) := by
  change 0 ≤ area u _ ∧ 0 ≤ area _ _
  rw [add_right,add_left,rotate]
  exact ⟨add_nonneg ht.1 (mul_nonneg hb ha.2),add_nonneg ht.2
    (mul_nonneg hb (mul_nonneg (Complex.normSq_nonneg _) ha.1))⟩

variable {m n : ℕ} {w : ℕ → ℝ} {Z : ℕ → ℂ}

lemma lag_right (x : ℂ) :
    area x (lag m w Z n) = ∑ i ∈ range (m+1), w i * area x (Z (n-m-i)) := by
  simp only [area,lag,mul_sum,Complex.im_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_left_comm,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]

lemma lag_left (x : ℂ) :
    area (lag m w Z n) x = ∑ i ∈ range (m+1), w i * area (Z (n-m-i)) x := by
  rw [swap,lag_right,← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by rw [swap x, mul_neg, neg_neg]

/-- A convex combination of nonzero vectors in a common sector stays nonzero. -/
lemma mixture (hw : Concave.Weights (m+1) w) (ht : ∑ i ∈ range (m+1), w i = 1)
    (hz : 0 < z.im) (hx : x ≠ 0)
    (ha : ∀ i ≤ m, Z (n-m-i) ≠ 0 ∧ Turn z x (Z (n-m-i))) :
    lag m w Z n ≠ 0 ∧ Turn z x (lag m w Z n) := by
  have h (i : ℕ) (hi : i ∈ range (m+1)) := ha i (Nat.le_of_lt_succ (mem_range.mp hi))
  constructor
  · have hp : 0 < area (x-z*x) (lag m w Z n) := by
      rw [lag_right]
      have h₁ (i : ℕ) (hi : i ∈ range (m+1)) :=
        side_pos hz hx (h i hi).1 (h i hi).2
      refine sum_pos' (fun i hi => mul_nonneg (hw.pos i) (h₁ i hi).le) ?_
      obtain ⟨i,hi,hwi⟩ := exists_ne_zero_of_sum_ne_zero (ht.trans_ne one_ne_zero)
      exact ⟨i,hi,mul_pos (lt_of_le_of_ne (hw.pos i) hwi.symm) (h₁ i hi)⟩
    intro he
    rw [he] at hp
    simp [area] at hp
  · change 0 ≤ area x _ ∧ 0 ≤ area _ _
    rw [lag_right,lag_left]
    exact ⟨sum_nonneg fun i hi => mul_nonneg (hw.pos i) (h i hi).2.1,
      sum_nonneg fun i hi => mul_nonneg (hw.pos i) (h i hi).2.2⟩

end Phase

end
end MayerRatios.Rods
