module

public import ReceiverTest.LogSeries

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

private lemma central_step {d a b : ℝ} {r : ℕ}
    (h₁ : HasSum (fun k : ℕ => prob d k * ((k:ℝ)-d)^r) a)
    (h₂ : HasSum (fun k : ℕ => prob d k * ((k:ℝ)+1-d)^r) b) :
    HasSum (fun k : ℕ => prob d k * ((k:ℝ)-d)^(r+1)) (d*(b-a)) := by
  have h : HasSum (fun k : ℕ => prob d k * k * ((k:ℝ)-d)^r) (d*b) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [sum_range_one,Nat.cast_zero,mul_zero,zero_mul,sub_zero,Nat.cast_add,
      Nat.cast_one,prob_step]
    exact (h₂.mul_left d).congr_fun fun k => by ring
  rw [mul_sub]
  exact (h.sub (h₁.mul_left d)).congr_fun fun k => by ring

lemma central_moments (d : ℝ) (hd : 0 < d) :
    HasSum (fun k : ℕ => prob d k * ((k:ℝ)-d)^2) d ∧
    HasSum (fun k : ℕ => prob d k * ((k:ℝ)-d)^4) (3*d^2+d) ∧
    HasSum (fun k : ℕ => prob d k * ((k:ℝ)-d)^6) (15*d^3+25*d^2+d) := by
  have h₀ := (poissonMean d hd).1
  have h₁ : HasSum (fun k : ℕ => prob d k * ((k:ℝ)-d)^1) 0 := by
    have h := (prob_first d hd).sub (h₀.mul_right d)
    rw [one_mul,sub_self] at h
    exact h.congr_fun fun k => by ring
  have h₂ : HasSum (fun k : ℕ => prob d k * ((k:ℝ)-d)^2) (d) := by
    have hs := (h₀.add h₁)
    have h := central_step h₁ (hs.congr_fun (g := fun k : ℕ => prob d k * ((k:ℝ)+1-d)^1)
      (fun k => by ring))
    convert h using 1
    ring
  have h₃ : HasSum (fun k : ℕ => prob d k * ((k:ℝ)-d)^3) (d) := by
    have hs := ((h₀.add (h₁.mul_left 2)).add h₂)
    have h := central_step h₂ (hs.congr_fun (g := fun k : ℕ => prob d k * ((k:ℝ)+1-d)^2)
      (fun k => by ring))
    convert h using 1
    ring
  have h₄ : HasSum (fun k : ℕ => prob d k * ((k:ℝ)-d)^4) (3*d^2+d) := by
    have hs := (((h₀.add (h₁.mul_left 3)).add (h₂.mul_left 3)).add h₃)
    have h := central_step h₃ (hs.congr_fun (g := fun k : ℕ => prob d k * ((k:ℝ)+1-d)^3)
      (fun k => by ring))
    convert h using 1
    ring
  have h₅ : HasSum (fun k : ℕ => prob d k * ((k:ℝ)-d)^5) (10*d^2+d) := by
    have hs := ((((h₀.add (h₁.mul_left 4)).add (h₂.mul_left 6)).add (h₃.mul_left 4)).add h₄)
    have h := central_step h₄ (hs.congr_fun (g := fun k : ℕ => prob d k * ((k:ℝ)+1-d)^4)
      (fun k => by ring))
    convert h using 1
    ring
  have h₆ : HasSum (fun k : ℕ => prob d k * ((k:ℝ)-d)^6) (15*d^3+25*d^2+d) := by
    have hs := (((((h₀.add (h₁.mul_left 5)).add (h₂.mul_left 10)).add (h₃.mul_left 10)).add (h₄.mul_left 5)).add h₅)
    have h := central_step h₅ (hs.congr_fun (g := fun k : ℕ => prob d k * ((k:ℝ)+1-d)^5)
      (fun k => by ring))
    convert h using 1
    ring
  exact ⟨h₂,h₄,h₆⟩

end ReceiverTest
