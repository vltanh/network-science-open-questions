module

public import ConnectedMoves.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ConnectedMoves


/-- Encoding matrices by an address list, its entries and a tag, `lem:codes`. -/
theorem codes {I V T : Type} [Fintype I] [Fintype V] [Fintype T] (r : ℕ)
    (X : I → V → V → Bool) (Y : V → V → Bool) (tag : I → T)
    (h : ∀ i, Close r (X i) Y)
    (hin : ∀ i j, X i = X j → tag i = tag j → i = j) :
    Fintype.card I ≤ (Fintype.card V * Fintype.card V)^r * 2^r * Fintype.card T := by
  choose a ha using h
  let M (i : I) (s : Fin r) := X i (a i s).1 (a i s).2
  let code (i : I) := ((a i, M i), tag i)
  have hcode : Function.Injective code := by
    intro i j eq
    have h₁ : a i = a j := congrArg (fun z => z.1.1) eq
    have h₂ : M i = M j := congrArg (fun z => z.1.2) eq
    have h₃ : tag i = tag j := congrArg Prod.snd eq
    apply hin i j _ h₃
    funext x y
    by_cases hxy : (x,y) ∈ Set.range (a i)
    · obtain ⟨s,hs⟩ := hxy
      have hm := congrFun h₂ s
      change X i (a i s).1 (a i s).2 = X j (a j s).1 (a j s).2 at hm
      rw [← h₁, hs] at hm
      exact hm
    · have hi : X i x y = Y x y := by_contra fun hh => hxy (ha i x y hh)
      have hj : X j x y = Y x y := by_contra fun hh => hxy (by rw [h₁]; exact ha j x y hh)
      exact hi.trans hj.symm
  simpa only [code, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    using Fintype.card_le_of_injective code hcode

/-- Counting energy of routes with padding, `lem:route`. -/
theorem route {I J : Type} [Fintype I] [Fintype J] (k B : ℕ)
    (w : I → Fin k → J) (x : I → ℝ) (z : J → ℝ)
    (ht : ∀ i, x i = ∑ a, z (w i a))
    (hb : ∀ j, z j ≠ 0 → uses w j ≤ B) :
    cost x ≤ (k:ℝ)*B * cost z := by
  have hi (i : I) : x i ^ 2 ≤ (k:ℝ) * (∑ a, z (w i a)^2) := by
    rw [ht]
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin k => (1:ℝ)) (fun a => z (w i a))
  have hi' := sum_le_sum (s := univ) (fun i _ => hi i)
  rw [← mul_sum] at hi'
  have hj (j : J) : ((uses w j):ℝ) * z j ^ 2 ≤ B * z j ^ 2 := by
    by_cases hz : z j = 0
    · simp [hz]
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb j hz) (sq_nonneg _)
  have hj' := sum_le_sum (s := univ) (fun j _ => hj j)
  rw [← mul_sum] at hj'
  have hf : (∑ j, ((uses w j):ℝ) * z j ^ 2) = ∑ i, ∑ a, z (w i a)^2 := by
    have hs := sum_fiberwise_of_maps_to' (s := univ) (t := univ)
      (g := fun p : I × Fin k => w p.1 p.2) (fun _ _ => mem_univ _) (fun j => z j ^ 2)
    simpa only [sum_const, nsmul_eq_mul, Fintype.sum_prod_type, uses] using hs
  rw [hf] at hj'
  unfold cost
  rw [mul_assoc]
  exact hi'.trans (mul_le_mul_of_nonneg_left hj' (by positivity))

private theorem minimum {X : Type} [Fintype X] (f : X → ℝ) (c : ℝ)
    (hz : ∑ x, f x = 0) : cost f ≤ cost (fun x => f x - c) := by
  have hi (i : X) : f i ^ 2 - (2*c) * f i ≤ (f i-c)^2 := by nlinarith [sq_nonneg c]
  have hh := sum_le_sum (s := univ) (fun i _ => hi i)
  rw [sum_sub_distrib, ← mul_sum, hz, mul_zero, sub_zero] at hh
  exact hh

/-- Transfer from a retraction to a directed comparison, `thm:transfer`. -/
theorem transfer {S X I J : Type} [Fintype S] [Fintype X] [Fintype I] [Fintype J]
    (h : S → X) (ι : X → S) (a b : I → S) (u v : J → X)
    (k B : ℕ) (w : I → Fin k → J) (t : ℝ) (ht : 0 ≤ t)
    (hr : ∀ x, h (ι x) = x)
    (hp : ∀ g : S → ℝ, ∃ c, cost (fun i => g i - c) ≤
       t * cost (fun i => g (a i) - g (b i)))
    (hf : ∀ f : X → ℝ, ∀ i, f (h (a i)) - f (h (b i)) =
       ∑ j, (f (u (w i j)) - f (v (w i j))))
    (hb : ∀ j, u j ≠ v j → uses w j ≤ B)
    (f : X → ℝ) (hz : ∑ x, f x = 0) :
    cost f ≤ t * ((k:ℝ)*B) * cost (fun j => f (u j) - f (v j)) := by
  obtain ⟨c,hc⟩ := hp (fun i => f (h i))
  have hin : Function.Injective ι := Function.LeftInverse.injective (g := h) hr
  have hs : cost (fun x => f x - c) ≤ cost (fun i => f (h i) - c) := by
    let g (i : S) := (f (h i) - c)^2
    have hu : ∑ i ∈ univ.image ι, g i ≤ ∑ i, g i :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg _)
    rw [sum_image hin.injOn] at hu
    simpa only [cost, g, hr] using hu
  have hh := route k B w (fun i => f (h (a i)) - f (h (b i)))
    (fun j => f (u j) - f (v j)) (hf f)
    (fun j hj => hb j (by intro h'; simp [h'] at hj))
  rw [mul_assoc t]
  exact (minimum f c hz).trans (hs.trans (hc.trans (mul_le_mul_of_nonneg_left hh ht)))

end ConnectedMoves
