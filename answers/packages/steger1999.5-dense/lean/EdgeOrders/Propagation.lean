module

public import EdgeOrders.Growth
public import EdgeOrders.Fiber

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

variable {E : Type} [DecidableEq E] {I G : Finset E}

private theorem survival_step {m q t k : ℕ} (ht : t < m) :
    (m-t:ℝ) * survival m q (t+1) k = (m-t-k:ℝ) * survival m q t k := by
  have hh : (m-t) * (m-(t+1)).descFactorial k =
      (m-t-k) * (m-t).descFactorial k := by
    rw [← Nat.descFactorial_succ]
    have h := Nat.descFactorial_mul_descFactorial (n:=m-t) (Nat.succ_pos k)
    simpa [Nat.descFactorial_one,mul_comm,Nat.sub_sub] using h
  unfold survival
  rw [← mul_div_assoc, ← mul_div_assoc, ← Nat.cast_sub ht.le]
  congr 1
  by_cases hk : k ≤ m-t
  · rw [← Nat.cast_sub hk,← Nat.cast_mul,← Nat.cast_mul,hh]
  · have hz := Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hk)
    rw [← Nat.cast_mul, hh, hz, mul_zero, Nat.cast_zero,mul_zero]

theorem conditioned_const (hi : I ⊆ G) (x : ℝ) : conditioned G I (fun _ => x) = x := by
  have hc : (0:ℝ) < (fiber G I).card := Nat.cast_pos.mpr (fiber_pos hi)
  rw [conditioned,sum_const,nsmul_eq_mul]
  field_simp

theorem conditioned_eq {f g : (Fin G.card ≃ ↥G) → ℝ}
    (h : ∀ π ∈ fiber G I, f π = g π) : conditioned G I f = conditioned G I g := by
  rw [conditioned,conditioned,sum_congr rfl h]

theorem conditioned_add (f g : (Fin G.card ≃ ↥G) → ℝ) :
    conditioned G I (fun π => f π + g π) = conditioned G I f + conditioned G I g := by
  rw [conditioned,conditioned,conditioned,sum_add_distrib,add_div]

theorem conditioned_mul (x : ℝ) (f : (Fin G.card ≃ ↥G) → ℝ) :
    conditioned G I (fun π => x * f π) = x * conditioned G I f := by
  rw [conditioned,conditioned,← mul_sum,mul_div_assoc]

private theorem propagate (f : Finset E → ℝ) (g : ℕ → ℝ) (k t : ℕ)
    (hi : I ⊆ G) (hc : I.card+k ≤ G.card) (hq : I.card ≤ t) (ht : t ≤ G.card)
    (hstep : ∀ S ⊆ G,
      (∑ e ∈ G \ S, (f (insert e S) - f S)) + k * f S =
      (G.card-S.card:ℝ) * (g (S.card+1)-g S.card) + k * g S.card) :
    conditioned G I (fun π => f (residualSet π t)) =
      g t + survival G.card I.card t k * (f I - g I.card) := by
  induction t, hq using Nat.le_induction with
  | base =>
    have hk : ((G.card-I.card).descFactorial k : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))).ne'
    rw [survival,div_self hk,one_mul,add_sub_cancel]
    rw [← conditioned_const hi (f I)]
    refine conditioned_eq (fun π hπ => ?_)
    rw [(mem_fiber π).mp hπ]
  | succ t hq ih =>
    have hs := Nat.le_of_succ_le ht
    have hx : 0 < (G.card-t:ℝ) := sub_pos.mpr (Nat.cast_lt.mpr ht)
    have h (S : Finset E) (hs' : S ⊆ G) (hc' : S.card = t) :
        (∑ e ∈ G \ S, f (insert e S)) =
          (G.card-t-k:ℝ) * f S + ((G.card-t:ℝ) * (g (t+1)-g t) + k * g t) := by
      have hh := hstep S hs'
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_sdiff_of_subset hs',hc',
        Nat.cast_sub hs] at hh
      linear_combination hh
    apply mul_left_cancel₀ hx.ne'
    rw [extendFiber G I t hq ht f,
      conditioned_eq (fun π _ => h _ (residual_subset π t) (residual_card π hs)),
      conditioned_add,conditioned_mul,conditioned_const hi,ih hs]
    linear_combination -(f I - g I.card) *
      survival_step (m:=G.card) (q:=I.card) (k:=k) ht

section Graph

variable {V : Type} [LinearOrder V] [Fintype V]

/-- The conditional excess loop count decays according to two-site avoidance. -/
theorem conditionalLoops (G I : Finset (V × V)) (d t : ℕ)
    (hg : simple G) (hr : regular G d) (hi : I ⊆ G)
    (hc : I.card+2 ≤ G.card) (hq : I.card ≤ t) (ht : t ≤ G.card) :
    conditioned G I (fun π => loopCount (residualSet π t)) =
      loopMean G.card d t + survival G.card I.card t 2 *
        (loopCount I - loopMean G.card d I.card) := by
  refine propagate loopCount (loopMean G.card d) 2 t hi hc hq ht (fun S hs => ?_)
  rw [loopStep G S d hg hr hs]
  have hm : (G.card:ℝ)-1 ≠ 0 := (sub_pos.mpr (Nat.one_lt_cast.mpr (by omega))).ne'
  unfold loopMean
  push_cast
  field_simp
  ring

/-- The conditional mean splits into two modes with explicit survival factors. -/
theorem conditionalDeficit (G I : Finset (V × V)) (d t : ℕ)
    (hg : simple G) (hr : regular G d) (hi : I ⊆ G)
    (hc : I.card+3 ≤ G.card) (hq : I.card ≤ t) (ht : t ≤ G.card) :
    conditioned G I (fun π => blocked G (residualSet π t)) = forcedMean G I d t := by
  let a : ℝ := 2*(d:ℝ)-3
  have hp := propagate (fun S => blocked G S + a * loopCount S)
    (fun t => deficitMean G.card d t + a * loopMean G.card d t) 3 t hi hc hq ht
  have hh : ∀ S ⊆ G,
      (∑ e ∈ G \ S, (blocked G (insert e S) + a * loopCount (insert e S) -
         (blocked G S + a * loopCount S))) + (3:ℕ) * (blocked G S + a * loopCount S) =
      (G.card-S.card:ℝ) * (deficitMean G.card d (S.card+1) + a * loopMean G.card d (S.card+1) -
        (deficitMean G.card d S.card + a * loopMean G.card d S.card)) +
        (3:ℕ) * (deficitMean G.card d S.card + a * loopMean G.card d S.card) := by
    intro S hs
    have he (e : V × V) : blocked G (insert e S) + a * loopCount (insert e S) -
        (blocked G S + a * loopCount S) =
        (blocked G (insert e S) - blocked G S) + a * (loopCount (insert e S) - loopCount S) := by
      ring
    rw [sum_congr rfl (fun e _ => he e),sum_add_distrib,← mul_sum,
      loopStep G S d hg hr hs,deficitStep G S d hg hr hs]
    have hm : (G.card:ℝ) - 1 ≠ 0 := (sub_pos.mpr (Nat.one_lt_cast.mpr (by omega))).ne'
    have hm' : (G.card:ℝ) - 2 ≠ 0 := (sub_pos.mpr (by exact_mod_cast (show 2 < G.card by omega))).ne'
    unfold a loopMean deficitMean
    push_cast
    field_simp
    ring
  specialize hp hh
  rw [conditioned_add,conditioned_mul,conditionalLoops G I d t hg hr hi (by omega) hq ht] at hp
  unfold a at hp
  unfold forcedMean
  dsimp
  linear_combination hp

end Graph

end EdgeOrders
