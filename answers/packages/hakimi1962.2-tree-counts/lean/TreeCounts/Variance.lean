module

public import TreeCounts.Residual

@[expose] public section

open Finset
open scoped Classical

namespace TreeCounts.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x : E → ℝ}
  {b : V → ℕ} {e : E} {v : V}

namespace Bundle

noncomputable def output (x : E → ℝ) (N : Finset (Copies x)) (e : E) :=
  (low (x e) : ℝ) + compress x (mark N) e

noncomputable def slope (a : ℝ) := ((high a : ℝ) + low a - 2*a) / a

lemma linear_bound {a y : ℝ} (ha : 0 < a) (hl : low a ≤ y) (hu : y ≤ high a) :
    (y-a)^2 / a ≤ 2 + slope a * (y-a) := by
  have h1 : (0:ℝ) ≤ low a := Nat.cast_nonneg _
  have h2 := (low_lt ha).le
  have h3 := (high_bounds a ha).2
  have h4 := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)
  have h5 := mul_le_mul_of_nonneg_left (show (high a:ℝ)-a ≤ 2 by linarith)
    (sub_nonneg.mpr h2)
  unfold slope
  field_simp
  linarith

omit [Fintype E] in
lemma output_bounds (x : E → ℝ) (N : Finset (Copies x)) (e : E) :
    (low (x e) : ℝ) ≤ output x N e ∧ output x N e ≤ high (x e) := by
  have he : (0:ℝ) ≤ compress x (mark N) e :=
    sum_nonneg fun _ _ => by unfold mark; split <;> norm_num
  have hu : compress x (mark N) e ≤ slots (x e) := by
    have h : ∑ j : Fin (slots (x e)), mark N ⟨e,j⟩ ≤
        ∑ _ : Fin (slots (x e)), (1:ℝ) :=
      sum_le_sum fun _ _ => by unfold mark; split <;> norm_num
    simpa [compress] using h
  rw [slots_cast] at hu
  unfold output
  constructor <;> linarith

omit [Fintype E] in
lemma output_int (x : E → ℝ) (N : Finset (Copies x)) (e : E) :
    ∃ z : ℤ, output x N e = z := by
  refine ⟨(low (x e) : ℤ) + ∑ j : Fin (slots (x e)), if ⟨e,j⟩ ∈ N then (1:ℤ) else 0,?_⟩
  simp only [output,compress,mark]
  push_cast
  congr 1
  refine sum_congr rfl fun j _ => ?_
  split <;> simp_all

lemma output_degree (h : G.Target x b) (N : Finset (Copies x))
    (hn : ∀ v, ∑ a ∈ (graph G x).star v, mark N a = residual G x b v) (v : V) :
    ∑ e ∈ G.star v, output x N e = b v := by
  simp only [output,sum_add_distrib,← aggregate,hn]
  rw [residual,Nat.cast_sub (lower_lt h v).le,lower,Nat.cast_sum]
  ring

lemma objective (x w : E → ℝ) (y : Copies x → ℝ) :
    weight (fun a : Copies x => w a.1) y =
      ∑ e, w e * compress x y e := by
  simp only [weight,Fintype.sum_sigma,compress,mul_sum]

lemma output_cost (h : G.Target x b) (N : Finset (Copies x))
    (hn : weight (fun a : Copies x => slope (x a.1)) (mark N) ≤
          weight (fun a : Copies x => slope (x a.1)) (value x)) :
    (∑ e, (output x N e - x e)^2 / x e) ≤ 2 * Fintype.card E := by
  have ht := sum_le_sum (s := univ) fun e _ =>
    linear_bound (h.x_pos e) (output_bounds x N e).1 (output_bounds x N e).2
  apply ht.trans
  rw [objective x (fun e => slope (x e)), objective x (fun e => slope (x e))] at hn
  simp only [full,mul_sub,sum_sub_distrib] at hn
  simp only [output,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  linarith

end Bundle

open Bundle

theorem Target.round (h : G.Target x b) :
    ∃ y : E → ℝ, (∀ e, 0 ≤ y e) ∧ (∀ e, ∃ z : ℤ, y e = z) ∧
      (∀ v, ∑ e ∈ G.star v, y e = b v) ∧
      (∑ e, (y e - x e)^2 / x e) ≤ 2 * Fintype.card E := by
  obtain ⟨N,hn,hw⟩ := (demands h).round (fun a : Copies x => slope (x a.1))
  exact ⟨output x N,fun e => (Nat.cast_nonneg _).trans (output_bounds x N e).1,
    output_int x N,output_degree h N hn,output_cost h N hw⟩

end TreeCounts.Graph
