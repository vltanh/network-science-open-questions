module

public import EdgeOrders.Graph

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

variable {V : Type} [LinearOrder V]
variable {G S : Finset (V × V)} {p : ℝ}

private theorem indicator_sum {T : Finset (V × V)} (h : S ⊆ T) :
    (∑ e ∈ T, residual S p e) = (S.card : ℝ) - (T.card : ℝ) * p := by
  unfold residual
  rw [sum_sub_distrib, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr h]
  simp

theorem residual_sum (h : S ⊆ G) (hp : (S.card : ℝ) = (G.card : ℝ) * p) :
    (∑ e ∈ G, residual S p e) = 0 := by
  rw [indicator_sum h, hp, sub_self]

theorem residual_square (h : S ⊆ G) (hp : (S.card : ℝ) = (G.card : ℝ) * p) :
    (∑ e ∈ G, (residual S p e)^2) = (G.card : ℝ) * (p*(1-p)) := by
  calc
    _ = ∑ e ∈ G, ((1-2*p) * residual S p e + p*(1-p)) := by
      refine sum_congr rfl fun e _ => ?_
      unfold residual
      split <;> ring
    _ = _ := by simp [sum_add_distrib, ← mul_sum, residual_sum h hp]

theorem around_residual (h : S ⊆ G) (v : V) :
    around G (residual S p) v = degree S v - (degree G v : ℝ) * p := by
  have hi : incident S v ⊆ incident G v := filter_subset_filter _ h
  have hv (i : V × V) (hu : i ∈ incident G v) :
      residual S p i = residual (incident S v) p i := by
    simp [residual, incident, (mem_filter.mp hu).2]
  unfold around
  rw [sum_congr rfl hv, indicator_sum hi]
  rfl

variable [Fintype V] {d : ℕ}

theorem around_zero (hg : simple G) {y : V × V → ℝ} (hz : (∑ i ∈ G, y i) = 0) :
    (∑ v, around G y v) = 0 := by
  unfold around
  rw [incidence_sum hg (fun _ i => y i), sum_add_distrib, hz, zero_add]

private theorem outer_linear (hg : simple G) (hr : regular G d)
    {y : V × V → ℝ} (hz : (∑ i ∈ G, y i) = 0) :
    (∑ e ∈ G, (around G y e.1 - y e + (around G y e.2 - y e))) = 0 := by
  have hv := incidence_sum hg (fun v _ => around G y v)
  have hd (v : V) : (incident G v).card = d := hr v
  simp only [sum_const, hd, nsmul_eq_mul, ← mul_sum, around_zero hg hz, mul_zero] at hv
  simp only [sum_add_distrib, sum_sub_distrib, hz, sub_zero] at hv ⊢
  exact hv.symm

private theorem outer_quadratic (hg : simple G) (y : V × V → ℝ) :
    (∑ e ∈ G, y e * (around G y e.1 - y e + (around G y e.2 - y e))) =
      2 * adjacent G y := by
  have hv := incidence_sum hg (fun v i => y i * around G y v)
  have hu (v : V) :
      (∑ i ∈ incident G v, y i * around G y v) = (around G y v)^2 := by
    rw [← sum_mul, sq]
    rfl
  simp only [hu, sum_add_distrib] at hv
  simp only [adjacent, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sq]
  linarith

theorem handshaking (hg : simple G) (hr : regular G d) :
    (Fintype.card V : ℝ) * (d : ℝ) = 2 * (G.card : ℝ) := by
  unfold regular at hr
  simpa [hr] using degree_sum_real hg

private theorem loops (hg : simple G) (hr : regular G d) (hs : S ⊆ G)
    (hp : (S.card : ℝ) = (G.card : ℝ) * p) :
    (∑ v, (degree S v : ℝ) * ((degree S v : ℝ) - 1) / 2) =
      (G.card : ℝ) * ((d : ℝ) - 1) * p^2 + adjacent G (residual S p) := by
  let y := residual S p
  have h (v : V) :
      (degree S v : ℝ) * ((degree S v : ℝ) - 1) / 2 =
      (around G y v)^2 / 2 + ((d : ℝ)*p-1/2) * around G y v +
        (d : ℝ)*p*((d : ℝ)*p-1)/2 := by
    unfold y
    rw [around_residual hs, hr v]
    ring
  have hz := around_zero hg (residual_sum hs hp)
  rw [sum_congr rfl (fun v _ => h v)]
  simp only [y, sum_add_distrib, div_eq_mul_inv, ← sum_mul, ← mul_sum, hz,
    sum_const, nsmul_eq_mul, card_univ, adjacent, residual_square hs hp]
  linear_combination (p*((d : ℝ)*p-1)/2) * handshaking hg hr

private theorem blocked_sites (hg : simple G) (hr : regular G d) (hs : S ⊆ G)
    (hp : (S.card : ℝ) = (G.card : ℝ) * p) :
    let y := residual S p
    let l := (d : ℝ) - 1
    (∑ e ∈ G \ S, ways S e) =
      (G.card : ℝ)*((1-p)*l^2*p^2) -
      l*p * (2 * adjacent G y) + (1-p) * (∑ e ∈ G, outer G y e) -
      ∑ e ∈ G, y e * outer G y e := by
  let y := residual S p
  let l := (d : ℝ) - 1
  let b (e : V × V) := around G y e.1 - y e + (around G y e.2 - y e)
  have h (e : V × V) :
      (if e ∉ S then ways S e else 0) =
        (1-p)*l^2*p^2 + (1-p)*l*p*b e - (l*p)^2 * y e - l*p*(y e*b e)
        + (1-p)*outer G y e - y e * outer G y e := by
    unfold l b outer y ways
    rw [around_residual hs, around_residual hs, hr e.1, hr e.2]
    by_cases he : e ∈ S <;> simp [he, residual] <;> ring
  have h0 : (∑ e ∈ G, y e) = 0 := residual_sum hs hp
  have h1 : (∑ e ∈ G, b e) = 0 := outer_linear hg hr h0
  have h2 : (∑ e ∈ G, y e*b e) = 2 * adjacent G y := outer_quadratic hg y
  rw [show G \ S = G.filter (fun e => e ∉ S) by ext; simp, sum_filter,
    sum_congr rfl (fun e _ => h e)]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
    h0, h1, h2, mul_zero, add_zero, sub_zero]
  unfold y l
  ring

/-- Centred expansion of the bad-pair count before subtracting its mean. See `eq:central`. -/
theorem centeredCount (G S : Finset (V × V)) (d : ℕ) (p : ℝ) (hg : simple G)
    (hr : regular G d) (hs : S ⊆ G) (hp : (S.card : ℝ) = (G.card : ℝ) * p) :
    let y := residual S p
    let l := (d : ℝ) - 1
    blocked G S = (G.card : ℝ) * (l*p^2 + (1-p)*l^2*p^2) +
      (1-2*l*p) * adjacent G y + (1-p) * (∑ e ∈ G, outer G y e) -
      ∑ e ∈ G, y e * outer G y e := by
  unfold blocked
  rw [loops hg hr hs hp, blocked_sites hg hr hs hp]
  ring

end EdgeOrders
