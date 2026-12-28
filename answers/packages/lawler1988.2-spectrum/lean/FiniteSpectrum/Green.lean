module

public import FiniteSpectrum.Span

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiniteSpectrum

variable {X : Type} [Fintype X] {P : Kernel X} {μ : X → ℝ} {G : X → X → ℝ}

/-- Apply the strict maximum principle to a Green column. `lem:column` -/
theorem column {X : Type} [Fintype X] {P : Kernel X} {μ : X → ℝ} {G : X → X → ℝ}
    (hp : Stationary P μ) (hG : Green P μ G) {x y : X} (hne : x ≠ y) :
    G x y < G y y := by
  obtain ⟨a,_,ha⟩ := univ.exists_max_image (fun z => G z y) ⟨y,mem_univ _⟩
  have strict (b : X) (hb : ∀ z, G z y ≤ G b y) : b = y := by
    by_contra hby
    have hm := hp.mono (f := fun z => G z y) (g := fun _ => G b y) hb b
    rw [hp.const] at hm
    have hc := hG.cols b y
    rw [spot, ite_eq_right hby] at hc
    linarith [hp.pos y]
  have h := strict a (fun z => ha z (mem_univ _))
  subst a
  exact lt_of_not_ge fun h => hne (strict x (fun z => (ha z (mem_univ _)).trans h))

/-- Compare two rows on a set with the Green trace. `lem:green` -/
theorem greenSpan {X : Type} [Fintype X] {P : Kernel X} {μ g : X → ℝ}
    {G : X → X → ℝ} (hp : Stationary P μ) (hG : Green P μ G)
    (hg : Binary g) (x y : X) :
    let f := fun a => ∑ z, g z * G a z
    f x - f y ≤ tr G ∧ (2 < Fintype.card X → f x - f y < tr G) := by
  have h (z : X) : g z * G x z + (1-g z) * G y z ≤ G z z := by
    have ub (b : X) : G b z ≤ G z z := by
      by_cases h : b = z
      · rw [h]
      · exact (column hp hG h).le
    rcases hg z with hx|hx <;> simp [hx, ub]
  have e : (∑ z, g z * G x z) - (∑ z, g z * G y z) =
      ∑ z, (g z * G x z + (1-g z) * G y z) := by
    simp only [sub_mul, one_mul, sum_add_distrib, sum_sub_distrib, hG.rows]
    ring
  dsimp only
  rw [e]
  refine ⟨sum_le_sum (fun z _ => h z), fun hn => ?_⟩
  have hc : ({x,y} : Finset X).card < (univ : Finset X).card := by
    rw [card_univ]
    have hu := card_insert_le x ({y} : Finset X)
    rw [card_singleton] at hu
    exact hu.trans_lt hn
  obtain ⟨z,hz,he⟩ := exists_mem_notMem_of_card_lt_card hc
  simp only [mem_insert, mem_singleton, not_or] at he
  apply sum_lt_sum (fun z _ => h z)
  refine ⟨z,hz,?_⟩
  rcases hg z with h₀|h₁
  · simpa [h₀] using column hp hG (Ne.symm he.2)
  · simpa [h₁] using column hp hG (Ne.symm he.1)

lemma greenCut (hp : Stationary P μ) (hG : Green P μ G) {g : X → ℝ} (hg : Binary g) :
    energy P μ g (fun a => ∑ z, g z * G a z) = spread μ g := by
  have h (x : X) : (∑ z, g z * G x z) - P (fun a => ∑ z, g z * G a z) x =
      g x - avg μ g := by
    rw [hp.sum (fun z a => g z * G a z)]
    simp only [hp.mul, ← sum_sub_distrib, ← mul_sub, hG.cols]
    simp only [mul_sub, sum_sub_distrib]
    simp [spot, avg, mul_comm]
  have e (x : X) : g x * (g x - avg μ g) = g x * (1 - avg μ g) := by
    rcases hg x with hx|hx <;> simp [hx]
  unfold energy spread
  simp only [h,e,← mul_assoc,← sum_mul]
  rfl

/-- Bound the reciprocal cut ratio by the Green trace. `thm:kemeny` -/
theorem kemeny {X : Type} [Fintype X] {P : Kernel X} {μ : X → ℝ}
    {G : X → X → ℝ} {k : ℝ} (hp : Stationary P μ) (hG : Green P μ G)
    (hk : exactCut P μ k) :
    1 ≤ k * tr G ∧ (2 < Fintype.card X → 1 < k * tr G) := by
  obtain ⟨g,hg,hs,he⟩ := hk.2
  let f := fun a => ∑ z, g z * G a z
  let : Nonempty X := by
    by_contra! h
    have h' := hp.norm
    simp at h'
  obtain ⟨x,_,hx⟩ := univ.exists_max_image f univ_nonempty
  obtain ⟨y,_,hy⟩ := univ.exists_min_image f univ_nonempty
  have h := spanBound hp hg (f := f) (L := f x - f y) (fun u v =>
    sub_le_sub (hx u (mem_univ _)) (hy v (mem_univ _)))
  have hfl : 0 < energy P μ g g := by
    by_contra! hneg
    have hzero := le_antisymm hneg (hp.flow hg)
    rw [hzero, mul_zero] at h
    exact hs.not_ge ((greenCut hp hG hg).symm.le.trans h)
  have h₁ : 1 ≤ k * (f x - f y) := by
    rw [show energy P μ g f = _ from greenCut hp hG hg, ← he, mul_left_comm,
      ← mul_assoc] at h
    exact (mul_le_mul_iff_left₀ hs).mp (by rwa [one_mul])
  have hk0 := pos_of_mul_pos_left (he.trans_gt hfl) hs.le
  obtain ⟨ha,hb⟩ := greenSpan hp hG hg x y
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_left ha hk0.le),
    fun hn => h₁.trans_lt (mul_lt_mul_of_pos_left (hb hn) hk0)⟩

/-- Locate a reciprocal spectral point from the trace bound. `lem:disk` -/
theorem disk {d : ℕ} (hd : 0 < d) (a b : Fin d → ℝ) {k : ℝ}
    (hk : 0 < k) (hne : ∀ i, 0 < (a i)^2 + (b i)^2)
    (htr : 1 ≤ k * ∑ i, a i / ((a i)^2 + (b i)^2)) :
    ∃ i, (a i)^2 + (b i)^2 ≤ d * k * a i ∧
      (1 < k * ∑ j, a j / ((a j)^2 + (b j)^2) →
        (a i)^2 + (b i)^2 < d * k * a i) := by
  let u := fun i => a i / ((a i)^2 + (b i)^2)
  obtain ⟨i,_,hi⟩ := univ.exists_max_image u ⟨⟨0,hd⟩,mem_univ _⟩
  have h := sum_le_sum (s := univ) (fun j _ => hi j (mem_univ _))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hr := mul_le_mul_of_nonneg_left h hk.le
  dsimp [u] at hr
  rw [← mul_assoc, mul_comm k (d:ℝ), ← mul_div_assoc] at hr
  exact ⟨i, (one_le_div (hne i)).mp (htr.trans hr),
    fun hs => (one_lt_div (hne i)).mp (hs.trans_le hr)⟩

end FiniteSpectrum
