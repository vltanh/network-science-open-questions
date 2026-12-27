module

public import DimerLimit.Local

@[expose] public section

open Finset

namespace DimerLimit

open Real Filter Topology

variable {V W : Type*} [DecidableEq V] [Fintype V] [DecidableEq W] [Fintype W]
    {G : Edges V} {H : Edges W} {b : Finset V → ℝ} {c : Finset W → ℝ}
    {v : V} {w : W} {a r : ℕ} {B T μ δ ε : ℝ}

/-- A subcoupling of the uniform root laws with exceptional mass at most δ. -/
def Coupled (G : Edges V) (b : Finset V → ℝ) (H : Edges W) (c : Finset W → ℝ)
    (r : ℕ) (δ : ℝ) : Prop :=
  ∃ π : V → W → ℝ, (∀ v w, 0 ≤ π v w) ∧
    (∀ v, ∑ w, π v w ≤ 1 / sizeOfGraph V) ∧
    (∀ w, ∑ v, π v w ≤ 1 / sizeOfGraph W) ∧
    1 - δ ≤ ∑ v, ∑ w, π v w ∧ ∀ v w, 0 < π v w → Agree b c r G v H w

def LocalCauchy {U : ℕ → Type*} [∀ n, Fintype (U n)] [∀ n, DecidableEq (U n)]
    (G : ∀ n, Edges (U n)) (b : ∀ n, Finset (U n) → ℝ) : Prop :=
  ∀ r : ℕ, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, Coupled (G m) (b m) (G n) (b n) r δ

noncomputable def avgSite (x : V → ℝ) := (∑ v, x v) / sizeOfGraph V

omit [DecidableEq V] [DecidableEq W] in
theorem transport {π : V → W → ℝ} {x : V → ℝ} {y : W → ℝ} [Nonempty V]
    (nn : ∀ v w, 0 ≤ π v w) (row : ∀ v, ∑ w, π v w ≤ 1 / sizeOfGraph V)
    (col : ∀ w, ∑ v, π v w ≤ 1 / sizeOfGraph W) (mass : 1-δ ≤ ∑ v, ∑ w, π v w)
    (hx : ∀ v, x v ≤ 1) (hy : ∀ w, 0 ≤ y w) (he : 0 ≤ ε)
    (pair : ∀ v w, 0 < π v w → x v ≤ (1+ε) * y w) :
    avgSite x ≤ δ + (1+ε)*avgSite y := by
  have gap : (∑ v, ∑ w, π v w) - (1+ε)*avgSite y ≤ 1 - avgSite x := by
    calc
      _ ≤ ∑ v, ∑ w, (π v w - (1+ε) * (π v w * y w)) := by
        simp only [sum_sub_distrib, ← mul_sum]
        apply sub_le_sub_left
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        rw [sum_comm,avgSite,sum_div]
        apply sum_le_sum
        intro w _
        rw [← sum_mul]
        simpa only [div_eq_mul_inv,mul_comm,mul_one,one_mul] using
          (mul_le_mul_of_nonneg_right (col w) (hy w))
      _ ≤ ∑ v, (1 - x v) / sizeOfGraph V := by
        apply sum_le_sum
        intro v _
        calc
          _ ≤ ∑ w, π v w * (1-x v) := by
            apply sum_le_sum
            intro w _
            rcases (nn v w).eq_or_lt with h | h
            · simp [← h]
            linarith [mul_le_mul_of_nonneg_left (pair v w h) h.le]
          _ ≤ _ := by
            rw [← sum_mul]
            simpa only [div_eq_mul_inv,mul_comm,mul_one,one_mul] using
              mul_le_mul_of_nonneg_right (row v) (sub_nonneg.mpr (hx v))
      _ = _ := by
        rw [← sum_div,sum_sub_distrib,sub_div,avgSite]
        simp only [sum_const,card_univ,nsmul_eq_mul,mul_one]
        rw [show (Fintype.card V : ℝ) = sizeOfGraph V from rfl,div_self (size_positive V).ne']
  linarith

variable [Nonempty V] [Nonempty W]

omit [DecidableEq V] in
theorem avg_mono_le (G : Edges V) (b : Finset V → ℝ) (μ : ℝ) :
    avgSite (monoAt G b μ) ≤ 1 := by
  rw [avgSite,div_le_iff₀ (size_positive _),one_mul]
  simpa [sizeOfGraph] using
    (sum_le_sum (s := univ) fun v _ => (monoBounds G b μ v).2)

theorem mono_diff (g : Pairs G) (d : Degree G a) (h : Box G b B)
    (g' : Pairs H) (d' : Degree H a) (h' : Box H c B) (t : μ ≤ T)
    (p : Coupled G b H c r δ) :
    |avgSite (monoAt G b μ) - avgSite (monoAt H c μ)| ≤ δ + decay (loadMax a B T) r := by
  obtain ⟨π,l,u,w,m,e⟩ := p
  have cmp v z (hz : 0 < π v z) := local_ratio g d h g' d' h' t (e v z hz)
  have pos := decay_nonneg (load_pos a B T) r
  have upper := transport l u w m (fun v => (monoBounds G b μ v).2)
    (fun z => (monoBounds H c μ z).1) pos (fun v z hp => (cmp v z hp).1)
  rw [sum_comm] at m
  have lower := transport (π := fun z v => π v z) (fun z v => l v z) w u m
    (fun z => (monoBounds H c μ z).2) (fun v => (monoBounds G b μ v).1)
    pos (fun z v hp => (cmp v z hp).2)
  rw [abs_le]
  constructor
  · linarith [mul_le_of_le_one_right pos (avg_mono_le G b μ)]
  · linarith [mul_le_of_le_one_right pos (avg_mono_le H c μ)]

end DimerLimit
