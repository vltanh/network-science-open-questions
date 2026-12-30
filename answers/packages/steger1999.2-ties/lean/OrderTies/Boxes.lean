module

public import OrderTies.Estimates

@[expose] public section
open Finset Filter
open scoped Classical
noncomputable section

namespace OrderTies

/-- The first unequal increment gives separation after the smaller tail. See `lem:ordered`. -/
theorem orderedSums {J : Type} [Fintype J] [LinearOrder J] (w : ℝ) (f g : J → ℝ)
    (hn : ∀ j, 0 ≤ g j) (h : ahead w f g) : (∑ j, f j) + w < ∑ j, g j := by
  obtain ⟨j,first,gap⟩ := h
  have split (u : J → ℝ) :
      (∑ k, u k) = (∑ k ∈ univ.filter (· < j), u k) + u j +
        ∑ k ∈ univ.filter (j < ·), u k := by
    rw [sum_filter, sum_filter, ← Fintype.sum_ite_eq j u, ← sum_add_distrib,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    rcases lt_trichotomy k j with less | eq | more
    · simp [less, less.not_gt, less.ne']
    · simp [eq]
    · simp [more, more.not_gt, more.ne]
  have eq : ∑ k ∈ univ.filter (· < j), f k = ∑ k ∈ univ.filter (· < j), g k :=
    sum_congr rfl fun k hk => first k (mem_filter.mp hk).2
  have pos : 0 ≤ ∑ k ∈ univ.filter (j < ·), g k :=
    sum_nonneg fun k _ => hn k
  rw [split f, split g, eq]
  linarith

/-- A successful experiment gives at most one hit in any closed interval of the given width. See `lem:box`. -/
theorem boxBound {I Ω J : Type} [Fintype I] [Fintype Ω] [Fintype J] [LinearOrder J]
    (p : I → ℝ) (μ base : Ω → ℝ) (Y : Ω → I → J → ℝ) (good : Ω → Prop)
    (x w B ε F : ℝ) (hb : 0 ≤ B) (cap : ∀ i, p i ≤ B)
    (hn : ∀ o, 0 ≤ μ o) (ht : ∑ o, μ o = 1)
    (steps : ∀ o, good o → ∀ i j, 0 ≤ Y o i j)
    (split : ∀ o, good o → ∀ i l, i ≠ l →
      ahead w (Y o i) (Y o l) ∨ ahead w (Y o l) (Y o i))
    (approx : F ≤ ε + ∑ i, p i * (∑ o, if hit base Y good x w o i then μ o else 0)) :
    F ≤ ε + B := by
  have uniq (o : Ω) (i l : I) (hi : hit base Y good x w o i)
      (hl : hit base Y good x w o l) : i = l := by
    obtain ⟨ho,lo,up⟩ := hi
    obtain ⟨_,lo',up'⟩ := hl
    by_contra ne
    rcases split o ho i l ne with h | h
    · linarith [orderedSums w _ _ (steps o ho l) h]
    · linarith [orderedSums w _ _ (steps o ho i) h]
  have local_bound (o : Ω) :
      ∑ i, p i * (if hit base Y good x w o i then μ o else 0) ≤ B * μ o := by
    by_cases h : ∃ i, hit base Y good x w o i
    · obtain ⟨i, hi⟩ := h
      rw [sum_eq_single_of_mem i (mem_univ i)]
      · simpa [hi] using mul_le_mul_of_nonneg_right (cap i) (hn o)
      · intro j _ hji
        have miss : ¬ hit base Y good x w o j := fun hj => hji (uniq o j i hj hi)
        simp [miss]
    · push Not at h
      simpa [h] using mul_nonneg hb (hn o)
  apply approx.trans
  apply add_le_add_right
  simp_rw [mul_sum]
  rw [sum_comm]
  exact (sum_le_sum fun o _ => local_bound o).trans (by rw [← mul_sum, ht, mul_one])

/-- A bounded change of law transfers a uniform interval bound to a pair of draws. See `lem:pair`. -/
theorem pairBound {G : Type} [Fintype G] (p u z : G → ℝ) (w C b : ℝ)
    (hp : ∀ g, 0 ≤ p g) (one : ∑ g, p g = 1) (hc : 0 ≤ C)
    (dom : ∀ g, p g ≤ C * u g) (small : ∀ x, window u z x (2*w) ≤ b) :
    ∑ g, p g * window p z (z g - w) (2*w) ≤ C * b := by
  have aux (x : ℝ) : window p z x (2*w) ≤ C * b := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (small x) hc)
    unfold window
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    split
    · exact dom i
    · simp
  calc
    _ ≤ ∑ g, p g * (C*b) :=
      sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (aux _) (hp g)
    _ = C*b := by rw [← sum_mul, one, one_mul]

/-- Specialize the representation to the inverse image of a closed interval. See `lem:window`. -/
theorem windowCap {G : Type} [Fintype G] (u z : G → ℝ) (x w B ε : ℝ)
    (hb : 0 ≤ B) (rep : represented u z w B ε) : window u z x w ≤ ε + B := by
  obtain ⟨a,b,l,p,μ,base,Y,draw,good,cap,_,hn,ht,eq,steps,split,cover⟩ := rep
  refine boxBound p μ base Y good x w B ε _ hb (fun i => (cap i).2) hn ht steps split ?_
  unfold window
  have h := cover (fun g => z g ∈ Set.Icc x (x + w))
  refine le_trans (le_trans ?_ h) (le_of_eq ?_)
  · refine sum_le_sum fun g _ => ?_
    by_cases mem : z g ∈ Set.Icc x (x+w) <;> simp [mem]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  congr 1
  refine sum_congr rfl fun o _ => ?_
  by_cases ho : good o
  · simp [hit, ho, eq o ho i]
  · simp [hit, ho]

/-- The switching criterion implies vanishing coincidence probability. See `thm:limit`. -/
theorem pairLimit {G : ℕ → Type} [∀ n, Fintype (G n)]
    (p u z : ∀ n, G n → ℝ) (w : ℕ → ℝ) (C : ℝ) (hc : 0 < C)
    (hp : ∀ᶠ n in atTop, ∀ g, 0 ≤ p n g)
    (ht : ∀ᶠ n in atTop, ∑ g, p n g = 1)
    (dom : ∀ᶠ n in atTop, ∀ g, p n g ≤ C * u n g)
    (rep : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, represented (u n) (z n) (2*w n) η η) :
    Tendsto (fun n => ∑ g, p n g * window (p n) (z n) (z n g - w n) (2*w n))
      atTop (nhds 0) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    filter_upwards [hp] with n hn
    apply hx.trans_le
    refine sum_nonneg fun g _ => mul_nonneg (hn g) ?_
    unfold window
    exact sum_nonneg fun k _ => by split <;> simp [hn]
  · intro x hx
    let η := x / (4*C)
    have he : 0 < η := by unfold η; positivity
    filter_upwards [hp,ht,dom,rep η he] with n hn h1 hd hr
    apply lt_of_le_of_lt (pairBound (p n) (u n) (z n) (w n) C (η+η) hn h1 hc.le hd
      (fun y => windowCap (u n) (z n) y (2 * w n) η η he.le hr))
    unfold η
    field_simp
    linarith

end OrderTies
