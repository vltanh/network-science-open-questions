module

public import CliqueSubdivisions.Concentration

/-! Comparison of joint orthants under independent and fixed edge counts. -/

@[expose] public section

namespace CliqueSubdivisions

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {n k : ℕ}

section Finite

variable {Ω : Type} [Fintype Ω] {w : Ω → ℝ} {A B : Ω → Prop}

theorem prob_nonneg (hw : ∀ x, 0 ≤ w x) (E : Ω → Prop) : 0 ≤ prob w E := by
  unfold prob
  exact sum_nonneg fun x _ => ite_nonneg (hw x) le_rfl

theorem prob_mono (hw : ∀ x, 0 ≤ w x) (h : ∀ x, A x → B x) :
    prob w A ≤ prob w B := by
  apply sum_le_sum
  intro x _
  have := hw x
  specialize h x
  split_ifs <;> first | assumption | exact le_rfl | tauto

theorem prob_one (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1) (E : Ω → Prop) :
    prob w E ≤ 1 := by
  rw [← h1]
  apply sum_le_sum
  intro x _
  split
  · exact le_rfl
  · exact hw x

theorem prob_not (h1 : ∑ x, w x = 1) (E : Ω → Prop) :
    prob w (fun x => ¬ E x) = 1 - prob w E := by
  unfold prob
  rw [← h1,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  split_ifs <;> simp_all

theorem prob_union {ι : Type} (hw : ∀ x, 0 ≤ w x) (I : Finset ι) (R : ι → Ω → Prop)
    (h : ∀ x, A x → ¬ B x → ∃ i ∈ I, R i x) :
    prob w A ≤ prob w B + ∑ i ∈ I, prob w (R i) := by
  unfold prob
  rw [sum_comm (s := I),← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have hR : ∀ i ∈ I, 0 ≤ if R i x then w x else 0 := fun _ _ =>
    ite_nonneg (hw x) le_rfl
  by_cases ha : A x
  · rw [ite_eq_left ha]
    by_cases hb : B x
    · rw [ite_eq_left hb]
      exact le_add_of_nonneg_right (sum_nonneg hR)
    rw [ite_eq_right hb,zero_add]
    obtain ⟨i,hi,hix⟩ := h x ha hb
    simpa only [ite_eq_left hix] using single_le_sum hR hi
  · rw [ite_eq_right ha]
    exact add_nonneg (ite_nonneg (hw x) le_rfl) (sum_nonneg hR)

theorem prob_add (hw : ∀ x, 0 ≤ w x) {C : Ω → Prop}
    (h : ∀ x, A x → ¬ B x → C x) : prob w A ≤ prob w B + prob w C := by
  simpa using prob_union (A := A) (B := B) hw {()} (fun _ => C)
    (fun x hx hn => ⟨(),by simp,h x hx hn⟩)

theorem prob_sq_bound (hw : ∀ x, 0 ≤ w x) (X : Ω → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    prob w (fun x => δ ≤ |X x|) ≤ (∑ x, w x * X x ^ 2) / δ^2 := by
  rw [le_div_iff₀ (by positivity : 0 < δ^2),prob,sum_mul]
  apply sum_le_sum
  intro x _
  split
  next h =>
    apply mul_le_mul_of_nonneg_left _ (hw x)
    simpa only [sq_abs] using pow_le_pow_left₀ hδ.le h 2
  next => rw [zero_mul]; exact mul_nonneg (hw x) (sq_nonneg _)

theorem mixture_le (hw : ∀ x, 0 ≤ w x) (C : Ω → Prop) (F G : Ω → ℝ)
    (hF : ∀ x, F x ≤ 1) (hG : ∀ x, 0 ≤ G x) (h : ∀ x, ¬ C x → F x ≤ G x) :
    (∑ x, w x * F x) ≤ (∑ x, w x * G x) + prob w C := by
  unfold prob
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases hc : C x
  · rw [ite_eq_left hc]
    exact (mul_le_of_le_one_right (hw x) (hF x)).trans
      (le_add_of_nonneg_left (mul_nonneg (hw x) (hG x)))
  · rw [ite_eq_right hc,add_zero]
    exact mul_le_mul_of_nonneg_left (h x hc) (hw x)

end Finite

theorem host_mono : Monotone (host (n := n)) := by
  rintro S T h x y ⟨hn,e,he,heq⟩
  exact ⟨hn,e,h he,heq⟩

theorem hubs_mono (D b : ℕ) : Monotone (hubs (n := n) D b) := by
  intro S T h hS
  exact hS.trans (supply_mono (host_mono h) D)

theorem byTime_of_step (hn : 0 < n) {D m : ℕ} {P : EdgeSet n → Prop} {π : Ordering n}
    {t : ℝ} (hm : rescaled n D m ≤ t) (hp : P (reveal π m)) : byTime D P π t := by
  have hex : ∃ i, P (reveal π i) := ⟨m,hp⟩
  exact ⟨Nat.find hex,⟨Nat.find_spec hex,fun _ hi => Nat.find_min hex hi⟩,
    ((rescaled_strict hn D).monotone (Nat.cast_le.mpr (Nat.find_min' hex hp))).trans hm⟩

theorem step_of_byTime (hn : 0 < n) {D m : ℕ} {P : EdgeSet n → Prop} {π : Ordering n}
    {t : ℝ} (hP : Monotone P) (hm : t ≤ rescaled n D m) (hp : byTime D P π t) :
    P (reveal π m) := by
  obtain ⟨i,hi,ht⟩ := hp
  exact hP (reveal_mono π (Nat.cast_le.mp
    ((rescaled_strict hn D).le_iff_le.mp (ht.trans hm)))) hi.1

variable {ι : Type} [Fintype ι]

theorem rare_union {Ω : ℕ → Type} [∀ n, Fintype (Ω n)] (w : ∀ n, Ω n → ℝ)
    (hw : ∀ n x, 0 ≤ w n x) (R : ι → ∀ n, Ω n → Prop)
    (hR : ∀ i, Tendsto (fun n => prob (w n) (R i n)) atTop (𝓝 0)) :
    Tendsto (fun n => prob (w n) (fun x => ∃ i, R i n x)) atTop (𝓝 0) := by
  have hu := tendsto_finsetSum (f := fun i n => prob (w n) (R i n))
    (a := fun _ => (0:ℝ)) univ (fun i _ => hR i)
  rw [sum_const_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun n => prob_nonneg (hw n) _)
  intro n
  have h := prob_union (A := fun x => ∃ i, R i n x) (B := fun _ => False)
    (hw n) univ (fun i => R i n)
    (by rintro x ⟨i,hi⟩ _; exact ⟨i,mem_univ _,hi⟩)
  simpa [prob] using h

private def deviation (D : ι → ℕ) (u δ : ι → ℝ) (x : ι → EdgeSet n) : Prop :=
  ∃ i, δ i ≤ |rescaled n (D i) (x i).card - u i|

private theorem simultaneous_concentration {D : ι → ℕ} {u : ι → ℝ}
    (hD : ∀ i, 4 ≤ D i) (hu : ∀ i, 0 < u i)
    {w : ∀ n, (ι → EdgeSet n) → ℝ} (hw : ∀ n, LabelLaw D u (w n))
    (δ : ι → ℝ) (hδ : ∀ i, 0 < δ i) :
    Tendsto (fun n => prob (w n) (deviation D u δ)) atTop (𝓝 0) := by
  apply rare_union w (fun n => (hw n).1)
    (fun i n x => δ i ≤ |rescaled n (D i) (x i).card - u i|)
  intro i
  have upper := (clock_concentration (D i) (hD i) (u i) (hu i)).div_const ((δ i)^2)
  rw [zero_div] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
    (fun n => prob_nonneg (hw n).1 _)
  intro n
  have bound := prob_sq_bound (hw n).1
    (fun x => rescaled n (D i) (x i).card - u i) (hδ i)
  have he := (hw n).2.2.2.2 i (fun k => (rescaled n (D i) k - u i)^2)
  rw [he] at bound
  exact bound

omit [Fintype ι] in
private theorem approach_left {F : (ι → ℝ) → ℝ} (hc : Continuous F) {x : ι → ℝ}
    (hx : ∀ i, 0 < x i) {z : ℝ} (hz : z < F x) :
    ∃ u : ι → ℝ, (∀ i, 0 < u i) ∧ (∀ i, u i < x i) ∧ z < F u := by
  have hc' : Continuous (fun r : ℝ => F (fun i => (1-r) * x i)) :=
    hc.comp (continuous_pi fun i => by fun_prop)
  have h := hc'.continuousAt (x := 0) |>.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hh := h.eventually_const_lt (show z < F (fun i => (1-0) * x i) by simpa)
  have h0 : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨r,⟨hr,hr'⟩,hF⟩ := ((h0.and h1).and hh).exists
  exact ⟨_,fun i => mul_pos (sub_pos.mpr hr') (hx i),fun i =>
    mul_lt_of_lt_one_left (hx i) (sub_lt_self 1 hr),hF⟩

omit [Fintype ι] in
private theorem approach_right {F : (ι → ℝ) → ℝ} (hc : Continuous F)
    (hz : ∀ x, (∃ i, x i ≤ 0) → F x = 0) {x : ι → ℝ} {z : ℝ} (h : F x < z) :
    ∃ u : ι → ℝ, (∀ i, 0 < u i) ∧ (∀ i, x i < u i) ∧ F u < z := by
  let y (i : ι) := max (x i) 0
  have he : F y = F x := by
    by_cases hh : ∃ i, x i ≤ 0
    · rw [hz x hh]
      obtain ⟨i,hi⟩ := hh
      exact hz y ⟨i,max_le hi le_rfl⟩
    push Not at hh
    have : y = x := funext fun i => max_eq_left (hh i).le
    rw [this]
  have hc' : Continuous (fun r : ℝ => F (fun i => y i + r)) :=
    hc.comp (continuous_pi fun i => by fun_prop)
  have hl := hc'.continuousAt (x := 0) |>.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hh := hl.eventually_lt_const (show F (fun i => y i + 0) < z by simpa [he])
  have h0 : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hF⟩ := (h0.and hh).exists
  exact ⟨_,fun i => add_pos_of_nonneg_of_pos (le_max_right _ _) hr,
    fun i => (le_max_left _ _).trans_lt (lt_add_of_pos_right _ hr),hF⟩

private theorem prefix_lower (D b : ι → ℕ) (hn : 0 < n) (u t δ : ι → ℝ)
    {w : (ι → EdgeSet n) → ℝ} (hw : LabelLaw D u w) (ht : ∀ i, u i + δ i ≤ t i) :
    prob w (fun x => ∀ i, hubs (D i) (b i) (x i)) ≤
      prob uniformOrder (fun π : Ordering n => ∀ i, byTime (D i) (hubs (D i) (b i)) π (t i)) +
      prob w (deviation D u δ) := by
  let A (x : ι → EdgeSet n) (π : Ordering n) :=
    ∀ i, hubs (D i) (b i) (reveal π (x i).card)
  let B (π : Ordering n) := ∀ i, byTime (D i) (hubs (D i) (b i)) π (t i)
  have cmp := mixture_le hw.1 (deviation D u δ)
    (fun x => prob uniformOrder (A x)) (fun _ => prob uniformOrder B)
    (fun x => prob_one uniform_nonneg (uniform_sum _) _)
    (fun _ => prob_nonneg uniform_nonneg _) (by
      intro x h
      apply prob_mono uniform_nonneg
      intro π hπ i
      apply byTime_of_step hn _ (hπ i)
      have hh := (abs_lt.mp (lt_of_not_ge (fun hi => h ⟨i,hi⟩))).2
      linarith [ht i])
  rw [← sum_mul,hw.2.1,one_mul] at cmp
  rw [joint_prefix hw]
  exact cmp

private theorem prefix_upper (D b : ι → ℕ) (hn : 0 < n) (u t δ : ι → ℝ)
    {w : (ι → EdgeSet n) → ℝ} (hw : LabelLaw D u w) (ht : ∀ i, t i ≤ u i - δ i) :
    prob uniformOrder (fun π : Ordering n => ∀ i, byTime (D i) (hubs (D i) (b i)) π (t i)) ≤
      prob w (fun x => ∀ i, hubs (D i) (b i) (x i)) + prob w (deviation D u δ) := by
  let A (x : ι → EdgeSet n) (π : Ordering n) :=
    ∀ i, hubs (D i) (b i) (reveal π (x i).card)
  let B (π : Ordering n) := ∀ i, byTime (D i) (hubs (D i) (b i)) π (t i)
  have cmp := mixture_le hw.1 (deviation D u δ)
    (fun _ => prob uniformOrder B) (fun x => prob uniformOrder (A x))
    (fun _ => prob_one uniform_nonneg (uniform_sum _) _)
    (fun x => prob_nonneg uniform_nonneg _) (by
      intro x h
      apply prob_mono uniform_nonneg
      intro π hπ i
      apply step_of_byTime hn (hubs_mono _ _) _ (hπ i)
      have hh := (abs_lt.mp (lt_of_not_ge (fun hi => h ⟨i,hi⟩))).1
      linarith [ht i])
  rw [← sum_mul,hw.2.1,one_mul] at cmp
  rw [joint_prefix hw]
  exact cmp

theorem joint_count_limit {ι : Type} [Fintype ι] (D b : ι → ℕ) (hD : ∀ i, 4 ≤ D i)
    (F : (ι → ℝ) → ℝ) (hc : Continuous F)
    (hz : ∀ x, (∃ i, x i ≤ 0) → F x = 0) (hpos : PositiveLaw D b F)
    (t : ℕ → ι → ℝ) (x : ι → ℝ) (ht : ∀ i, Tendsto (fun n => t n i) atTop (𝓝 (x i))) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      ∀ i, byTime (D i) (hubs (D i) (b i)) π (t n i))) atTop (𝓝 (F x)) := by
  apply tendsto_order.mpr
  constructor
  · intro z h
    by_cases hzero : ∃ i, x i ≤ 0
    · rw [hz x hzero] at h
      exact Eventually.of_forall fun n => h.trans_le (prob_nonneg uniform_nonneg _)
    push Not at hzero
    obtain ⟨u,hu,hux,hz'⟩ := approach_left hc hzero h
    obtain ⟨w,hw,hf⟩ := hpos u hu
    let δ (i : ι) := (x i - u i) / 2
    have hδ : ∀ i, 0 < δ i := fun i => half_pos (sub_pos.mpr (hux i))
    have hs := simultaneous_concentration hD hu hw δ hδ
    have h' := hf.sub hs
    rw [sub_zero] at h'
    have hl : ∀ᶠ n in atTop, ∀ i, u i + δ i < t n i :=
      eventually_all.mpr fun i => (ht i).eventually_const_lt (by unfold δ; linarith [hux i])
    filter_upwards [h'.eventually_const_lt hz',hl,eventually_gt_atTop 0] with n h1 h2 hn
    exact h1.trans_le (sub_le_iff_le_add.mpr
      (prefix_lower D b hn u (t n) δ (hw n) (fun i => (h2 i).le)))
  · intro z h
    obtain ⟨u,hu,hux,hz'⟩ := approach_right hc hz h
    obtain ⟨w,hw,hf⟩ := hpos u hu
    let δ (i : ι) := (u i - x i) / 2
    have hδ : ∀ i, 0 < δ i := fun i => half_pos (sub_pos.mpr (hux i))
    have hs := simultaneous_concentration hD hu hw δ hδ
    have h' := hf.add hs
    rw [add_zero] at h'
    have hl : ∀ᶠ n in atTop, ∀ i, t n i < u i - δ i :=
      eventually_all.mpr fun i => (ht i).eventually_lt_const (by unfold δ; linarith [hux i])
    filter_upwards [h'.eventually_lt_const hz',hl,eventually_gt_atTop 0] with n h1 h2 hn
    exact (prefix_upper D b hn u (t n) δ (hw n) (fun i => (h2 i).le)).trans_lt h1

end

end CliqueSubdivisions
