module

public import RankTilt.Tilt
public import RankTilt.Weights

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

/-- Joint assignment bounds control any product of nonnegative one-site tests. -/
theorem squarefree {Ω I V : Type} [Fintype Ω] [Fintype V] [Nonempty V]
    (label : Ω → I → V) (w : Ω → ℝ) (y : I → V → ℝ) (K : ℝ) (U : Finset I)
    (hy : ∀ i v, 0 ≤ y i v)
    (h : ∀ a : I → V, (∑ x ∈ assigned label U a, w x) ≤ K^U.card) :
    (∑ x, w x * ∏ i ∈ U, y i (label x i)) ≤ ∏ i ∈ U, K * ∑ v, y i v := by
  let g (x : Ω) (i : ↥U) := label x i
  let f (i : ↥U) (v : V) := y i v
  rw [← sum_fiberwise univ g, prod_mul_distrib, prod_const,
    prod_subtype U (fun _ => Iff.rfl) (fun i => ∑ v, y i v)]
  change _ ≤ K^U.card * (∏ i, ∑ v, f i v)
  rw [Fintype.prod_sum, mul_sum]
  refine sum_le_sum fun b _ => ?_
  let a (i : I) := if hi : i ∈ U then b ⟨i, hi⟩ else Classical.ofNonempty
  have hs : univ.filter (fun x => g x = b) = assigned label U a := by
    ext x
    simp only [assigned, mem_filter, mem_univ, true_and]
    constructor
    · intro hh i hi
      simpa [a, hi] using (show label x i = b ⟨i,hi⟩ from congrFun hh ⟨i,hi⟩)
    intro hh
    funext i
    simpa [a, i.property, g] using hh i i.property
  calc
    _ = (∑ x ∈ univ.filter (fun x => g x = b), w x) * ∏ i, f i (b i) := by
      rw [sum_mul]
      refine sum_congr rfl fun x hx => ?_
      rw [← (mem_filter.mp hx).2, prod_subtype U (fun _ => Iff.rfl)]
    _ ≤ _ := by
      rw [hs]
      exact mul_le_mul_of_nonneg_right (h a) (prod_nonneg fun i _ => hy _ _)

/-- Joint assignment bounds imply an exponential bound on a product of local perturbations. -/
theorem rankMoment {Ω I V : Type} [Fintype Ω] [Fintype I] [Fintype V] [Nonempty V]
    (label : Ω → I → V) (w : Ω → ℝ) (y : I → V → ℝ) (K : ℝ)
    (hk : 0 ≤ K) (hy : ∀ i v, 0 ≤ y i v)
    (h : ∀ (U : Finset I) (a : I → V), (∑ x ∈ assigned label U a, w x) ≤ K^U.card) :
    (∑ x, w x * ∏ i, (1 + y i (label x i))) ≤
      Real.exp (K * ∑ i, ∑ v, y i v) := by
  calc
    _ ≤ ∏ i, (1 + K * ∑ v, y i v) :=
      product univ w (fun i x => y i (label x i)) (fun i => K * ∑ v, y i v)
        (fun U _ => squarefree label w y K U hy (h U))
    _ ≤ _ := by
      rw [mul_sum, Real.exp_sum]
      apply prod_le_prod₀
      · exact fun i _ => add_nonneg zero_le_one (mul_nonneg hk (sum_nonneg fun v _ => hy i v))
      exact fun i _ => by rw [add_comm]; exact Real.add_one_le_exp _

/-- Continuity rules out the upper branch of a simultaneous finite collection
of bounds that become strict whenever they hold. -/
private theorem finite_barrier {J : Type} [Fintype J] (f : J → ℝ → ℝ)
    (hc : ∀ j, Continuous (f j)) (h0 : ∀ j, f j 0 ≤ 0)
    (hstep : ∀ t ∈ Set.Icc (0:ℝ) 1, (∀ j, f j t ≤ 0) → ∀ j, f j t < 0)
    (b : ℝ) (hb : b ∈ Set.Icc (0:ℝ) 1) (i : J) : f i b ≤ 0 := by
  have hn : (univ : Finset J).Nonempty := ⟨i, mem_univ _⟩
  let g : ℝ → ℝ := univ.sup' hn f
  have hg : Continuous g := Continuous.finset_sup' hn (fun j _ => hc j)
  have hu (j : J) (x : ℝ) : f j x ≤ g x := by
    dsimp [g]
    rw [Finset.sup'_apply]
    exact le_sup' (fun i => f i x) (mem_univ j)
  have ht (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (h : ∀ j, f j x ≤ 0) : g x < 0 := by
    dsimp [g]
    rw [Finset.sup'_apply, sup'_lt_iff]
    exact fun j _ => hstep x hx h j
  have hinit := ht 0 ⟨le_rfl,zero_le_one⟩ h0
  by_contra! hbad
  have hp := hbad.trans_le (hu i b)
  obtain ⟨x,⟨hx,hb'⟩,he⟩ :=
    intermediate_value_Icc hb.1 hg.continuousOn ⟨hinit.le,hp.le⟩
  exact (ht x ⟨hx,hb'.trans hb.2⟩ (fun j => (hu j x).trans_eq he)).ne he

/-- Sum a weight comparison over displacements whose images are distinct. -/
private theorem displacement {Ω D : Type} [Fintype Ω] (A : Finset Ω)
    (w g : Ω → ℝ) (dest : Ω → Finset D) (move : Ω → D → Ω) (B : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hg : ∀ x, 0 ≤ g x)
    (hd : ∀ x ∈ A, B ≤ ((dest x).card : ℝ))
    (hi : Set.InjOn (fun p : (Σ _x : Ω, D) => move p.1 p.2) ↑(A.sigma dest))
    (h : ∀ x ∈ A, ∀ d ∈ dest x, w x ≤ g (move x d)) :
    B * (∑ x ∈ A, w x) ≤ ∑ x, g x := by
  rw [mul_sum]
  calc
    _ ≤ ∑ x ∈ A, ∑ _d ∈ dest x, w x := by
      refine sum_le_sum fun x hx => ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hd x hx) (hw x)
    _ ≤ _ := by
      rw [sum_sigma']
      exact sum_le_sum_of_injOn _ hi (subset_univ _)
        (fun p hp => h _ (mem_sigma.mp hp).1 _ (mem_sigma.mp hp).2)
        (fun x _ _ => hg x)

section Assignment

variable {Ω I V D : Type} [Fintype Ω] [Fintype I] [Fintype V] [Nonempty Ω]
variable {F : Ω → ℝ} {label : Ω → I → V} {K : ℝ}

private theorem assigned_zero {A : Finset Ω} {q : ℕ} (hk : 0 < K)
    (h : exchanges D label F K A q) :
    (∑ x ∈ A, tilted F 0 x) ≤ K^q := by
  obtain ⟨dest,move,B,C,y,hB,hC,hy,hd,hi,_,hc⟩ := h
  have hw := fun x => (tilted_pos F 0 x).le
  have hd' := displacement A (tilted F 0) (tilted F 0) dest move B hw hw hd hi
    (fun _ _ _ _ => by simp [tilted])
  rw [tilted_sum] at hd'
  have h1 : 1 ≤ Real.exp (C + K * ∑ i, ∑ v, y i v) :=
    Real.one_le_exp_iff.mpr
      (add_nonneg hC (mul_nonneg hk.le (sum_nonneg fun i _ => sum_nonneg fun v _ => hy i v)))
  exact le_of_mul_le_mul_left (hd'.trans (h1.trans hc.le)) hB

private theorem point_tilt (F : Ω → ℝ) (b : ℝ) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (x z : Ω) (C : ℝ) (y : I → ℝ) (hC : 0 ≤ C) (hy : ∀ i, 0 ≤ y i)
    (h : F x - F z ≤ C + ∑ i, Real.log (1 + y i)) :
    tilted F b x ≤ Real.exp C * (tilted F b z * ∏ i, (1+y i)) := by
  have hh : 0 ≤ C + ∑ i, Real.log (1 + y i) :=
    add_nonneg hC (sum_nonneg fun i _ => Real.log_nonneg (by linarith [hy i]))
  have hs := (mul_le_mul_of_nonneg_left h hb.1).trans (mul_le_of_le_one_left hh hb.2)
  have he := Real.exp_le_exp.mpr (show b*F x ≤ b*F z + (C + ∑ i, Real.log (1+y i)) by linarith)
  rw [Real.exp_add, Real.exp_add, Real.exp_sum] at he
  have hp (i) : Real.exp (Real.log (1 + y i)) = 1 + y i :=
    Real.exp_log (by linarith [hy i])
  simp_rw [hp] at he
  unfold tilted
  exact (div_le_div_of_nonneg_right he (partition_pos F b).le).trans_eq (by ring)

variable [Nonempty V]

private theorem assigned_strict {A : Finset Ω} {q : ℕ} (hk : 0 < K)
    (h : exchanges D label F K A q) (b : ℝ) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hm : ∀ (U : Finset I) (a : I → V),
      (∑ x ∈ assigned label U a, tilted F b x) ≤ K^U.card) :
    (∑ x ∈ A, tilted F b x) < K^q := by
  obtain ⟨dest,move,B,C,y,hB,hC,hy,hd,hi,h,he⟩ := h
  let g (z : Ω) := Real.exp C * (tilted F b z * ∏ i, (1+y i (label z i)))
  have hg (z) : 0 ≤ g z := mul_nonneg (Real.exp_pos _).le
    (mul_nonneg (tilted_pos _ _ _).le (prod_nonneg fun i _ => add_nonneg zero_le_one (hy _ _)))
  have hh (x : Ω) (hx : x ∈ A) (d) (hd' : d ∈ dest x) : tilted F b x ≤ g (move x d) :=
    point_tilt F b hb x _ C (fun i => y i (label (move x d) i)) hC (fun i => hy _ _)
      (h x hx d hd')
  have hsum := displacement A _ _ dest move B
    (fun _ => (tilted_pos _ _ _).le) hg hd hi hh
  apply lt_of_mul_lt_mul_left _ hB.le
  refine lt_of_le_of_lt hsum (lt_of_le_of_lt ?_ he)
  unfold g
  rw [← mul_sum, Real.exp_add]
  exact mul_le_mul_of_nonneg_left (rankMoment label (tilted F b) y K hk.le hy hm)
    (Real.exp_pos _).le

end Assignment

/-- Joint rank bounds from recoverable displacements and a continuous exponential tilt. See `eq:forced`. -/
theorem assignmentBound {Ω I V : Type} [Fintype Ω] [Fintype I] [Fintype V]
    [Nonempty Ω] [Nonempty V] (D : Type) (label : Ω → I → V) (F : Ω → ℝ) (K : ℝ)
    (hk : 0 < K)
    (h : ∀ (U : Finset I), U.Nonempty → ∀ a : I → V,
      exchanges D label F K (assigned label U a) U.card)
    (b : ℝ) (hb : b ∈ Set.Icc (0:ℝ) 1) (U : Finset I) (a : I → V) :
    (∑ x ∈ assigned label U a, tilted F b x) ≤ K^U.card := by
  let J := {s : Finset I // s.Nonempty} × (I → V)
  let mass (s : Finset I) (u : I → V) (t : ℝ) :=
    ∑ x ∈ assigned label s u, tilted F t x
  let f (i : J) (t : ℝ) := mass i.1.val i.2 t - K ^ i.1.val.card
  have hc (i : J) : Continuous (f i) :=
    (continuous_finsetSum (assigned label i.1.val i.2) (fun x _ => tilted_continuous F x)).sub
      continuous_const
  have hz (i : J) : f i 0 ≤ 0 :=
    sub_nonpos.mpr (assigned_zero hk (h i.1.val i.1.property i.2))
  have all (t : ℝ) (ht : ∀ i, f i t ≤ 0)
      (s : Finset I) (u : I → V) : mass s u t ≤ K^s.card := by
    rcases s.eq_empty_or_nonempty with h0|hn
    · simp [mass, h0, assigned, tilted_sum]
    exact sub_nonpos.mp (ht (⟨s,hn⟩,u))
  have hstep (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (hlo : ∀ i, f i t ≤ 0) (i : J) :
      f i t < 0 :=
    sub_neg.mpr (assigned_strict hk (h i.1.val i.1.property i.2) t ht (all t hlo))
  exact all b (finite_barrier f hc hz hstep b hb) U a

end RankTilt
