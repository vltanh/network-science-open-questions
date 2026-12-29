module

public import FiberBound.Tree
public import FiberBound.Extremes

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

variable {H : Type} [Fintype H]

def support (K : Finset (Vertex H)) : Finset (Base H) := K.image Prod.fst
def slice (K : Finset (Vertex H)) (x : Base H) : Finset H :=
  univ.filter (fun a => (x,a) ∈ K)

def size (K : Finset (Vertex H)) (x : Base H) : ℕ := (slice K x).card

def width (K : Finset (Vertex H)) (x : Base H) (i : H) : ℕ :=
  ((slice K x).erase i).card

def cin (K : Finset (Vertex H)) (x : Base H) : ℕ := (up x).elim 0 (width K x)

def pin (K : Finset (Vertex H)) (x : Base H) : ℕ :=
  (up x).elim 0 (fun i => width K (step i*x) i)

def childrenFull (K : Finset (Vertex H)) (k : ℕ) (x : Base H) : Finset H :=
  univ.filter fun i => step i * x ∈ support K ∧ up x ≠ some i ∧ width K x i = k

@[simp] lemma mem_slice {K : Finset (Vertex H)} {a : H} {x : Base H} :
    a ∈ slice K x ↔ (x,a) ∈ K := by simp [slice]

lemma mem_support {K : Finset (Vertex H)} {x : Base H} :
    x ∈ support K ↔ 0 < size K x := by
  rw [size, card_pos]
  simp [support, Finset.Nonempty, Prod.exists]

lemma width_zero {K : Finset (Vertex H)} {x : Base H} (hx : x ∉ support K) (i : H) :
    width K x i = 0 := by
  rw [mem_support, not_lt, Nat.le_zero] at hx
  unfold width
  exact Nat.eq_zero_of_le_zero (card_erase_le.trans hx.le)

lemma width_le (K : Finset (Vertex H)) (x : Base H) (i : H) (k : ℕ)
    (hH : Fintype.card H = k+1) : width K x i ≤ k := by
  have hs : (slice K x).erase i ⊆ univ.erase i := by
    intro a ha
    exact mem_erase.mpr ⟨(mem_erase.mp ha).1,mem_univ _⟩
  simpa [width, card_erase_of_mem (mem_univ i), hH] using card_le_card hs

lemma sum_slices {M : Type} [AddCommMonoid M] (K : Finset (Vertex H)) (f : Vertex H → M) :
    ∑ v ∈ K, f v = ∑ x ∈ support K, ∑ a ∈ slice K x, f (x,a) := by
  rw [← sum_fiberwise_of_maps_to (t := support K) (g := Prod.fst)
    (fun v hv => mem_image_of_mem Prod.fst hv) f]
  refine sum_congr rfl fun x _ => sum_bij (fun v _ => v.2) ?_ ?_ ?_ ?_
  · rintro ⟨y,a⟩ hv
    obtain ⟨h,rfl⟩ := mem_filter.mp hv
    exact mem_slice.mpr h
  · intro v hv w hw h
    exact Prod.ext ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm) h
  · intro a ha
    exact ⟨(x,a),mem_filter.mpr ⟨mem_slice.mp ha,rfl⟩,rfl⟩
  · intro v hv
    rw [← (mem_filter.mp hv).2]

lemma card_slices (K : Finset (Vertex H)) :
    K.card = ∑ x ∈ support K, size K x := by
  simpa [size] using sum_slices K (fun _ => (1 : ℕ))

lemma inside_formula (K : Finset (Vertex H)) (x : Base H) (a : H) :
    inside K (x,a) = ∑ i : H, if a ≠ i then (width K (step i*x) i : ℝ) else 0 := by
  let P := univ.filter (fun i => a ≠ i)
  let Q := fun i => (slice K (step i*x)).erase i
  have hc : (P.sigma Q).card = (K.filter (linked (x,a))).card := by
    refine card_bij (fun p _ => (step p.1*x, p.2)) ?_ ?_ ?_
    · rintro ⟨i,b⟩ h
      obtain ⟨h1,h2⟩ := mem_sigma.mp h
      exact mem_filter.mpr ⟨mem_slice.mp (mem_erase.mp h2).2,
        i,rfl,(mem_filter.mp h1).2,(mem_erase.mp h2).1⟩
    · rintro ⟨i,b⟩ _ ⟨j,c⟩ _ h
      have hij : i = j := step_injective (mul_right_cancel (congrArg Prod.fst h))
      have hbc : b = c := congrArg Prod.snd h
      subst j; subst c; rfl
    · rintro ⟨y,b⟩ h
      obtain ⟨hk,i,hy,ha,hb⟩ := mem_filter.mp h
      change y = step i * x at hy
      subst y
      exact ⟨⟨i,b⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,ha⟩,
        mem_erase.mpr ⟨hb,mem_slice.mpr hk⟩⟩,rfl⟩
  rw [inside,induced, ← hc, card_sigma, Nat.cast_sum, ← sum_filter]
  rfl

lemma degree_sum (K : Finset (Vertex H)) :
    ∑ v ∈ K, inside K v =
      ∑ x ∈ support K, ∑ i : H, (width K x i : ℝ) * width K (step i*x) i := by
  rw [sum_slices]
  refine sum_congr rfl ?_
  intro x _
  simp_rw [inside_formula]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, width]
  congr 3
  ext a
  simp [and_comm]

lemma incoming (K : Finset (Vertex H)) (x : Base H) :
    (pin K x : ℝ) * cin K x =
      ∑ i : H, if step i * x ∈ support K ∧ up x = some i then
        (width K (step i*x) i : ℝ) * width K x i else 0 := by
  cases hu : up x with
  | none => simp [pin, cin, hu]
  | some j =>
    simp only [pin, cin, hu, Option.elim_some, Option.some.injEq]
    rw [sum_eq_single j]
    · by_cases h : step j*x ∈ support K
      · simp [h]
      · simp [h, width_zero h]
    · intro i _ hi
      simp [Ne.symm hi]
    · simp

lemma edge_count (K : Finset (Vertex H)) :
    ∑ v ∈ K, inside K v = 2 * ∑ x ∈ support K, (pin K x : ℝ) * cin K x := by
  let f := fun x i => (width K (step i*x) i : ℝ) * width K x i
  rw [degree_sum, two_mul]
  simp_rw [incoming]
  nth_rw 1 [reverse_sum (support K) f]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : step i*x ∈ support K
  · by_cases hu : up x = some i <;> simp [f,h,hu,mul_comm]
  · simp [h, width_zero h]

lemma charges (K : Finset (Vertex H)) (k : ℕ) (hk : 2 ≤ k) :
    ∑ x ∈ support K, ((childrenFull K k x).card : ℝ) =
      ∑ x ∈ support K, if pin K x = k then (1:ℝ) else 0 := by
  let f := fun x i => if width K (step i*x) i = k then (1 : ℝ) else 0
  have h : ∀ x, (if pin K x = k then (1 : ℝ) else 0) =
      ∑ i : H, if step i*x ∈ support K ∧ up x = some i then f x i else 0 := by
    intro x
    cases hu : up x with
    | none => simp [pin,hu,show 0 ≠ k by omega]
    | some j =>
      rw [sum_eq_single j]
      · by_cases h : step j*x ∈ support K
        · simp [f,h,pin,hu]
        · simp [h,pin,hu,width_zero h,show 0 ≠ k by omega]
      · intro i _ hi
        simp [Ne.symm hi]
      · simp
  simp_rw [h]
  rw [reverse_sum]
  refine sum_congr rfl fun x _ => ?_
  unfold childrenFull
  simp [f, ← ite_and, and_assoc]

lemma port_full {K : Finset (Vertex H)} {x : Base H} {i : H}
    {k : ℕ} (hH : Fintype.card H = k+1) (hm : size K x ≤ k)
    (hw : width K x i = k) : slice K x = univ.erase i := by
  have h : (slice K x).erase i ⊆ univ.erase i :=
    fun _ ha => mem_erase.mpr ⟨(mem_erase.mp ha).1, mem_univ _⟩
  unfold width at hw
  rw [← eq_of_subset_of_card_le (erase_subset i (slice K x)) (hw.symm ▸ hm)]
  apply eq_of_subset_of_card_le h
  rw [hw, card_erase_of_mem (mem_univ _), card_univ, hH]
  omega

lemma permitted (K : Finset (Vertex H)) (x : Base H) (hx : x ∈ support K)
    (k : ℕ) (hH : Fintype.card H = k+1) :
    admissible k (size K x) (cin K x) (pin K x) (childrenFull K k x).card := by
  have hm := mem_support.mp hx
  by_cases hp : size K x ≤ k
  · left
    have full : ∀ i ∈ childrenFull K k x, slice K x = univ.erase i :=
      fun i hi => port_full hH hp (mem_filter.mp hi).2.2.2
    refine ⟨hm,hp,?_,?_,card_le_one.mpr ?_,?_⟩
    · cases hu : up x with
      | none => simp [cin,hu]
      | some i => exact (by simpa [cin,hu,width,size] using
          (card_erase_le (s := slice K x) (a := i)))
    · cases hu : up x with
      | none => simp [pin,hu]
      | some i => simpa [pin,hu] using width_le K (step i*x) i k hH
    · intro i hi j hj
      have e := (full i hi).symm.trans (full j hj)
      by_contra h
      have : i ∈ univ.erase j := by simp [h]
      rw [← e] at this
      simp at this
    · intro he
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro i hi
      cases hu : up x with
      | none => simp [cin,hu] at he; omega
      | some j =>
        have hij : j ≠ i := fun e => (mem_filter.mp hi).2.2.1 (by rw [hu,e])
        have hmem : j ∈ slice K x := by rw [full i hi]; simp [hij]
        have hh : (slice K x).card - 1 = (slice K x).card := by
          simpa [cin,hu,width,size,card_erase_of_mem hmem] using he
        unfold size at hm
        omega
  · have hle := card_le_univ (slice K x)
    have hc : size K x = k+1 := by unfold size at *; omega
    have ha : slice K x = univ :=
      (card_eq_iff_eq_univ _).mp (hc.trans hH.symm)
    cases hu : up x with
    | none =>
      right; right
      refine ⟨hc, by simp [cin,hu], by simp [pin,hu], ?_⟩
      exact (card_le_univ _).trans hH.le
    | some i =>
      right; left
      refine ⟨hc, ?_, ?_, ?_⟩
      · simp [cin,hu,width,ha, card_erase_of_mem (mem_univ i), hH]
      · simpa [pin,hu] using width_le K (step i*x) i k hH
      · have hsub : childrenFull K k x ⊆ univ.erase i := by
          intro j hj
          refine mem_erase.mpr ⟨?_, mem_univ _⟩
          exact fun h => (mem_filter.mp hj).2.2.1 (by rw [hu,h])
        simpa [card_erase_of_mem (mem_univ i), hH] using card_le_card hsub

lemma budget_bound (K : Finset (Vertex H)) (hne : K.Nonempty)
    (k : ℕ) (hk : 2 ≤ k) (hH : Fintype.card H = k+1)
    (u : ℝ) (hu : 0 ≤ u) (hu' : u < 1) :
    ∑ v ∈ K, inside K v < 2 * ∑ x ∈ support K, budget k u (size K x) := by
  rw [edge_count]
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  refine projected (support K) k u _ _ _ (fun x => (childrenFull K k x).card)
    hk hu hu' (fun x hx => permitted K x hx k hH) ?_ (charges K k hk)
  obtain ⟨x,hx,hmin⟩ := exists_min_image (support K) depth (hne.image _)
  refine ⟨x,hx,?_⟩
  cases hu : up x with
  | none => simp [pin,hu]
  | some i =>
    have hs : step i*x ∉ support K := by
      intro h
      have hd := hmin (step i*x) h
      have hp := (parent hu).2
      omega
    simpa [pin,hu] using width_zero hs i

lemma finiteUpper (H : Type) [Fintype H] (k : ℕ) (hk : 2 ≤ k)
    (hH : Fintype.card H = k+1) (d : ℝ) (hd : d ∈ finiteMeans H) :
    d < 2 * single k := by
  obtain ⟨K,hne,rfl⟩ := hd
  change (∑ v ∈ K, inside K v) / K.card < _
  rw [div_lt_iff₀ (by exact_mod_cast card_pos.mpr hne)]
  have hs : (k:ℝ)^2 / (k^2+1) < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  apply (budget_bound K hne k hk hH _ (by positivity) hs).trans_le
  rw [mul_assoc, card_slices, Nat.cast_sum, mul_sum _ _ (single k)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine sum_le_sum fun x _ => singleBudget k _ hk ?_
  exact (card_le_univ _).trans hH.le

end FiberBound
