module

public import FiberBound.CubicModel
public import FiberBound.Balls

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Cubic

namespace Count

open Symmetry

variable (K : Finset Corner) (x : TreeNode)

def base := K.image Prod.fst

def seats := univ.filter fun u => (x,u) ∈ K

@[simp] lemma mem_seats {K : Finset Corner} {u : Seat} {x : TreeNode} :
    u ∈ seats K x ↔ (x,u) ∈ K := by simp [seats]

lemma mem_base {K : Finset Corner} {x : TreeNode} :
    x ∈ base K ↔ (seats K x).Nonempty := by
  simp [base,Finset.Nonempty,Prod.exists]

lemma split_fibers {M : Type} [AddCommMonoid M] (f : Corner → M) :
    ∑ v ∈ K, f v = ∑ x ∈ base K, ∑ u ∈ seats K x, f (x,u) := by
  rw [← sum_fiberwise_of_maps_to (t := base K) (g := Prod.fst)
    (fun v hv => mem_image_of_mem Prod.fst hv) f]
  refine sum_congr rfl fun x _ => sum_bij (fun v _ => v.2) ?_ ?_ ?_ ?_
  · rintro ⟨y,u⟩ hv
    obtain ⟨h,rfl⟩ := mem_filter.mp hv
    exact mem_seats.mpr h
  · intro v hv w hw h
    exact Prod.ext ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm) h
  · intro u hu
    exact ⟨(x,u),mem_filter.mpr ⟨mem_seats.mp hu,rfl⟩,rfl⟩
  · intro v hv
    rw [← (mem_filter.mp hv).2]

lemma card_base : K.card = ∑ x ∈ base K, #(seats K x) := by
  simpa using split_fibers K (fun _ => (1:ℕ))

def across (i : Direction) := #((seats K x ∩ seats K (step i*x)).filter fun u => port u = i)

def incoming := (up x).elim 0 (across K x)

def doubles := #(univ.filter fun i => across K x i = 2)

lemma cross_eq (i : Direction) : across K (step i*x) i = across K x i := by
  simp [across,inter_comm]

lemma cross_zero {K : Finset Corner} {x : TreeNode} (hx : x ∉ base K) (i : Direction) :
    across K x i = 0 := by
  have h : seats K x = ∅ := not_nonempty_iff_eq_empty.mp (mt mem_base.mpr hx)
  simp [across,h]

lemma cross_cap (i : Direction) :
    across K x i ≤ #((seats K x).filter fun u => port u = i) :=
  card_le_card (filter_subset_filter _ inter_subset_left)

lemma cross_full (i : Direction) (h : across K x i = 2) : i ∈ fullPorts (seats K x) :=
  mem_filter.mpr ⟨mem_univ _,le_antisymm (port_cap _ _) (h ▸ cross_cap K x i)⟩

lemma doubles_bound : doubles K x ≤ #(fullPorts (seats K x)) :=
  card_le_card fun i hi => cross_full K x i (mem_filter.mp hi).2

lemma incoming_cap : incoming K x ≤ 2 := by
  cases hu : up x with
  | none => simp [incoming,hu]
  | some i => simpa [incoming,hu] using (cross_cap K x i).trans (port_cap _ _)

lemma incoming_full (h : incoming K x = 2) : (fullPorts (seats K x)).Nonempty := by
  cases hu : up x with
  | none => simp [incoming,hu] at h
  | some i => exact ⟨i,cross_full K x i (by simpa [incoming,hu] using h)⟩


lemma incoming_sum (f : ℕ → ℝ) (hf : f 0 = 0) :
    f (incoming K x) = ∑ i : Direction,
      if step i*x ∈ base K ∧ up x = some i then f (across K x i) else 0 := by
  have hz (j : Direction) (h : step j*x ∉ base K) : across K x j = 0 :=
    (cross_eq _ _ _).symm.trans (cross_zero h _)
  cases hu : up x with
  | none => simp [incoming,hu,hf]
  | some j =>
    rw [sum_eq_single j]
    · by_cases h : step j*x ∈ base K
      · simp [incoming,hu,h]
      · simp [incoming,hu,h,hz j h,hf]
    · intro i _ hi
      simp [Ne.symm hi]
    · simp

lemma pair_sum (f : ℕ → ℝ) (hf : f 0 = 0) :
    ∑ x ∈ base K, ∑ i : Direction, f (across K x i) =
      2 * ∑ x ∈ base K, f (incoming K x) := by
  rw [two_mul]
  simp_rw [incoming_sum K _ f hf]
  have rev : (∑ x ∈ base K, ∑ i : Direction,
      if step i*x ∈ base K ∧ up x = some i then f (across K x i) else 0) =
      ∑ x ∈ base K, ∑ i : Direction,
        if step i*x ∈ base K ∧ up x ≠ some i then f (across K (step i*x) i) else 0 := by
    convert reverse_sum (base K) (fun x i => f (across K x i)) using 1 <;> congr!
  nth_rw 1 [rev]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : step i*x ∈ base K
  · by_cases hu : up x = some i <;> simp [h,hu,cross_eq]
  · have hz := (cross_eq K x i).symm.trans (cross_zero h i)
    simp [h,hz,hf]

lemma doubles_sum :
    ∑ x ∈ base K, (doubles K x:ℝ) =
      2 * ∑ x ∈ base K, if incoming K x = 2 then (1:ℝ) else 0 := by
  simpa [doubles] using pair_sum K (fun z => if z = 2 then (1:ℝ) else 0) (by norm_num)

lemma degree (u : Seat) : induced joined K (x,u) =
    (if u+1 ∈ seats K x then 1 else 0) + (if u-1 ∈ seats K x then 1 else 0) +
    (if u ∈ seats K (step (port u)*x) then 1 else 0) := by
  have eq : K.filter (joined (x,u)) = (neigh (x,u)).filter (· ∈ K) := by
    ext w
    simp [and_comm]
  have h₁ : ∀ a : Seat, a+1 ≠ a-1 := by decide
  have h₂ := (step_ne x (port u)).symm
  rw [induced,eq,← sum_boole]
  rw [neigh,sum_insert (by simp [h₁,h₂]),sum_insert (by simp [h₂]),sum_singleton]
  simp [add_assoc]


lemma prev_count (M : Finset Seat) : #(M.filter fun u => u-1 ∈ M) = cycleCount M := by
  unfold cycleCount
  refine card_bij (fun u _ => u-1) ?_ ?_ ?_
  · intro u h
    exact mem_filter.mpr ⟨(mem_filter.mp h).2,by simpa using (mem_filter.mp h).1⟩
  · intro _ _ _ _ he
    exact sub_left_injective he
  · intro u h
    refine ⟨u+1,mem_filter.mpr ⟨(mem_filter.mp h).2,?_⟩,by simp⟩
    simpa using (mem_filter.mp h).1

lemma external_sum :
    ∑ u ∈ seats K x, (if u ∈ seats K (step (port u)*x) then (1:ℝ) else 0) =
    ∑ i, (across K x i:ℝ) := by
  rw [← sum_fiberwise (seats K x) port]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_boole,across,Nat.cast_inj]
  congr 1
  ext u
  simp only [mem_filter,mem_inter]
  constructor
  · rintro ⟨⟨h,rfl⟩,h'⟩
    exact ⟨⟨h,h'⟩,rfl⟩
  · rintro ⟨⟨h,h'⟩,rfl⟩
    exact ⟨⟨h,rfl⟩,h'⟩

lemma fiber_sum : ∑ u ∈ seats K x, induced joined K (x,u) =
    2 * (cycleCount (seats K x) : ℝ) + ∑ i, (across K x i:ℝ) := by
  simp only [degree,sum_add_distrib]
  rw [external_sum,sum_boole,sum_boole,prev_count,two_mul]
  rfl

lemma edge_sum : ∑ v ∈ K, induced joined K v =
    2 * ∑ x ∈ base K, ((cycleCount (seats K x):ℝ) + incoming K x) := by
  rw [split_fibers]
  simp only [fiber_sum,sum_add_distrib,← mul_sum]
  rw [pair_sum K (fun i => (i:ℝ)) (by simp),mul_add]


lemma finite_upper : ∑ v ∈ K, induced joined K v ≤ (27/11) * K.card := by
  have hh (x) (hx : x ∈ base K) :
      22 * ((cycleCount (seats K x):ℝ) + incoming K x) + 2 * doubles K x ≤
        27 * (#(seats K x):ℝ) + 4 * (if incoming K x = 2 then (1:ℝ) else 0) := by
    have h := single_bound _ (mem_base.mp hx) (incoming_cap K x) (doubles_bound K x)
      (incoming_full K x)
    by_cases he : incoming K x = 2
    · rw [ite_eq_left he] at h ⊢
      rw [mul_one]
      exact_mod_cast h
    · rw [ite_eq_right he] at h ⊢
      rw [mul_zero]
      exact_mod_cast h
  have hu := sum_le_sum hh
  simp only [sum_add_distrib,← mul_sum,doubles_sum] at hu
  rw [edge_sum,card_base,Nat.cast_sum,sum_add_distrib]
  linarith

def budget (m : ℕ) : ℝ := 2 * ((m:ℝ) + (m/4:ℕ))

lemma cost_bound : ∑ v ∈ K, induced joined K v ≤ ∑ x ∈ base K, budget #(seats K x) := by
  rw [edge_sum,mul_sum]
  refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact_mod_cast cell_bound _ (mem_base.mp hx) (incoming_cap K x) (incoming_full K x)

end Count

end Cubic

end FiberBound
