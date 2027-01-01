module

public import Pendant.Moment

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Pendant

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
lemma mem_layer {A : Finset V} {r : ℕ} : A ∈ layer V r ↔ A.card = r := by
  simp [layer]

private def exchange (i j : V) (A : Finset V) :=
  if j ∈ A then A else insert j (A.erase i)

omit [Fintype V] in
private lemma exchange_mem (i j : V) (A : Finset V) (h : i ∈ A) :
    j ∈ exchange i j A ∧ (exchange i j A).card = A.card ∧
      exchange j i (exchange i j A) = A := by
  by_cases hj : j ∈ A
  · simp [exchange, hj, h]
  have hji : j ≠ i := fun e => hj (e.symm ▸ h)
  have hje : j ∉ A.erase i := fun p => hj (mem_of_mem_erase p)
  have hp : 0 < A.card := card_pos.mpr ⟨i,h⟩
  simp [exchange, hj, hji.symm, hje, card_erase_of_mem h, Nat.sub_add_cancel hp, insert_erase h]

private lemma exchange_sum (r : ℕ) (f : Finset V → ℝ) (i j : V) :
    (∑ A ∈ (layer V r).filter (fun A => i ∈ A), f (exchange i j A)) =
    ∑ A ∈ (layer V r).filter (fun A => j ∈ A), f A := by
  have aux (x y : V) (A : Finset V)
      (ha : A ∈ (layer V r).filter (fun A => x ∈ A)) :
      exchange x y A ∈ (layer V r).filter (fun A => y ∈ A) ∧
        exchange y x (exchange x y A) = A := by
    obtain ⟨hA,hx⟩ := mem_filter.mp ha
    obtain ⟨hy,hc,he⟩ := exchange_mem x y A hx
    exact ⟨mem_filter.mpr ⟨mem_layer.mpr (hc.trans (mem_layer.mp hA)), hy⟩,he⟩
  exact sum_nbij' (exchange i j) (exchange j i) (fun A ha => (aux i j A ha).1)
    (fun A ha => (aux j i A ha).1) (fun A ha => (aux i j A ha).2)
    (fun A ha => (aux j i A ha).2) fun _ _ => rfl

lemma moveEnergy_symm (r : ℕ) (f : Finset V → ℝ) (i j : V) :
    moveEnergy r f i j = moveEnergy r f j i := by
  have aux (x y : V) (A : Finset V)
      (ha : A ∈ (layer V r).filter (fun A => x ∈ A ∧ y ∉ A)) :
      exchange x y A ∈ (layer V r).filter (fun A => y ∈ A ∧ x ∉ A) ∧
        exchange y x (exchange x y A) = A := by
    obtain ⟨hA,hx,hy⟩ := mem_filter.mp ha
    obtain ⟨hj,hc,he⟩ := exchange_mem x y A hx
    have hxy : x ≠ y := fun e => hy (e ▸ hx)
    exact ⟨mem_filter.mpr ⟨mem_layer.mpr (hc.trans (mem_layer.mp hA)), hj,
      by simp [exchange,hy,hxy]⟩,he⟩
  apply sum_nbij' (exchange i j) (exchange j i) (fun A ha => (aux i j A ha).1)
    (fun A ha => (aux j i A ha).1) (fun A ha => (aux i j A ha).2)
    (fun A ha => (aux j i A ha).2)
  intro A ha
  have hj := (mem_filter.mp ha).2.2
  have hi := (mem_filter.mp (aux i j A ha).1).2.2
  have h₁ : insert j (A.erase i) = exchange i j A := by simp [exchange,hj]
  have h₂ : insert i ((exchange i j A).erase j) = A := by
    calc
      _ = exchange j i (exchange i j A) := (ite_eq_right hi).symm
      _ = A := (aux i j A ha).2
  rw [h₁,h₂]
  ring

lemma moveEnergy_self (r : ℕ) (f : Finset V → ℝ) (i : V) : moveEnergy r f i i = 0 := by
  simp [moveEnergy]

private lemma tagged_sq (r : ℕ) (f : Finset V → ℝ) (i : V) :
    tagged r f i ^ 2 = ∑ A ∈ (layer V r).filter (fun A => i ∈ A), f A ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

lemma tagged_edge (r : ℕ) (f : Finset V → ℝ) (i j : V) :
    (tagged r f i - tagged r f j)^2 ≤ moveEnergy r f i j := by
  let S := (layer V r).filter (fun A => i ∈ A)
  have hl : ∑ A : S, f A ^ 2 = tagged r f i ^ 2 := by
    rw [tagged_sq]
    exact sum_attach S (fun A => f A ^ 2)
  have hr : ∑ A : S, f (exchange i j A) ^ 2 = tagged r f j ^ 2 := by
    rw [tagged_sq]
    exact (sum_attach S (fun A => f (exchange i j A) ^ 2)).trans
      (exchange_sum r (fun A => f A ^ 2) i j)
  apply (fiber (fun A : S => f A) (fun A => f (exchange i j A)) _ _
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hl hr).trans
  rw [show (∑ A : S, (f A - f (exchange i j A))^2) =
    ∑ A ∈ S, (f A - f (exchange i j A))^2 from
    sum_attach S (fun A => (f A - f (exchange i j A))^2)]
  apply le_of_eq
  simp only [S,moveEnergy,sum_filter]
  exact sum_congr rfl fun A _ => by
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> simp [exchange,hi,hj]

lemma tagged_energy (G : SimpleGraph V) (r : ℕ) (f : Finset V → ℝ) :
    vertexEnergy G (tagged r f) ≤ exclusionEnergy G r f := by
  unfold vertexEnergy exclusionEnergy
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  by_cases hij : G.Adj i j
  · simpa only [ite_eq_left hij] using tagged_edge r f i j
  · simp [hij]

lemma tagged_mass (r : ℕ) (f : Finset V → ℝ) (d : V → ℝ) :
    (∑ i, d i * tagged r f i ^ 2) = ∑ A ∈ layer V r, (∑ i ∈ A, d i) * f A ^ 2 := by
  simp_rw [tagged_sq, sum_filter, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  simp_rw [mul_ite, mul_zero, Fintype.sum_ite_mem, sum_mul]

/-- The occupation norms contract the Dirichlet form and recover both quadratic masses.
See `lem:occupation`. -/
theorem occupation {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (f : Finset V → ℝ) :
    vertexEnergy G (tagged r f) ≤ exclusionEnergy G r f ∧
    (∑ i, tagged r f i ^ 2) = r * (∑ A ∈ layer V r, f A ^ 2) ∧
    (∑ i, (G.degree i : ℝ) * tagged r f i ^ 2) = exclusionCost G r f 0 := by
  refine ⟨tagged_energy G r f, ?_, ?_⟩
  · have h := tagged_mass r f (fun _ => 1)
    simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at h
    rw [h,mul_sum]
    exact sum_congr rfl fun A hA => by rw [mem_layer.mp hA]
  · simpa only [exclusionCost,occupiedDegree,sub_zero] using
      tagged_mass r f (fun i => (G.degree i : ℝ))

end Pendant
