module

public import Triples.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Triples

variable {U V D : Type}

/-- Transport a partition through a relabelling which preserves values. -/
lemma relabel (e : U ≃ V) (a : U → ℤ) (b : V → ℤ) (T : ℤ)
    (he : ∀ i, a i = b (e i)) (h : Nonempty (Parts b T)) : Nonempty (Parts a T) := by
  obtain ⟨⟨R, hR⟩⟩ := h
  refine ⟨fun i j => R (e i) (e j), ?_, ?_⟩
  · intro i j hij
    funext u
    exact congrFun (hR.1 (e i) (e j) hij) (e u)
  · intro i
    obtain ⟨v, w, h₁, h₂, h₃, hs, hr⟩ := hR.2 (e i)
    obtain ⟨j, rfl⟩ := e.surjective v
    obtain ⟨k, rfl⟩ := e.surjective w
    refine ⟨j, k, ?_, ?_, ?_, ?_, fun u => ?_⟩
    · exact fun hij => h₁ (congrArg e hij)
    · exact fun hik => h₂ (congrArg e hik)
    · exact fun hjk => h₃ (congrArg e hjk)
    · simpa only [he] using hs
    · simp only [hr, e.injective.eq_iff]

private lemma cover [Fintype D] [Fintype V] (a : V → ℤ) (T : ℤ)
    (x y z : D → V) (hc : Fintype.card (D ⊕ D ⊕ D) = Fintype.card V)
    (hi : Function.Injective (Sum.elim x (Sum.elim y z)))
    (hs : ∀ i, a (x i) + a (y i) + a (z i) = T) :
    Nonempty (Parts a T) := by
  let e : (D ⊕ D ⊕ D) ≃ V :=
    Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi, hc⟩)
  refine relabel e.symm a (fun i => a (e i)) T (fun i => by simp) ?_
  refine ⟨fun i j => key i = key j, ?_, ?_⟩
  · intro i j h
    funext u
    simp only [h]
  · rintro (i | i | i)
    · refine ⟨.inr (.inl i), .inr (.inr i), by simp, by simp, by simp, hs i, ?_⟩
      rintro (u | u | u) <;> simp [key, eq_comm]
    · refine ⟨.inl i, .inr (.inr i), by simp, by simp, by simp, ?_, ?_⟩
      · change a (y i) + a (x i) + a (z i) = T
        rw [add_comm (a (y i)), hs]
      · rintro (u | u | u) <;> simp [key, eq_comm]
    · refine ⟨.inl i, .inr (.inl i), by simp, by simp, by simp, ?_, ?_⟩
      · change a (z i) + a (x i) + a (y i) = T
        rw [add_assoc, add_comm, hs]
      · rintro (u | u | u) <;> simp [key, eq_comm]

lemma sumIndex (n : ℕ) :
    2 * (∑ i : Fin n, (i.val : ℤ)) = (n : ℤ)*(n-1) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℤ))]
    have h := sum_range_id_mul_two (n+1)
    have h' := congrArg (fun z : ℕ => (z : ℤ)) h
    push_cast at h' ⊢
    linarith

private def shifted (k i : ℕ) := if i ≤ k then i+k else i-k-1

private def reflected (k i : ℕ) := if i ≤ k then 2*k-2*i else 4*k+1-2*i

private lemma coverOdd (p : ℕ) (c : ℤ) (k : ℕ) (hk : p = 2*k+1) :
    Nonempty (Parts (centred p c) (3*c)) := by
  let x : Fin p → Fin (3*p) := fun i => ⟨i.val, by omega⟩
  let y : Fin p → Fin (3*p) := fun i => ⟨p + shifted k i.val, by unfold shifted; split <;> omega⟩
  let z : Fin p → Fin (3*p) := fun i => ⟨2*p + reflected k i.val,
    by unfold reflected; split <;> omega⟩
  refine cover (centred p c) (3*c) x y z ?_ ?_ ?_
  · simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  · rintro (i | i | i) (j | j | j) e
    all_goals
      have h := congrArg Fin.val e
      simp only [Sum.elim_inl, Sum.elim_inr, x, y, z, shifted, reflected] at h
      simp [Fin.ext_iff]
      first | exact h | split_ifs at h <;> omega
  · intro i
    simp only [centred, x, y, z, shifted, reflected]
    split_ifs <;> omega

/-- A centered consecutive interval of odd block count has a partition. See `lem:filler`. -/
theorem filler (p : ℕ) (c : ℤ) (hp : p % 2 = 1) :
    Function.Injective (centred p c) ∧
    (∑ i, centred p c i) = (p : ℤ)*(3*c) ∧ Nonempty (Parts (centred p c) (3*c)) := by
  refine ⟨?_, ?_, coverOdd p c (p/2) (by omega)⟩
  · intro i j h
    apply Fin.ext
    unfold centred at h
    omega
  · simp only [centred, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h := sumIndex (3*p)
    push_cast at h ⊢
    have hh : 2*((3*(p : ℤ)-1)/2) = 3*(p : ℤ)-1 := by omega
    nlinarith [congrArg (fun z : ℤ => (p : ℤ)*z) hh]

end Triples
