module

public import BranchOrder.Product

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace BranchOrder


open Cardinal TopologicalSpace

/-- Choose distinct representatives by avoiding the preceding initial segment. -/
theorem representatives {ι X : Type} (S : ι → Set X) (large : ∀ i, #ι ≤ #(S i)) :
    ∃ f : ι → X, Injective f ∧ ∀ i, f i ∈ S i := by
  obtain ⟨ord, wf, init⟩ := exists_ord_eq_type_lt ι
  have step (i : ι) (g : ∀ j, j < i → X) :
      ∃ x ∈ S i, ∀ j, ∀ hj : j < i, g j hj ≠ x := by
    let h : Iio i → X := fun j => g j j.2
    have less : #(range h) < #(S i) :=
      (mk_range_le.trans_lt (mk_Iio_lt i init)).trans_le (large i)
    obtain ⟨x, hx, out⟩ := not_subset.mp (fun sub => less.not_ge (mk_le_mk_of_subset sub))
    exact ⟨x, hx, fun j hj eq => out ⟨⟨j, hj⟩, eq⟩⟩
  let next : ∀ i : ι, (∀ j, j < i → X) → X := fun i g => (step i g).choose
  let f : ι → X := wellFounded_lt.fix (C := fun _ : ι => X) next
  have prop (i : ι) : f i ∈ S i ∧ ∀ j, j < i → f j ≠ f i := by
    have e : f i = next i (fun j _ => f j) := WellFounded.fix_eq wellFounded_lt next i
    rw [e]
    exact (step i (fun j _ => f j)).choose_spec
  refine ⟨f, ?_, fun i => (prop i).1⟩
  intro i j e
  rcases lt_trichotomy i j with l | eq | l
  · exact ((prop j).2 i l e).elim
  · exact eq
  · exact ((prop i).2 j l e.symm).elim

/-- Family of all closed uncountable subsets of a space. -/
abbrev LargeClosed (X : Type) [TopologicalSpace X] :=
  {s : Set X // IsClosed s ∧ ¬ s.Countable}

theorem family_card (X : Type) [TopologicalSpace X] [SecondCountableTopology X] :
    #(LargeClosed X × Bool) ≤ 𝔠 := by
  obtain ⟨b, count, _, base⟩ := exists_countable_basis X
  let code (s : LargeClosed X) : Set b := {t | t.val ⊆ s.valᶜ}
  have mono {s t : LargeClosed X} (e : code s = code t) : t.val ⊆ s.val := by
    intro x h
    by_contra nx
    obtain ⟨u, hu, xu, sub⟩ := base.isOpen_iff.mp s.2.1.isOpen_compl x nx
    have mem : (⟨u, hu⟩ : b) ∈ code t := e ▸ (show (⟨u, hu⟩ : b) ∈ code s from sub)
    exact (show u ⊆ t.valᶜ from mem) xu h
  have inj : Injective code := fun s t e => Subtype.ext ((mono e.symm).antisymm (mono e))
  have small : #(LargeClosed X) ≤ 𝔠 := by
    apply (mk_le_of_injective inj).trans
    have := count.to_subtype
    rw [mk_set, ← two_power_aleph0]
    exact power_le_power_left (by norm_num) mk_le_aleph0
  have bsmall : #Bool ≤ 𝔠 := mk_le_aleph0.trans aleph0_le_continuum
  rw [mk_prod, lift_id, lift_id]
  exact (mul_le_mul' small bsmall).trans_eq (mul_eq_self aleph0_le_continuum)

theorem closed_card (s : LargeClosed (ℝ × ℝ)) : 𝔠 ≤ #s.val := by
  obtain ⟨f, h, _, inj⟩ := s.2.1.exists_nat_bool_injection_of_not_countable s.2.2
  have e : #(ℕ → Bool) ≤ #s.val :=
    mk_le_of_injective (inj.codRestrict (fun x => h (mem_range_self x)))
  simpa only [mk_arrow, lift_id, mk_bool, mk_nat, two_power_aleph0] using e

/-- A simultaneous choice of both colors in all large closed sets. See `lem:plane`. -/
theorem plane : ∃ B : Set (ℝ × ℝ), Bernstein B := by
  let S : (LargeClosed (ℝ × ℝ) × Bool) → Set (ℝ × ℝ) := fun a => a.1.val
  obtain ⟨f, inj, h⟩ := representatives S (fun a => (family_card _).trans (closed_card a.1))
  refine ⟨range (fun s => f (s, true)), ?_⟩
  intro s cl big
  let t : LargeClosed (ℝ × ℝ) := ⟨s, cl, big⟩
  refine ⟨⟨f (t, true), h (t, true), t, rfl⟩, f (t, false), h (t, false), ?_⟩
  rintro ⟨a, e⟩
  exact Bool.noConfusion (congrArg Prod.snd (inj e))

end BranchOrder
