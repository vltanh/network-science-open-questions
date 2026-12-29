module

public import EdgePoles.Witness

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgePoles

variable {V : Type}

private def coord (i : V) : V → ℂ := fun j => if j = i then 1 else 0

private theorem isolate [Fintype V] (a : V → ℂ) (ha : Function.Injective a)
    (U : Submodule ℂ (V → ℂ)) (hd : ∀ x ∈ U, diag a x ∈ U)
    (x : V → ℂ) (hx : x ∈ U) (i : V) (hi : x i ≠ 0) : coord i ∈ U := by
  have hb (s : Finset V) (hs : i ∉ s) :
      ∃ y ∈ U, y i ≠ 0 ∧ ∀ j ∈ s, y j = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨x, hx, hi, by simp⟩
    | @insert j s _ ih =>
      obtain ⟨hne, hn⟩ := not_or.mp (mt mem_insert.mpr hs)
      obtain ⟨y, hy, hyi, hys⟩ := ih hn
      refine ⟨diag a y - a j • y, U.sub_mem (hd y hy) (U.smul_mem _ hy), ?_, ?_⟩
      · simpa [diag, sub_mul] using mul_ne_zero (sub_ne_zero.mpr (ha.ne hne)) hyi
      intro k hk
      rcases mem_insert.mp hk with rfl | hk
      · simp [diag]
      · simp [diag, hys k hk]
  obtain ⟨y, hy, hyi, hys⟩ := hb (univ.erase i) (notMem_erase _ _)
  convert U.smul_mem (y i)⁻¹ hy using 1
  funext j
  by_cases hj : j = i
  · simp [coord, hj, hyi]
  · simp [coord, hj, hys j (by simp [hj])]

/-- Diagonal separation forces irreducibility. See `thm:simple`. -/
theorem simple {I : Type} [Fintype I] (w a : I → ℂ)
    (hw : ∀ i, w i ≠ 0) (ha : Function.Injective a) : SimplePair w a := by
  intro U hf hd
  by_cases hb : U = ⊥
  · exact .inl hb
  right
  obtain ⟨x, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  have hc := isolate a ha U hd x hx i hi
  have he : action w (coord i) + coord i = fun _ => w i := by
    funext j
    simp [action, coord]
  have hu := he ▸ U.add_mem (hf _ hc) hc
  have hall (j : I) := isolate a ha U hd (fun _ => w i) hu j (hw i)
  refine top_unique fun y _ => ?_
  have hy : (∑ j, y j • coord j) = y := by
    funext k
    simp [coord]
  exact hy ▸ U.sum_mem (fun j _ => U.smul_mem (y j) (hall j))

/-- The weight sum distinguishes representations. See `thm:separate`. -/
theorem separate {I : Type} [Fintype I] (w w' : I → ℂ)
    (hw : (∑ i, w i) ≠ 0) (hne : (∑ i, w i) ≠ ∑ i, w' i) :
    ¬ ∃ e : (I → ℂ) ≃ₗ[ℂ] (I → ℂ), ∀ x, e (action w x) = action w' (e x) := by
  rintro ⟨e, h⟩
  let u : I → ℂ := fun _ => 1
  have hu : action w u = ((∑ i, w i) - 1) • u := by
    funext j
    simp [action, u]
  have he := h u
  rw [hu, map_smul] at he
  have hv (i : I) : (∑ j, w j) * e u i = ∑ j, w' j * e u j := by
    have ht := congrFun he i
    simpa [action, sub_mul] using ht
  obtain ⟨i, hi⟩ : ∃ i, e u i ≠ 0 := by
    by_contra! hz
    have h0 : u = 0 := e.injective ((funext hz).trans e.map_zero.symm)
    apply hw
    exact sum_eq_zero fun j _ => by
      have ht := congrFun h0 j
      simp [u] at ht
  have hall (j : I) : e u j = e u i := mul_left_cancel₀ hw ((hv j).trans (hv i).symm)
  apply hne
  apply mul_right_cancel₀ hi
  calc
    _ = _ := hv i
    _ = _ := by rw [sum_mul]; exact sum_congr rfl fun j _ => by rw [hall j]

end EdgePoles
