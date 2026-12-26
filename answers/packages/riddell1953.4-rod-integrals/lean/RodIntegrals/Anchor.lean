module

public import RodIntegrals.Limit

/-! Cyclic shifts of fractional ranks relate the pinned and free-anchor normalizations. -/

@[expose] public section

namespace RodIntegrals

open Finset
open scoped BigOperators Classical

noncomputable section

variable {n q : ℕ}


variable {G : SimpleGraph (Fin n)} {o : Fin n} {h : Heights n} {π : Ranks n}

private theorem walk_bound (hc : Chamber G o h π) {i j : Fin n} (w : G.Walk i j) :
    (h i).val ≤ (h j).val + w.length := by
  induction w with
  | nil => simp
  | @cons i j k hij p ih =>
    have hstep : (h i).val ≤ (h j).val + 1 := (hc.2 i j hij).1
    rw [SimpleGraph.Walk.length_cons]
    omega

theorem height_bound (hG : G.Connected) (hc : Chamber G o h π) (i : Fin n) :
    0 < (h i).val ∧ (h i).val < 2 * n := by
  obtain ⟨p, hp⟩ := hG.preconnected.exists_isPath o i
  obtain ⟨w, hw⟩ := hG.preconnected.exists_isPath i o
  have hpl : p.length < n := by simpa using hp.length_lt_natCard
  have hwl : w.length < n := by simpa using hw.length_lt_natCard
  have hp' := walk_bound hc p
  have hw' := walk_bound hc w
  have hr := hc.1
  omega

private def wrap (a i : Fin n) : ℕ := if i.val + a.val < n then 0 else 1

private def shift (a o : Fin n) (π : Ranks n) (h : Heights n) : Heights n :=
  fun i => ⟨min (2 * n) ((h i).val + wrap a (π i) - wrap a (π o)), by omega⟩

private theorem shift_val (hG : G.Connected) (hc : Chamber G o h π) (a i : Fin n) :
    (shift a o π h i).val + wrap a (π o) = (h i).val + wrap a (π i) := by
  have hi := height_bound hG hc i
  simp only [shift, wrap]
  split_ifs <;> omega

private theorem rotate_ineq {x y x' y' c : ℕ} (a i j : Fin n)
    (hx : x' + c = x + wrap a i) (hy : y' + c = y + wrap a j)
    (he : x ≤ y + 1 ∧ (x = y + 1 → i < j)) :
    x' ≤ y' + 1 ∧ (x' = y' + 1 → i + a < j + a) := by
  have hrot (k : Fin n) :
      (k + a).val = if k.val + a.val < n then k.val + a.val else k.val + a.val - n := by
    rw [Fin.val_add]
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [Fin.lt_def, hrot, hrot]
  unfold wrap at hx hy
  split_ifs at hx hy ⊢ <;> omega

private theorem shift_live [NeZero n] (hG : G.Connected) (hc : Chamber G o h π) (a : Fin n) :
    Chamber G o (shift a o π h) (π.trans (Equiv.addRight a)) := by
  constructor
  · exact (Nat.add_right_cancel (shift_val hG hc a o)).trans hc.1
  · exact fun i j hij => rotate_ineq a (π i) (π j) (shift_val hG hc a i)
      (shift_val hG hc a j) (hc.2 i j hij)

private theorem shift_inj (hG : G.Connected) (o : Fin n) (π : Ranks n) (a : Fin n) :
    Set.InjOn (shift a o π) ↑(univ.filter fun h => Chamber G o h π) := by
  intro h hh h' hh' he
  funext i
  have h1 := shift_val hG (mem_filter.mp hh).2 a i
  have h2 := shift_val hG (mem_filter.mp hh').2 a i
  rw [he] at h1
  exact Fin.ext (Nat.add_right_cancel (h1.symm.trans h2))

private def atRank (G : SimpleGraph (Fin n)) (o i : Fin n) : ℝ :=
  ∑ π : Ranks n, if π o = i then
    (∑ h : Heights n, if Chamber G o h π then (1 : ℝ) else 0) else 0

private theorem shift_le (hG : G.Connected) (o i j : Fin n) : atRank G o i ≤ atRank G o j := by
  have := o.neZero
  let a : Fin n := j - i
  let e := Equiv.addRight a
  let e' : Ranks n ≃ Ranks n :=
    ⟨fun π => π.trans e, fun ρ => ρ.trans e.symm,
      by intro π; ext k; simp, by intro ρ; ext k; simp⟩
  unfold atRank
  rw [← Equiv.sum_comp e' (fun π : Ranks n => if π o = j then
    (∑ h : Heights n, if Chamber G o h π then (1 : ℝ) else 0) else 0)]
  refine sum_le_sum fun π _ => ?_
  by_cases hi : π o = i
  · have hj : e' π o = j := by
      change π o + a = j
      rw [hi]
      exact add_sub_cancel _ _
    rw [ite_eq_left hi, ite_eq_left hj, sum_boole, sum_boole, Nat.cast_le]
    refine card_le_card_of_injOn _ ?_ (shift_inj hG o π a)
    intro h hh
    exact mem_filter.mpr ⟨mem_univ _, shift_live hG (mem_filter.mp hh).2 a⟩
  · rw [ite_eq_right hi]
    split
    · exact sum_nonneg fun _ _ => by split <;> simp
    · exact le_rfl

theorem factor_anchor (hG : G.Connected) (o j : Fin n) :
    count G o = n * (∑ π : Ranks n, if π o = j then
      (∑ h : Heights n, if Chamber G o h π then (1 : ℝ) else 0) else 0) := by
  have eq (i : Fin n) : atRank G o i = atRank G o j :=
    le_antisymm (shift_le hG o i j) (shift_le hG o j i)
  calc
    _ = ∑ i : Fin n, atRank G o i := by
      unfold atRank count
      rw [sum_comm, sum_comm (s := (univ : Finset (Fin n)))]
      simp
    _ = _ := by simp_rw [eq]; simp [atRank]

/-- A fixed anchor rank gives the published denominator (n − 1)!. -/
theorem normalization (hG : G.Connected) (o : Fin n) :
    exactVolume G o = pinnedVolume G o := by
  have hn : 0 < n := (Nat.zero_le _).trans_lt o.isLt
  let j : Fin n := ⟨n - 1, by omega⟩
  have he (π : Ranks n) : π o = j ↔ (π o).val = n - 1 := Fin.ext_iff
  have hf : n.factorial = n * (n - 1).factorial := by
    simpa [Nat.sub_add_cancel hn] using Nat.factorial_succ (n - 1)
  unfold exactVolume pinnedVolume
  rw [factor_anchor hG o j, hf, Nat.cast_mul]
  simp_rw [he]
  field_simp

end

end RodIntegrals
