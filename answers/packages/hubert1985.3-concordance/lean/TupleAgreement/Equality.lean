module

public import TupleAgreement.Singleton

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace TupleAgreement

variable {X A B : Type} {m : ℕ} [Fintype X]

theorem norm (m : ℕ) (u : X → A) :
    ∑ p : Panel X m, (vote u p)^2 = (#(active m u):ℚ) := by
  unfold active
  rw [← sum_boole]
  apply sum_congr rfl
  intro p _
  rcases trit u p with h|h|h <;> norm_num [h]

private theorem energy (m : ℕ) (u : X → A) (v : X → B) {σ : ℚ}
    (hσ : σ = 1 ∨ σ = -1) :
    ∑ p : Panel X m, (vote u p - σ*vote v p)^2 =
      (#(active m u):ℚ) + #(active m v) - 2*σ*raw m u v := by
  rw [← norm, ← norm, raw, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  unfold signed
  rcases hσ with rfl|rfl <;> ring

/-- Equality in the larger-marginal bound is simultaneous signed equality, `lem:extremum`. -/
theorem extremum {X A B : Type} [Fintype X] {m : ℕ} (hm : 1 ≤ m)
    (hn : m + 2 ≤ Fintype.card X) {u : X → A} {v : X → B} (hu : proper u) (hv : proper v)
    {σ : ℚ} (hσ : σ = 1 ∨ σ = -1) :
    index m u v .larger = σ ↔ ∀ p : Panel X m, vote u p = σ * vote v p := by
  have hp := positiveActive hm hn hu
  have hq := positiveActive hm hn hv
  let M := max #(active m u) #(active m v)
  have hmu : (#(active m u):ℚ) ≤ M := by exact_mod_cast (le_max_left _ _ : #(active m u) ≤ M)
  have hmv : (#(active m v):ℚ) ≤ M := by exact_mod_cast (le_max_right _ _ : #(active m v) ≤ M)
  have hpos : (0:ℚ) < M := by
    have h1 : (0:ℚ) < #(active m u) := by exact_mod_cast hp
    have h2 : (0:ℚ) < #(active m v) := by exact_mod_cast hq
    linarith
  rw [index, maxCard, div_eq_iff hpos.ne']
  have he := energy m u v hσ
  constructor
  · intro hraw
    have hh : 2*σ*raw m u v = 2*(M:ℚ) := by
      rw [hraw]
      rcases hσ with rfl|rfl <;> ring
    have hz := sum_nonneg (s:=(univ : Finset (Panel X m)))
      (fun p _ => sq_nonneg (vote u p - σ*vote v p))
    have hzero : ∑ p : Panel X m, (vote u p - σ*vote v p)^2 = 0 := by
      linarith only [hh, he, hz, hmu, hmv]
    intro p
    have hs := (sum_eq_zero_iff_of_nonneg (fun p _ => sq_nonneg
        (vote u p - σ*vote v p))).mp hzero p (mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
  intro hall
  have ha : (#(active m u):ℚ) = #(active m v) := by
    rw [← norm, ← norm]
    apply sum_congr rfl
    intro p _
    rw [hall p]
    rcases hσ with rfl|rfl <;> ring
  have ha' : #(active m u) = #(active m v) := by exact_mod_cast ha
  have hz : ∑ p : Panel X m, (vote u p - σ*vote v p)^2 = 0 :=
    sum_eq_zero fun p _ => by simp [hall p]
  unfold M
  rw [ha',max_self]
  rcases hσ with rfl|rfl <;> linarith only [ha,he,hz]

omit [Fintype X] in
theorem otherBlock {u : X → A} (hu : proper u) (s : X) : ∃ t, u s ≠ u t := by
  obtain ⟨x,y,_,hxy⟩ := hu
  by_cases h : u s = u x
  · exact ⟨y,h.trans_ne hxy⟩
  · exact ⟨x,h⟩

private theorem refines (hm : 1 ≤ m) (hn : m + 2 ≤ Fintype.card X)
    {u : X → A} {v : X → B} (hu : proper u) (h : ∀ p : Panel X m, vote u p = vote v p)
    (s t : X) (he : u s = u t) : v s = v t := by
  by_cases hst : s = t
  · rw [hst]
  obtain ⟨r,hr⟩ := otherBlock hu s
  have hs : mate u s := ⟨t,Ne.symm hst,he.symm⟩
  obtain ⟨p,hp,hq,hh⟩ := (detects hm hn u s r).2 ⟨hs,hr⟩
  have hm' := ((detects hm hn v s r).1 ⟨p,hp,hq,(h p).symm.trans hh⟩).1
  by_contra hv
  obtain ⟨q,hq1,hq2,hq3⟩ := (detects hm hn v s t).2 ⟨hm',hv⟩
  exact ((detects hm hn u s t).1 ⟨q,hq1,hq2,(h q).trans hq3⟩).2 he

/-- A positive endpoint identifies the partition, `thm:identity`. -/
theorem identity {X A B : Type} [Fintype X] {m : ℕ} (hm : 1 ≤ m)
    (hn : m + 2 ≤ Fintype.card X) {u : X → A} {v : X → B} (hu : proper u) (hv : proper v) :
    index m u v .larger = 1 ↔ same u v := by
  rw [extremum hm hn hu hv (Or.inl rfl)]
  simp only [one_mul]
  constructor
  · intro hall s t
    exact ⟨refines hm hn hu hall s t,refines hm hn hv (fun p => (hall p).symm) s t⟩
  · exact fun h p => congrScan h _ _ _

end TupleAgreement
