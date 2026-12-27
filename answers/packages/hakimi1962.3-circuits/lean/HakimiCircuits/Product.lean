module

public import HakimiCircuits.Rounding
public import HakimiCircuits.Bypass

@[expose] public section

open Finset
open scoped Classical

namespace HakimiCircuits

variable {A B : Adj} {V U : Finset ℕ} {s t v i j x y k m : ℕ}

/-- The product of the squared internal factors. -/
def inside (A : Adj) (V : Finset ℕ) (s t : ℕ) :=
  ∏ i ∈ (V.erase s).erase t, weight (row A V i)

/-- The squared endpoint-sensitive path bound. -/
def pathBound (A : Adj) (V : Finset ℕ) (s t : ℕ) :=
  row A V s * (row A V t * inside A V s t)

theorem one_inside (A : Adj) (V : Finset ℕ) (s t : ℕ) : 1 ≤ inside A V s t :=
  Nat.succ_le_of_lt (Finset.prod_pos fun _ _ => one_weight _)

theorem bypass_inside (hg : Undirected A) (hs : s ∈ V) (hv : v ∈ V)
    (he : A s v = 1) (hd : row A V v = 2) (hvt : v ≠ t) :
    inside (bypass A s v) (V.erase v) s t = inside A V s t := by
  have hsv : s ≠ v := by intro h; subst v; rw [hg.diag] at he; omega
  have hmem : v ∈ (V.erase s).erase t :=
    mem_erase.mpr ⟨hvt,mem_erase.mpr ⟨hsv.symm,hv⟩⟩
  unfold inside
  rw [erase_right_comm (a:=v) (b:=s),erase_right_comm (a:=v) (b:=t)]
  conv_rhs => rw [← prod_erase_mul _ _ hmem, hd, show weight 2 = 1 by rfl, mul_one]
  apply prod_congr rfl
  intro j hj
  rw [bypass_rows hg hs hv he hd (ne_of_mem_erase hj)]

theorem bypass_bound (hg : Undirected A) (hs : s ∈ V) (hv : v ∈ V)
    (he : A s v = 1) (hd : row A V v = 2) (hvt : v ≠ t) :
    pathBound (bypass A s v) (V.erase v) s t = pathBound A V s t := by
  have hsv : s ≠ v := by intro h; subst v; rw [hg.diag] at he; omega
  unfold pathBound
  rw [bypass_inside hg hs hv he hd hvt,bypass_rows hg hs hv he hd hsv,
    bypass_rows hg hs hv he hd hvt.symm]

theorem square_step (hg : Undirected A) (hs : s ∈ V) (hst : s ≠ t) :
    paths A V s t ^ 2 ≤ row A V s *
      ∑ i ∈ V.erase s, A s i * paths A (V.erase s) i t ^ 2 := by
  rw [paths_step A hs hst, ← hg.own hs]
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => Nat.zero_le _)
    (fun i _ => Nat.zero_le _) (by intro i _; ring_nf; exact le_rfl)

/-- A label on a double edge alone cannot be internal to a continuing path. -/
def Clean (A : Adj) (V : Finset ℕ) (s t : ℕ) : Prop :=
  ∀ i ∈ (V.erase s).erase t, row A V i = 2 → A s i ≠ 1

theorem row_budget (hg : Undirected A) (hs : s ∈ V) (h : Clean A V s t) :
    marked ((V.erase s).erase t)
      (fun i => A s i * row A (V.erase s) i)
      (fun i => weight (row A (V.erase s) i)) ≤ inside A V s t := by
  have hh (i : ℕ) : row A (V.erase s) i + A s i = row A V i := by
    rw [hg.symm s i]; exact row_erase hs
  refine (marked_bound _ _ _ (fun i => weight (row A V i)) ?_ ?_).1
  · intro i _
    simpa only [hh] using weight_split (row A (V.erase s) i) (A s i)
  · intro i hi
    have hm := h i hi
    have h' := hh i
    simpa only [hh] using weight_growth (row A (V.erase s) i) (A s i) (by omega)

theorem continuation_bound (hg : Undirected A) (hs : s ∈ V) (ht : t ∈ V)
    (hst : s ≠ t) (h : Clean A V s t)
    (ih : ∀ i ∈ (V.erase s).erase t,
      paths A (V.erase s) i t ^ 2 ≤ pathBound A (V.erase s) i t) :
    (∑ i ∈ V.erase s, A s i * paths A (V.erase s) i t ^ 2)
      ≤ row A V t * inside A V s t := by
  have ht' : t ∈ V.erase s := mem_erase.mpr ⟨hst.symm,ht⟩
  have htot : row A (V.erase s) t + A s t = row A V t := by
    rw [hg.symm s]; exact row_erase hs
  rw [← sum_erase_add _ _ ht',paths_refl, one_pow, mul_one,← htot, add_mul]
  refine Nat.add_le_add ?_ (Nat.le_mul_of_pos_right _ (one_inside _ _ _ _))
  refine le_trans ?_ (Nat.mul_le_mul_left _ (row_budget hg hs h))
  unfold marked
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  refine le_trans (Nat.mul_le_mul_left _ (ih _ hi)) ?_
  unfold pathBound inside
  rw [erase_right_comm (a:=i) (b:=t)]
  exact le_of_eq (by ring)

theorem rounded_paths (hg : Undirected A) (hs : s ∈ V) (ht : t ∈ V)
    (hst : s ≠ t) :
    paths A V s t ^ 2 ≤ pathBound A V s t := by
  induction V using Finset.strongInductionOn generalizing A s with
  | _ V ih =>
    by_cases h : Clean A V s t
    · refine le_trans (square_step hg hs hst)
        (Nat.mul_le_mul_left _ (continuation_bound hg hs ht hst h ?_))
      intro i hi
      exact ih _ (erase_ssubset hs) hg (mem_of_mem_erase hi)
        (mem_erase.mpr ⟨hst.symm,ht⟩) (ne_of_mem_erase hi)
    · unfold Clean at h
      push Not at h
      obtain ⟨v,hv,hd,he⟩ := h
      obtain ⟨hvt,hvs⟩ := mem_erase.mp hv
      obtain ⟨hvs,hv⟩ := mem_erase.mp hvs
      rw [bypass_paths hg hs hv he hd hvt hst,← bypass_bound hg hs hv he hd hvt]
      exact ih _ (erase_ssubset hv) (hg.bypass _ _)
        (mem_erase.mpr ⟨hvs.symm,hs⟩) (mem_erase.mpr ⟨hvt.symm,ht⟩) hst

end HakimiCircuits
