module

public import FactorObstructions.Penalties

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

variable {I : Type*} [Fintype I] {A B : Finset V} {C : I → Finset V}
  {d : ℝ} {h : ℕ} {i : I}

structure Profile (G : Graph V E) (d : ℝ) (h : ℕ) (A B : Finset V)
    (C : I → Finset V) : Prop extends G.Regions A B C where
  gap : A.card = B.card + 1
  empty : G.inside B = ∅
  full : ∀ v, v ∉ A → ((G.star v).card : ℝ) = d
  payments : ∀ i, (C i).Nonempty →
    (G.boundary A (C i)).card = 1 ∧ (G.boundary B (C i)).card + 1 = h

omit [Fintype V] in
lemma Profile.obstruction (h₀ : G.Profile d h A B C) : G.Obstruction A B C := by
  refine ⟨h₀.toRegions,?_⟩
  have hi (i) : (G.boundary A (C i)).card / 2 = 0 := by
    rcases (C i).eq_empty_or_nonempty with he|hc
    · have h : G.boundary A (C i) = ∅ := by ext; simp [mem_boundary,between,he]
      simp [h]
    rw [(h₀.payments _ hc).1]
  simp [hi,h₀.gap]

namespace Obstruction

variable (r : G.Obstruction A B C)
include r

lemma profile (gl : G.Loopless) (gc : G.Connected) (gh : G.LargeCuts h)
    (gd : G.DegreeCap d) (hh : 2 ≤ h) (hd : 5 ≤ d) (hs : G.deficit d ≤ d + h - 2)
    (hn : h = 2 ∨ ∃ i, (C i).Nonempty) : G.Profile d h A B C := by
  have pay (i) (hi : (C i).Nonempty) :
      (G.boundary A (C i)).card = 1 ∧ (G.boundary B (C i)).card + 1 = h :=
    (r.tight_region gl gc gh gd hh hd hs hi).2.2.2.2.2.2
  have ht : G.surplus A B C = 1 ∧ G.localDeficit d B = 0 ∧
      (∑ j, G.localDeficit d (C j)) = 0 ∧ G.inside B = ∅ := by
    rcases hn with he|⟨i,hi⟩
    · have h₁ := r.toRegions.budget gl d
      have h₂ := localDeficit_nonneg gd B
      have h₃ := sum_nonneg (s := univ) fun j _ => localDeficit_nonneg gd (C j)
      have h₄ := sum_nonneg (s := univ) fun j _ => r.penalties gc gh hh hd j
      have h₅ : 0 ≤ ((G.inside B).card : ℝ) := Nat.cast_nonneg _
      have hd' : 0 < d := by linarith
      have h₆ := mul_le_mul_of_nonneg_left r.surplus hd'.le
      rw [he] at hs
      norm_num at hs
      refine ⟨le_antisymm ?_ r.surplus,by linarith,by linarith,?_⟩
      · exact le_of_mul_le_mul_left (by linarith : d * G.surplus A B C ≤ d * 1) hd'
      have h₇ : ((G.inside B).card : ℝ) = 0 := by linarith
      simpa using h₇
    obtain ⟨_,ha,hb,hc,he,_⟩ := r.tight_region gl gc gh gd hh hd hs hi
    exact ⟨ha,hb,hc,he⟩
  obtain ⟨ha,hb,hc,he⟩ := ht
  refine ⟨r.toRegions,?_,he,?_,pay⟩
  · have hi (i) : (G.boundary A (C i)).card / 2 = 0 := by
      rcases (C i).eq_empty_or_nonempty with he|hi
      · have h : G.boundary A (C i) = ∅ := by ext; simp [mem_boundary,between,he]
        simp [h]
      rw [(pay _ hi).1]
    simp [Graph.surplus,hi] at ha
    exact_mod_cast (show (A.card : ℝ) = B.card + 1 by linarith)
  intro v hv
  rcases r.total v with hv'|hv'|⟨i,hi⟩
  · contradiction
  · exact localDeficit_zero gd hb hv'
  have hle := single_le_sum (s := univ) (f := fun j => G.localDeficit d (C j))
    (fun _ _ => localDeficit_nonneg gd _) (mem_univ i)
  rw [hc] at hle
  exact localDeficit_zero gd (le_antisymm hle (localDeficit_nonneg gd _)) hi

lemma unique_region (gl : G.Loopless) (gc : G.Connected) (gh : G.LargeCuts h)
    (gd : G.DegreeCap d) (hh : 3 ≤ h) (hd : 5 ≤ d) (hs : G.deficit d ≤ d + h - 2)
    (hi : (C i).Nonempty) {j : I} (hj : (C j).Nonempty) : j = i := by
  have hh' : 2 ≤ h := by omega
  obtain ⟨_,_,_,_,_,ht,_⟩ := r.tight_region gl gc gh gd hh' hd hs hi
  have h₁ := (penalty_bound d hd (r.region_cut gc gh hi) A).1
  have h₂ := (penalty_bound d hd (r.region_cut gc gh hj) A).1
  by_contra he
  have hp := sum_le_sum_of_subset_of_nonneg (f := fun a => G.penalty d A (C a))
    (subset_univ ({j,i} : Finset I)) (fun a _ _ => r.penalties gc gh hh' hd a)
  rw [sum_pair he,ht] at hp
  have hr : (3 : ℝ) ≤ h := by exact_mod_cast hh
  linarith

end Obstruction

end FactorObstructions.Graph
