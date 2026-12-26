module

public import FactorObstructions.Budget

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

variable {I : Type*} [Fintype I] {A B : Finset V} {C : I → Finset V}
  {d : ℝ} {h : ℕ} {i : I}

omit [Fintype V] in
lemma penalty_empty (G : Graph V E) (A : Finset V) (d : ℝ) :
    G.penalty d A ∅ = 0 := by
  have hc : G.cut ∅ = ∅ := by ext; simp [mem_cut,crosses]
  have hb : G.boundary A ∅ = ∅ := by ext; simp [mem_boundary,between]
  simp [penalty,hc,hb]

omit [Fintype V] in
lemma penalty_bound (d : ℝ) (hd : 5 ≤ d) (hc : h ≤ (G.cut S).card) (A : Finset V) :
    (h : ℝ) - 2 ≤ G.penalty d A S ∧
      (G.penalty d A S = (h : ℝ) - 2 →
        (G.boundary A S).card = 1 ∧ (G.cut S).card = h) := by
  let n := (G.boundary A S).card
  have hn : 0 ≤ ((n / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hr : ((n % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (show n % 2 ≤ 1 by omega)
  have ht : ((n / 2 : ℕ) : ℝ) ≤ (d - 4) * ((n / 2 : ℕ) : ℝ) := by
    linarith [mul_le_mul_of_nonneg_right hd hn]
  have hv : (h : ℝ) ≤ (G.cut S).card := by exact_mod_cast hc
  change (h : ℝ) - 2 ≤ (d - 4) * ((n / 2 : ℕ) : ℝ) +
      (G.cut S).card - 2 * ((n % 2 : ℕ) : ℝ) ∧
    ((d - 4) * ((n / 2 : ℕ) : ℝ) + (G.cut S).card - 2 * ((n % 2 : ℕ) : ℝ) =
      (h : ℝ) - 2 → n = 1 ∧ _)
  refine ⟨by linarith,fun he => ?_⟩
  have h₁ : ((n / 2 : ℕ) : ℝ) = 0 := by linarith
  have h₂ : ((n % 2 : ℕ) : ℝ) = 1 := by linarith
  have h₃ : ((G.cut S).card : ℝ) = h := by linarith
  norm_cast at h₁ h₂ h₃
  exact ⟨by omega,h₃⟩

namespace Obstruction

variable (r : G.Obstruction A B C)

include r

lemma region_cut (gc : G.Connected) (gh : G.LargeCuts h) (hi : (C i).Nonempty) :
    h ≤ (G.cut (C i)).card := by
  by_contra! hn
  have he := gc _ hi (gh _ hn)
  have hp : 0 < A.card := lt_of_le_of_lt (Nat.zero_le _) r.excess
  obtain ⟨v,hv⟩ := card_pos.mp hp
  exact (r.away _ v (he.symm ▸ mem_univ v)).1 hv

lemma penalties (gc : G.Connected) (gh : G.LargeCuts h) (hh : 2 ≤ h) (hd : 5 ≤ d)
    (i : I) : 0 ≤ G.penalty d A (C i) := by
  rcases (C i).eq_empty_or_nonempty with he|hi
  · rw [he,penalty_empty]
  have hs : (2 : ℝ) ≤ h := by exact_mod_cast hh
  exact (sub_nonneg.mpr hs).trans (penalty_bound d hd (r.region_cut gc gh hi) _).1

lemma tight_region (gl : G.Loopless) (gc : G.Connected) (gh : G.LargeCuts h)
    (gd : G.DegreeCap d) (hh : 2 ≤ h) (hd : 5 ≤ d) (hs : G.deficit d ≤ d + h - 2)
    (hi : (C i).Nonempty) :
    G.deficit d = d + h - 2 ∧ G.surplus A B C = 1 ∧ G.localDeficit d B = 0 ∧
      (∑ j, G.localDeficit d (C j)) = 0 ∧ G.inside B = ∅ ∧
      (∑ j, G.penalty d A (C j)) = (h : ℝ) - 2 ∧
      (G.boundary A (C i)).card = 1 ∧ (G.boundary B (C i)).card + 1 = h := by
  have eq := r.toRegions.budget gl d
  have hb := localDeficit_nonneg gd B
  have hcs := sum_nonneg (s := univ) fun j _ => localDeficit_nonneg gd (C j)
  have he : 0 ≤ ((G.inside B).card : ℝ) := Nat.cast_nonneg _
  have hp := single_le_sum (s := univ) (f := fun j => G.penalty d A (C j))
    (fun j _ => r.penalties gc gh hh hd j) (mem_univ i)
  have hq := penalty_bound d hd (r.region_cut gc gh hi) A
  have hd' : 0 < d := by linarith
  have ht := mul_le_mul_of_nonneg_left r.surplus hd'.le
  obtain ⟨ha,hcut⟩ := hq.2 (by linarith [hq.1])
  have hineq := hq.1
  refine ⟨by linarith,?_,by linarith,by linarith,?_,by linarith,ha,?_⟩
  · apply le_antisymm _ r.surplus
    exact le_of_mul_le_mul_left (by linarith : d * G.surplus A B C ≤ d * 1) hd'
  · have hh : ((G.inside B).card : ℝ) = 0 := by linarith
    simpa using hh
  have he := r.toRegions.region_count univ i
  simp only [univ_inter,ha,hcut] at he
  omega

end Obstruction

end FactorObstructions.Graph
