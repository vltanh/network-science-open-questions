module

public import CliqueSubdivisions.CyclicAccuracy
public import CliqueSubdivisions.CyclicCluster

@[expose] public section

namespace CliqueSubdivisions.Cyclic

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Real Simplicity Forest

variable {n m s t : ℕ} {w z ε η : ℝ}

def shortage (n m : ℕ) (w z ε : ℝ) (s t : ℕ) :=
  Accurate n m s w z ε ∧ ε*(n*z) < |((s:ℝ)+t) - n*z|

def lost (n m : ℕ) (w z ε : ℝ) (s t : ℕ) :=
  if shortage n m w z ε s t then layer n m w (radius w m) s t else 0

def miss (w z ε : ℝ) (S : EdgeSet n) :=
  Accurate n (size S) (coreSize S) w z ε ∧ ε*(n*z) < |((cyc S).card:ℝ) - n*z|

lemma miss_part {C A : Finset (Fin n)} {S : EdgeSet n} (hp : part C A m S) :
    miss w z ε S ↔ shortage n m w z ε C.card A.card := by
  obtain ⟨hc,hm,ha⟩ := hp
  have hs : coreSize S = C.card := congrArg card hc
  have ht : (cyc S).card = C.card + A.card := by
    rw [← ha,card_sdiff_of_subset (show C ⊆ cyc S from hc ▸ core_sub S)]
    exact (Nat.add_sub_of_le (card_le_card (show C ⊆ cyc S from hc ▸ core_sub S))).symm
  rw [miss,shortage,hm,hs,ht,Nat.cast_add]

lemma part_bound (hw : 0 < w) {C A : Finset (Fin n)} (hd : Disjoint C A) :
    prob (independent (w/(1+w))) (fun S => part C A m S ∧ miss w z ε S) ≤
      lost n m w z ε C.card A.card := by
  unfold lost
  split
  · exact (prob_mono (weight_pos hw) (fun _ h => h.1)).trans
      (layer_le hw (sqrt_nonneg _) (radius_sq hw m) hd)
  rename_i h
  have hh (S : EdgeSet n) : ¬ (part C A m S ∧ miss w z ε S) :=
    fun hh' => h ((miss_part hh'.1).mp hh'.2)
  simp [prob,hh]

lemma cell_bound (hw : 0 < w) (C : Finset (Fin n)) :
    prob (independent (w/(1+w))) (fun S => size S = m ∧ verts S = C ∧ miss w z ε S) ≤
      ∑ t ∈ range (n-C.card+1), (↑((n-C.card).choose t):ℝ) * lost n m w z ε C.card t := by
  have hh := sum_powerset_bound Cᶜ
    (f := fun A => prob (independent (w/(1+w)))
      (fun S => part C A m S ∧ miss w z ε S))
    (g := lost n m w z ε C.card)
    (fun _ ha => part_bound hw (subset_compl_iff_disjoint_right.mp ha).symm)
  rw [card_compl,Fintype.card_fin] at hh
  refine le_trans ?_ hh
  apply union_bound (weight_pos hw)
  rintro S ⟨hm,hc,hh'⟩
  exact ⟨cyc S \ C,mem_powerset.mpr (fun _ h => mem_compl.mpr (mem_sdiff.mp h).2),
    ⟨hc,hm,rfl⟩,hh'⟩

def baseCost (n : ℕ) (z ε : ℝ) := 18*exp 3*n * exp (-(ε^2/128)*(n*z^3))

lemma strip_bound (hn : 0 < n) (hw : 0 < w) (hz : Small z)
    (hc : parameter z = n*w) (he : 0 < ε) (hε : ε ≤ 1) (m : ℕ) :
    prob (independent (w/(1+w))) (fun S : EdgeSet n => size S = m ∧ miss w z ε S) ≤
      ((n:ℝ)+1)*(((n:ℝ)+1)*baseCost n z ε) := by
  let g (s : ℕ) := ∑ t ∈ range (n-s+1), (↑((n-s).choose t):ℝ) * lost n m w z ε s t
  have h := sum_powerset_bound (univ : Finset (Fin n))
    (f := fun C => prob (independent (w/(1+w)))
      (fun S => size S = m ∧ verts S = C ∧ miss w z ε S))
    (g := g) (fun C _ => cell_bound hw C)
  rw [card_univ,Fintype.card_fin] at h
  calc
    _ ≤ ∑ s ∈ range (n+1), (n.choose s:ℝ)*g s := by
      refine le_trans ?_ h
      apply union_bound (weight_pos hw)
      rintro S ⟨hm,hh⟩
      exact ⟨_,mem_powerset.mpr (subset_univ _),hm,rfl,hh⟩
    _ ≤ ∑ _s ∈ range (n+1), ((n:ℝ)+1)*baseCost n z ε := by
      apply sum_le_sum
      intro s hs
      unfold g
      rw [mul_sum]
      calc
        _ ≤ ∑ _t ∈ range (n-s+1), baseCost n z ε := by
          apply sum_le_sum
          intro t ht
          unfold lost
          split
          · rename_i hh
            exact atypical_mass hn hw hz hc he hε
              (Nat.le_of_lt_succ (mem_range.mp hs)) (Nat.le_of_lt_succ (mem_range.mp ht)) hh.1 hh.2
          rw [mul_zero,mul_zero]
          unfold baseCost
          positivity
        _ ≤ _ := by
          rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
          exact mul_le_mul_of_nonneg_right (by gcongr;omega) (by unfold baseCost;positivity)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

lemma miss_bound (hn : 0 < n) (hw : 0 < w) (hz : Small z)
    (hc : parameter z = n*w) (he : 0 < ε) (hε : ε ≤ 1) :
    prob (independent (w/(1+w))) (miss (n := n) w z ε) ≤
      144*exp 3 * n^5 * exp (-(ε^2/128)*(n*z^3)) := by
  let f := ((n:ℝ)+1)*(((n:ℝ)+1)*baseCost n z ε)
  calc
    _ ≤ ∑ m ∈ range (n.choose 2+1), prob (independent (w/(1+w)))
        (fun S : EdgeSet n => size S = m ∧ miss w z ε S) := by
      apply union_bound (weight_pos hw)
      intro S h
      have hh : size S ≤ n.choose 2 :=
        (card_le_univ (within (verts S) S)).trans_eq (Fintype.card_fin _)
      exact ⟨_,mem_range.mpr (Nat.lt_succ_of_le hh),rfl,h⟩
    _ ≤ ∑ _m ∈ range (n.choose 2+1), f :=
      sum_le_sum (fun m _ => strip_bound hn hw hz hc he hε m)
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
      have hn'' : (n:ℝ)+1 ≤ 2*n := by linarith only [hn']
      have h₁ : (n.choose 2:ℝ)+1 ≤ 2*(n:ℝ)^2 := by
        have h₂ : (n.choose 2:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.choose_le_pow n 2
        linarith only [h₂,one_le_pow₀ hn' (n := 2)]
      unfold f
      calc
        _ ≤ 2*(n:ℝ)^2*(2*n*(2*n*baseCost n z ε)) := by
          have : 0 ≤ baseCost n z ε := by unfold baseCost;positivity
          gcongr
        _ = _ := by unfold baseCost;ring

end

end CliqueSubdivisions.Cyclic
