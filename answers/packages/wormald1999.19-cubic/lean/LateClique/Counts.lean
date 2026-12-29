module

public import LateClique.Sides
public import LateClique.Pullback

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {d k n m j i : ℕ} {η : ℝ}
    {S T : Finset (Fin n)} {G : Graph (Fin n)}

def counted {V : Type} [Fintype V] (k : ℕ) (P : Finset V → Graph V → Prop) (G : Graph V) :=
  (powersetCard k univ).filter fun S => P S G

@[simp] lemma counted_mem (P : Finset (Fin n) → Graph (Fin n) → Prop) :
    S ∈ counted k P G ↔ #S = k ∧ P S G := by simp [counted]

def cutSets (k : ℕ) (G : Graph (Fin n)) := counted k (fun S J => separated J S) G

def successes (d k : ℕ) (G : Graph (Fin n)) := counted k (smallFinish d) G

def cutNumber (k : ℕ) (G : Graph (Fin n)) : ℝ := #(cutSets k G)
def successNumber (d k : ℕ) (G : Graph (Fin n)) : ℝ := #(successes d k G)

@[simp] lemma cutSets_mem : S ∈ cutSets k G ↔ #S = k ∧ separated G S := counted_mem _
@[simp] lemma successes_mem : S ∈ successes d k G ↔ #S = k ∧ smallFinish d S G := counted_mem _

lemma mean_counted (P : Finset (Fin n) → Graph (Fin n) → Prop) {p : ℝ}
    (h : ∀ S, #S = k → process d (P S) = p) :
    finalMean d (fun G => (#(counted k P G):ℝ)) = n.choose k * p := by
  have he (G : Graph (Fin n)) : (#(counted k P G):ℝ) =
      ∑ S ∈ powersetCard k univ, indicator (P S) G := by
    simp [counted,indicator,sum_boole]
  simp_rw [he]
  rw [final_sum d (fun S => indicator (P S))]
  rw [sum_congr rfl (show ∀ S ∈ powersetCard k univ,
    finalMean d (indicator (P S)) = p from fun S hs => h S (mem_powersetCard.mp hs).2)]
  simp [card_powersetCard]

lemma mean_cuts (n d k : ℕ) :
    finalMean (V:=Fin n) d (cutNumber k) =
      n.choose k * process d (fun G => separated G (leftSide k (n-k))) :=
  mean_counted _ fun S hs => cut_symmetric S hs _

lemma mean_successes (n d k : ℕ) :
    finalMean (V:=Fin n) d (successNumber d k) =
      n.choose k * process d (smallFinish d (leftSide k (n-k))) :=
  mean_counted _ fun S hs => small_symmetric S hs _

lemma inject_extra (hS : S ∈ successes d k G) :
    #(successes d k G) ≤ #(cutSets (2*k) G)+1 := by
  obtain ⟨hk,hs⟩ := successes_mem.mp hS
  rw [← card_erase_add_one hS]
  apply Nat.add_le_add_right
  have hh (T : Finset (Fin n)) (ht : T ∈ (successes d k G).erase S) :
      Disjoint T S := by
    obtain ⟨hne,ht⟩ := mem_erase.mp ht
    obtain ⟨he,hg⟩ := successes_mem.mp ht
    exact distinct_cliques hg hs (he.trans hk.symm) hne
  apply card_le_card_of_injOn (fun T => S ∪ T)
  · intro T ht
    obtain ⟨he,hg⟩ := successes_mem.mp (mem_erase.mp ht).2
    exact cutSets_mem.mpr ⟨by rw [card_union_of_disjoint (hh T ht).symm,hk,he,two_mul],
      separated_union hs.1 hg.1⟩
  intro T ht U hu he
  have he' := congrArg (fun A => A \ S) he
  simpa only [union_sdiff_left,sdiff_eq_self_of_disjoint (hh T ht),
    sdiff_eq_self_of_disjoint (hh U hu)] using he'

def middle (n k : ℕ) (η : ℝ) :=
  (Icc (k+1) n).filter fun i : ℕ => (i:ℝ) ≤ η*n

def remainder (k : ℕ) (η : ℝ) (G : Graph (Fin n)) :=
  indicator (emptyCut η) G + ∑ j ∈ middle n k η, cutNumber j G

lemma cutNumber_nonneg (j : ℕ) (G : Graph (Fin n)) : 0 ≤ cutNumber j G := Nat.cast_nonneg _

lemma indicator_nonneg (E : Graph (Fin n) → Prop) (G : Graph (Fin n)) :
    0 ≤ indicator E G := by unfold indicator; split <;> norm_num

lemma cutRemainder_nonneg (k : ℕ) (η : ℝ) (G : Graph (Fin n)) : 0 ≤ remainder k η G :=
  add_nonneg (indicator_nonneg _ _) (sum_nonneg fun j _ => cutNumber_nonneg j _)

lemma count_remainder (h : j ∈ middle n k η) (G : Graph (Fin n)) :
    cutNumber j G ≤ remainder k η G :=
  le_trans (single_le_sum (fun i _ => cutNumber_nonneg i G) h)
    (le_add_of_nonneg_left (indicator_nonneg _ _))

lemma short_remainder (h : separated G S) (hl : k < #S) (hu : 2*#S ≤ n) (η : ℝ) :
    1 ≤ remainder k η G := by
  by_cases hs : (#S:ℝ) ≤ η*n
  · have hh : #S ∈ middle n k η := mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,by omega⟩,hs⟩
    refine le_trans ?_ (count_remainder hh G)
    have hh' : 1 ≤ #(cutSets #S G) := card_pos.mpr ⟨S,cutSets_mem.mpr ⟨rfl,h⟩⟩
    unfold cutNumber
    exact_mod_cast hh'
  have he : emptyCut η G := by
    refine ⟨S,by simp [le_of_not_ge hs],?_,h⟩
    simp only [Fintype.card_fin,card_compl]
    exact (le_of_not_ge hs).trans (by exact_mod_cast (show #S ≤ n-#S by omega))
  rw [remainder,indicator,ite_eq_left he]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => cutNumber_nonneg i G)

lemma successes_bound (hk : 1 ≤ k) (hn : 4*k ≤ n) (hη : 2*(k:ℝ) ≤ η*n)
    (hS : S ∈ successes d k G) :
    successNumber d k G ≤ 1 + remainder k η G := by
  have hm : 2*k ∈ middle n k η := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
    by exact_mod_cast hη⟩
  rw [add_comm]
  refine le_trans ?_ (add_le_add_left (count_remainder hm G) _)
  unfold cutNumber successNumber
  exact_mod_cast inject_extra hS

end LateClique
