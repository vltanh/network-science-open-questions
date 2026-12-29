module

public import LateClique.ComponentDefs
public import LateClique.Identification
public import LateClique.Stage

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

open Sum

variable {k m d i I j t : ℕ} {G : Graph (Fin k)} {J : Graph (Fin m)}
  {x y : Fin k} {v w : Fin m}

def splitGraph (G : Graph (Fin k)) (J : Graph (Fin m)) : Graph (Fin k ⊕ Fin m)
  | inl x, inl y => G x y
  | inr v, inr w => J v w
  | _, _ => False

@[simp] lemma empty_split :
    splitGraph (emptyGraph : Graph (Fin k)) (emptyGraph : Graph (Fin m)) = emptyGraph := by
  ext a b
  cases a <;> cases b <;> rfl

@[simp] lemma inl_leftSide (x : Fin k) (m : ℕ) : (inl x) ∈ leftSide k m := by simp [leftSide]
@[simp] lemma inr_leftSide (v : Fin m) (k : ℕ) : (inr v) ∉ leftSide k m := by simp [leftSide]

lemma left_card (k m : ℕ) : #(leftSide k m) = k := by
  rw [leftSide,card_image_of_injective _ inl_injective,card_univ,Fintype.card_fin]

lemma split_simple (hg : Simple G) (hj : Simple J) : Simple (splitGraph G J) := by
  constructor
  · rintro (x|v)
    · exact hg.1 _
    exact hj.1 _
  rintro (x|v) (y|w)
  · exact hg.2 _ _
  · exact id
  · exact id
  exact hj.2 _ _

@[simp] lemma split_deg_left (G : Graph (Fin k)) (J : Graph (Fin m)) (x : Fin k) :
    deg (splitGraph G J) (inl x) = deg G x := by
  have h : neighbors (splitGraph G J) (inl x) = (neighbors G x).image inl := by
    ext z
    cases z <;> simp [splitGraph]
  rw [deg,h,card_image_of_injective _ inl_injective]
  rfl

@[simp] lemma split_deg_right (G : Graph (Fin k)) (J : Graph (Fin m)) (v : Fin m) :
    deg (splitGraph G J) (inr v) = deg J v := by
  have h : neighbors (splitGraph G J) (inr v) = (neighbors J v).image inr := by
    ext z
    cases z <;> simp [splitGraph]
  rw [deg,h,card_image_of_injective _ inr_injective]
  rfl

lemma split_valid (hg : Valid d univ G) (hj : Valid d univ J) :
    Valid d univ (splitGraph G J) := by
  refine ⟨split_simple hg.simple hj.simple,fun x _ _ => mem_univ _,?_⟩
  rintro (x|v)
  · rw [split_deg_left]; exact hg.bound _
  rw [split_deg_right]; exact hj.bound _

@[simp] lemma split_option_left :
    (inl x,inl y) ∈ options d univ (splitGraph G J) ↔ (x,y) ∈ options d univ G := by
  simp [splitGraph]

@[simp] lemma split_option_right :
    (inr v,inr w) ∈ options d univ (splitGraph G J) ↔ (v,w) ∈ options d univ J := by
  simp [splitGraph]

@[simp] lemma split_option_lr :
    (inl x,inr v) ∈ options d univ (splitGraph G J) ↔
      x ∈ active d univ G ∧ v ∈ active d univ J := by simp [splitGraph]

@[simp] lemma split_option_rl :
    (inr v,inl x) ∈ options d univ (splitGraph G J) ↔
      v ∈ active d univ J ∧ x ∈ active d univ G := by simp [splitGraph]

lemma split_link_left (G : Graph (Fin k)) (J : Graph (Fin m)) (x y : Fin k) :
    link (splitGraph G J) (inl x) (inl y) = splitGraph (link G x y) J := by
  ext a b
  cases a <;> cases b <;> simp [link,splitGraph]

lemma split_link_right (G : Graph (Fin k)) (J : Graph (Fin m)) (v w : Fin m) :
    link (splitGraph G J) (inr v) (inr w) = splitGraph G (link J v w) := by
  ext a b
  cases a <;> cases b <;> simp [link,splitGraph]

def splitCount (d : ℕ) (G : Graph (Fin k)) (J : Graph (Fin m)) : ℝ :=
  #(options d univ G) + (#(options d univ J):ℝ) +
    2 * #(active d univ G) * #(active d univ J)

lemma split_sum (d : ℕ) (G : Graph (Fin k)) (J : Graph (Fin m))
    (f : (Fin k ⊕ Fin m) → (Fin k ⊕ Fin m) → ℝ) (hf : ∀ x y, f x y = f y x) :
    (∑ p ∈ options d univ (splitGraph G J), f p.1 p.2) =
      (∑ p ∈ options d univ G, f (inl p.1) (inl p.2)) +
      (∑ p ∈ options d univ J, f (inr p.1) (inr p.2)) +
      2 * (∑ p ∈ (active d univ G) ×ˢ (active d univ J), f (inl p.1) (inr p.2)) := by
  rw [sum_grid (options d univ (splitGraph G J)) f,
    sum_grid (options d univ G) (fun x y => f (inl x) (inl y)),
    sum_grid (options d univ J) (fun v w => f (inr v) (inr w)),
    sum_grid ((active d univ G) ×ˢ (active d univ J)) (fun x v => f (inl x) (inr v))]
  simp only [Fintype.sum_sum_type,sum_add_distrib,split_option_left,split_option_right,
    split_option_lr,split_option_rl,mem_product]
  have h : (∑ v, ∑ x, if v ∈ active d univ J ∧ x ∈ active d univ G
      then f (inr v) (inl x) else 0) =
      ∑ x, ∑ v, if x ∈ active d univ G ∧ v ∈ active d univ J
      then f (inl x) (inr v) else 0 := by
    rw [sum_comm]
    simp_rw [show ∀ v x, f (inr v) (inl x) = f (inl x) (inr v) from fun _ _ => hf _ _]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp only [and_comm]
  rw [h]
  ring

lemma split_count (d : ℕ) (G : Graph (Fin k)) (J : Graph (Fin m)) :
    (#(options d univ (splitGraph G J)):ℝ) = splitCount d G J := by
  have h := split_sum d G J (fun _ _ => 1) (fun _ _ => rfl)
  simp only [sum_const,nsmul_eq_mul,mul_one,card_product] at h
  rw [h,splitCount,Nat.cast_mul,mul_assoc]

lemma split_nonempty (s : Stage d i J) (G : Graph (Fin k)) :
    (options d univ (splitGraph G J)).Nonempty := by
  obtain ⟨⟨v,w⟩,hp⟩ := s.live
  exact ⟨_,split_option_right.mpr hp⟩

lemma split_pos (s : Stage d i J) (G : Graph (Fin k)) : 0 < splitCount d G J := by
  rw [← split_count]
  exact_mod_cast card_pos.mpr (split_nonempty s G)

def onSides (E : Graph (Fin k ⊕ Fin m) → Prop) : Prop :=
  ∀ G, E G → separated G (leftSide k m)

def remaining (d : ℕ) (E : Graph (Fin k ⊕ Fin m) → Prop)
    (t : ℕ) (G : Graph (Fin k)) (J : Graph (Fin m)) :=
  run d (indicator E) t (splitGraph G J)

lemma remaining_bounds (d : ℕ) (E : Graph (Fin k ⊕ Fin m) → Prop)
    (t : ℕ) (G : Graph (Fin k)) (J : Graph (Fin m)) :
    0 ≤ remaining d E t G J ∧ remaining d E t G J ≤ 1 :=
  prob_bounds _ _ _ _

lemma split_rec {E : Graph (Fin k ⊕ Fin m) → Prop} (he : onSides E)
    (s : Stage d i J) (G : Graph (Fin k)) (t : ℕ) :
    remaining d E (t+1) G J =
      (∑ p ∈ options d univ G, remaining d E t (link G p.1 p.2) J) / splitCount d G J +
      (∑ p ∈ options d univ J, remaining d E t G (link J p.1 p.2)) / splitCount d G J := by
  let f (a b : Fin k ⊕ Fin m) := run d (indicator E) t (link (splitGraph G J) a b)
  have hsum := split_sum d G J f (by intro x y; unfold f; rw [link_comm])
  have hzero (x v) : f (inl x) (inr v) = 0 :=
    run_impossible d E (inl x) (inr v)
      (fun F hF => he F hF _ (inl_leftSide _ _) _ (inr_leftSide _ _)) _
      (Or.inr (Or.inl ⟨rfl,rfl⟩))
  have hz : (∑ p ∈ active d univ G ×ˢ active d univ J, f (inl p.1) (inr p.2)) = 0 :=
    sum_eq_zero fun _ _ => hzero _ _
  rw [hz,mul_zero,add_zero] at hsum
  rw [remaining,run,ite_eq_left (split_nonempty s G),split_count]
  change (∑ p ∈ options d univ (splitGraph G J), f p.1 p.2) / _ = _
  rw [hsum,add_div]
  simp only [f,split_link_left,split_link_right,remaining]

end LateClique
