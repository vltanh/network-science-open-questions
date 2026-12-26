module

public import OddDiameter.Cover
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

open Finset
open scoped Classical

namespace OddDiameter.Flower

variable {I : Type} {D : I → ℕ} {k s t : ℕ}

abbrev Vertex (D : I → ℕ) := Option (Σ i, Fin (D i))

def point (D : I → ℕ) (i : I) (s : ℕ) : Vertex D :=
  if h : s < D i then some ⟨i, ⟨s, h⟩⟩ else none

lemma point_fin (i : I) (v : Fin (D i)) : point D i v.val = some ⟨i, v⟩ := by
  simp [point, v.isLt]

lemma finish (D : I → ℕ) (i : I) : point D i (D i) = none := by simp [point]

variable [Fintype I]

noncomputable def graph (D : I → ℕ) : Vertex D → Finset (Vertex D)
  | none => univ.image fun i => point D i 0
  | some ⟨i, v⟩ => {point D i (v.val+1)}

lemma simple (hp : ∀ i, 0 < D i) : ∀ v, v ∉ graph D v := by
  rintro (_|⟨i,v⟩) he
  · obtain ⟨j, _, hj⟩ := mem_image.mp he
    simp [point, hp] at hj
  · have hh := mem_singleton.mp he
    change some (Sigma.mk i v) = point D i (v.val+1) at hh
    unfold point at hh
    split at hh
    · have hs := congrArg (fun z : Σ j, Fin (D j) => z.2.val) (Option.some.inj hh)
      exact Nat.ne_of_lt (Nat.lt_succ_self _) hs
    · contradiction

lemma follow (D : I → ℕ) (i : I) (ht : s+t ≤ D i) :
    Run (graph D) (point D i s) (point D i (s+t)) t := by
  induction t generalizing s with
  | zero => exact .stop _
  | succ t ih =>
    rw [show s+(t+1) = (s+1)+t by omega]
    refine .step ?_ (ih (by omega))
    simp [point, show s < D i by omega, graph]

lemma on_petal (D : I → ℕ) (i : I) (hs : s ≤ t) (ht : t ≤ D i) :
    Walk (graph D) (point D i s) (point D i t) (t-s) := by
  have h := follow D i (s := s) (t := t-s) (by omega)
  rw [show s+(t-s) = t by omega] at h
  exact h.walk

lemma enter (D : I → ℕ) (i : I) (ht : t ≤ D i) :
    Walk (graph D) none (point D i t) (t+1) := by
  refine .step (show point D i 0 ∈ graph D none from
    mem_image.mpr ⟨i, mem_univ _, rfl⟩) ?_
  simpa using on_petal D i (Nat.zero_le t) ht

lemma leave (D : I → ℕ) (i : I) (v : Fin (D i)) :
    Walk (graph D) (some ⟨i,v⟩) none (D i-v.val) := by
  have h := on_petal D i v.isLt.le le_rfl
  rwa [point_fin, finish] at h

theorem within (hk : 1 ≤ k) (d : I) (hd : D d = k+1)
    (hb : ∀ i, i ≠ d → D i ≤ k) : Within (graph D) (2*k+1) := by
  have hm : ∀ i, D i ≤ k+1 := by
    intro i
    by_cases he : i = d
    · rw [he, hd]
    · exact (hb i he).trans (by omega)
  rintro (_|⟨i,v⟩) (_|⟨j,w⟩)
  · have h := enter D d le_rfl
    rw [finish] at h
    exact ⟨_, by omega, by omega, h⟩
  · have h := enter D j w.isLt.le
    rw [point_fin] at h
    exact ⟨_, by omega, by have := hm j; omega, h⟩
  · exact ⟨_, by omega, by have := hm i; omega, leave D i v⟩
  · by_cases he : i = j
    · subst j
      by_cases ht : v.val < w.val
      · have h := on_petal D i ht.le w.isLt.le
        rw [point_fin, point_fin] at h
        exact ⟨_, by omega, by have := hm i; omega, h⟩
      · have h := enter D i w.isLt.le
        rw [point_fin] at h
        exact ⟨_, by omega, by have := hm i; omega, (leave D i v).append h⟩
    · have h₁ := hm i
      have h₂ := hm j
      have h₃ : D i + D j ≤ 2*k+1 := by
        by_cases h : i = d
        · have := hb j (fun e => he (h.trans e.symm))
          omega
        · have := hb i h
          omega
      have h := enter D j w.isLt.le
      rw [point_fin] at h
      exact ⟨_, by omega, by omega, (leave D i v).append h⟩

theorem order (D : I → ℕ) : Fintype.card (Vertex D) = (∑ i, D i) + 1 := by
  simp [Vertex, Fintype.card_option]

theorem arc_count (hp : ∀ i, 0 < D i) : size (graph D) = Fintype.card I + ∑ i, D i := by
  have ht : (graph D none).card = Fintype.card I := by
    rw [graph, card_image_of_injOn, card_univ]
    intro i _ j _ he
    simp [point, hp] at he
    exact he.1
  have hu : ∀ v : Σ i, Fin (D i), (graph D (some v)).card = 1 := by
    rintro ⟨i,v⟩
    simp [graph]
  rw [size, Fintype.sum_option, ht]
  simp [hu]

end OddDiameter.Flower
