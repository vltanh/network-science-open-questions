module

public import OddDiameter.Minimum
public import Mathlib.Data.Fintype.Sum

@[expose] public section

open Finset
open scoped Classical

namespace OddDiameter.Triangle

variable {s i j n : ℕ}

abbrev Edge := {e : Fin 3 × Fin 3 // e.1 ≠ e.2}

abbrev Vertex (s : ℕ) := Fin 3 ⊕ (Edge × Fin s)

def exits (v : Fin 3) : Finset Edge := univ.filter (fun e => e.val.1 = v)

def point (s : ℕ) (e : Edge) (i : ℕ) : Vertex s :=
  if h : i < s then .inr (e, ⟨i, h⟩) else .inl e.val.2

def graph (s : ℕ) : Vertex s → Finset (Vertex s) :=
  Sum.elim (fun v => (exits v).image fun e => point s e 0)
    (fun p => {point s p.1 (p.2.val+1)})

lemma edge_count : Fintype.card Edge = 6 := by decide

lemma exits_card (v : Fin 3) : (exits v).card = 2 := by
  have h : ∀ v, (exits v).card = 2 := by decide
  exact h v

lemma mem_exits {e : Edge} {v : Fin 3} : e ∈ exits v ↔ e.val.1 = v := by simp [exits]

lemma point_fin (e : Edge) (v : Fin s) : point s e v.val = .inr (e, v) := by
  simp [point, v.isLt]

lemma finish (s : ℕ) (e : Edge) : point s e s = .inl e.val.2 := by simp [point]

lemma simple (hs : 1 ≤ s) : ∀ v, v ∉ graph s v := by
  rintro (i|⟨e,v⟩) he
  · obtain ⟨e, _, h⟩ := mem_image.mp he
    simp [point, show 0 < s by omega] at h
  · have hh := mem_singleton.mp he
    change Sum.inr (e,v) = point s e (v.val+1) at hh
    unfold point at hh
    split at hh
    · have := congrArg (fun z : Edge × Fin s => z.2.val) (Sum.inr.inj hh)
      change v.val = v.val+1 at this
      omega
    · contradiction

lemma order (s : ℕ) : Fintype.card (Vertex s) = 6*s+3 := by
  rw [Fintype.card_sum, Fintype.card_prod, edge_count, Fintype.card_fin, Fintype.card_fin]
  omega

lemma degree (hs : 1 ≤ s) (i : Fin 3) : (graph s (.inl i)).card = 2 := by
  change ((exits i).image fun e => point s e 0).card = 2
  rw [card_image_of_injOn, exits_card]
  intro e _ f _ h
  simp [point, show 0 < s by omega] at h
  exact h

lemma arc_count (hs : 1 ≤ s) : size (graph s) = 6*s+6 := by
  have ht : ∀ v : Edge × Fin s, (graph s (.inr v)).card = 1 := fun v => card_singleton _
  unfold size
  rw [Fintype.sum_sum_type]
  simp only [degree hs, ht, sum_const, card_univ, Fintype.card_prod, edge_count,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, mul_one]
  omega

lemma follow (e : Edge) (h : i+j ≤ s) :
    Run (graph s) (point s e i) (point s e (i+j)) j := by
  induction j generalizing i with
  | zero => exact .stop _
  | succ j ih =>
    rw [show i+(j+1) = (i+1)+j by omega]
    refine .step ?_ (ih (by omega))
    simp [point, graph, show i < s by omega]

lemma enter (e : Edge) (hi : i ≤ s) :
    Walk (graph s) (.inl e.val.1) (point s e i) (i+1) := by
  have hs : point s e 0 ∈ graph s (.inl e.val.1) :=
    mem_image.mpr ⟨e, mem_exits.mpr rfl, rfl⟩
  refine .step hs ?_
  simpa using (follow e (i := 0) (j := i) (s := s) (by omega)).walk

lemma leave (e : Edge) (v : Fin s) :
    Walk (graph s) (.inr (e, v)) (.inl e.val.2) (s-v.val) := by
  have h := follow (s := s) e (i := v.val) (j := s-v.val) (by omega)
  rw [point_fin, Nat.add_sub_of_le v.isLt.le, finish] at h
  exact h.walk

lemma edge (s : ℕ) {a b : Fin 3} (h : a ≠ b) :
    Walk (graph s) (.inl a) (.inl b) (s+1) := by
  have hr := enter (s := s) ⟨(a,b), h⟩ le_rfl
  rw [finish] at hr
  exact hr

lemma connection (s : ℕ) (a b : Fin 3) :
    ∃ i ≤ s+1, Walk (graph s) (.inl a) (.inl b) i := by
  by_cases h : a = b
  · subst b; exact ⟨0, Nat.zero_le _, .stop _⟩
  exact ⟨_, le_rfl, edge s h⟩

lemma within (hs : 1 ≤ s) : Within (graph s) (3*s+1) := by
  rintro (a|⟨e,v⟩) (b|⟨f,u⟩)
  · by_cases h : a = b
    · subst b
      obtain ⟨c, hc⟩ : ∃ c, a ≠ c := by
        by_cases he : a = 0
        · exact ⟨1, by rw [he]; decide⟩
        exact ⟨0, he⟩
      exact ⟨_, by omega, by omega, (edge s hc).append (edge s hc.symm)⟩
    exact ⟨_, by omega, by omega, edge s h⟩
  · obtain ⟨j, hj, hw⟩ := connection s a f.val.1
    have h := enter f u.isLt.le
    rw [point_fin] at h
    exact ⟨_, by omega, by omega, hw.append h⟩
  · obtain ⟨j, hj, hw⟩ := connection s e.val.2 b
    exact ⟨_, by omega, by omega, (leave e v).append hw⟩
  obtain ⟨j, hj, hw⟩ := connection s e.val.2 f.val.1
  have h := enter f u.isLt.le
  rw [point_fin] at h
  exact ⟨_, by omega, by omega, ((leave e v).append hw).append h⟩

end OddDiameter.Triangle
