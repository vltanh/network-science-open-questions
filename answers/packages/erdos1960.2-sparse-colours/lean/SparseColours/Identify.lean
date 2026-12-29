module

public import SparseColours.Erasure

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V]

variable {u : V} {U : Finset V} {x : Graph V} {e : Pair V} {j : ℕ}

/-- Identify the neighbours U at a vertex u absent from the input. -/
def point (u : V) (U : Finset V) (i : V) := if i ∈ U then u else i

def internal (U : Finset V) (e : Pair V) : Prop := e.val.1 ∈ U ∧ e.val.2 ∈ U

def valid (u : V) (U : Finset V) (e : Pair V) : Prop :=
  incident u e ≠ true ∧ ¬ internal U e

def clean (u : V) (U : Finset V) (x : Graph V) := ∀ e ∈ x, valid u U e

@[simp] lemma clean_zero (u : V) (U : Finset V) : clean u U 0 := by simp [clean]

@[simp] lemma clean_cons :
    clean u U (e ::ₘ x) ↔ valid u U e ∧ clean u U x := by simp [clean]

def foldEdge (u : V) (U : Finset V) (e : Pair V) : Pair V :=
  if h : valid u U e then
    ⟨(point u U e.val.1, point u U e.val.2), mem_offDiag.mpr ⟨mem_univ _,mem_univ _,by
      have := ends e
      simp only [valid,ne_eq,incident_iff,internal] at h
      unfold point
      split_ifs <;> grind⟩⟩
  else e

def foldGraph (u : V) (U : Finset V) (x : Graph V) := x.map (foldEdge u U)

lemma folded (h : valid u U e) :
    (foldEdge u U e).val = (point u U e.val.1, point u U e.val.2) := by
  simp [foldEdge,h]

lemma folded_root (h : valid u U e) :
    incident u (foldEdge u U e) = true ↔ meets U e = true := by
  have ht := h.1
  rw [incident_iff,folded h]
  simp only [ne_eq,incident_iff,point,meets,decide_eq_true_eq] at *
  split_ifs <;> grind

lemma folded_out (h : valid u U e) (he : meets U e ≠ true) : foldEdge u U e = e := by
  apply Subtype.ext
  rw [folded h]
  simp only [ne_eq,meets,decide_eq_true_eq,not_or] at he
  simp [point,he]

@[simp] lemma fold_cons : foldGraph u U (e ::ₘ x) = foldEdge u U e ::ₘ foldGraph u U x :=
  Multiset.map_cons _ _ _

lemma folded_rest (h : clean u U x) :
    rest (incident u) (foldGraph u U x) = rest (meets U) x := by
  induction x using Multiset.induction_on with
  | empty => simp [foldGraph,rest]
  | cons a x ih =>
    obtain ⟨ha,hx⟩ := clean_cons.mp h
    rw [fold_cons]
    by_cases he : meets U a = true
    · rw [(incident_step _ ((folded_root ha).mpr he) _).2.1,
        (incident_step _ he _).2.1,ih hx]
    · rw [(absent_step _ (mt (folded_root ha).mp he) _).2.1,
        (absent_step _ he _).2.1,ih hx,folded_out ha he]

lemma isolated (b : Pair V → Bool) {x : Graph V} (h : degree b x = 0) :
    ∀ e ∈ x, b e ≠ true := by
  intro a ha he
  have hm : a ∈ removed b x := Multiset.mem_filter.mpr ⟨ha,he⟩
  rw [Multiset.card_eq_zero.mp h] at hm
  exact Multiset.notMem_zero _ hm

lemma fold_free (hu : degree (incident u) x = 0) (hU : degree (meets U) x = 0) :
    clean u U x ∧ foldGraph u U x = x := by
  have hc (a : Pair V) (ha : a ∈ x) : valid u U a := by
    exact ⟨isolated _ hu a ha,fun h => isolated _ hU a ha
      (by simp [meets,h.1])⟩
  refine ⟨hc,?_⟩
  unfold foldGraph
  exact (Multiset.map_congr (g:=id) rfl fun a ha =>
    folded_out (hc a ha) (isolated _ hU a ha)).trans (Multiset.map_id _)

namespace Frame

variable (p : Frame V)

lemma cost_pull (h : clean u U x) (c : V → Fin p.q) :
    cost p.q x (c ∘ point u U) = cost p.q (foldGraph u U x) c := by
  unfold cost foldGraph
  rw [Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro a ha
  simp [folded (h a ha)]

lemma active_obstruction {r : ℕ} (hx : opt p.q x = r) (hu : u ∈ active p.q x)
    (hU : U = neighbours u (removed (incident u) x))
    (hc : clean u U (rest (incident u) x)) :
    r < opt p.q (foldGraph u U (rest (incident u) x)) := by
  by_contra! hh
  apply identify_fails p.q p.hq x u hu
  obtain ⟨c,hc'⟩ := exists_opt p.q (foldGraph u U (rest (incident u) x))
  refine ⟨c ∘ point u U,c u,?_,?_⟩
  · rw [hx]
    exact (p.cost_pull hc c).le.trans (hc'.le.trans hh)
  · intro a ha hi
    have hm : other u a ∈ U := by
      rw [hU,neighbours,Multiset.mem_toFinset,Multiset.mem_map]
      exact ⟨a,Multiset.mem_filter.mpr ⟨ha,hi⟩,rfl⟩
    simp [point,hm]

end Frame

end SparseColours.Occ
