module

public import MayerRatios.Volume
public import MayerRatios.TestRates

@[expose] public section

namespace MayerRatios.Canon

open Finset SimpleGraph Graft Test
open Test.Block (inner Inside unrooted_sides mem_side)
open scoped Classical
noncomputable section

variable {ι : Type} {s : Finset ι} {G : SimpleGraph (Option ι)}

/-- Labels outside the marked component. -/
def other (s : Finset ι) : Trunk s ↪ Option ι :=
  ⟨fun j => some j.val, fun _ _ h => Subtype.ext (Option.some.inj h)⟩

@[simp] lemma inner_ne_other (s : Finset ι) (a : Inside s) (j : Trunk s) :
    inner s a ≠ other s j :=
  fun e => j.property ((mem_side s j.val).mp ⟨a,e⟩)

@[simp] lemma other_ne_inner (s : Finset ι) (j : Trunk s) (a : Inside s) :
    other s j ≠ inner s a := (inner_ne_other s a j).symm

lemma parts (s : Finset ι) (v : Option ι) :
    (∃ a, inner s a = v) ∨ (∃ b, other s b = v) := unrooted_sides s v

def isolated (s : Finset ι) (G : SimpleGraph (Option ι)) : Prop :=
  ∀ a j, ¬G.Adj (inner s a) (other s j)

lemma isolated.reach (h : isolated s G) {v : Option ι} (hv : G.Reachable none v) :
    ∃ a, inner s a = v := by
  rw [reachable_iff_reflTransGen] at hv
  induction hv with
  | refl => exact ⟨none,rfl⟩
  | @tail u v _ e ih =>
    obtain ⟨a,rfl⟩ := ih
    rcases parts s v with hin|⟨j,rfl⟩
    · exact hin
    exact (h a j e).elim

section
variable [Fintype ι]

/-- Other labels in the component of the distinguished particle. -/
def marked (G : SimpleGraph (Option ι)) : Finset ι :=
  univ.filter fun i => G.Reachable none (some i)

lemma mem_marked {i : ι} : i ∈ marked G ↔ G.Reachable none (some i) := by
  simp [marked]

lemma marked_range (G : SimpleGraph (Option ι)) (v : Option ι) :
    G.Reachable none v ↔ ∃ a, inner (marked G) a = v := by
  cases v with
  | none => exact iff_of_true .rfl ⟨none,rfl⟩
  | some i => rw [mem_side,mem_marked]

lemma marked_lift {v : Option ι} (h : G.Reachable none v) :
    ∃ a, inner (marked G) a = v ∧ (G.comap (inner (marked G))).Reachable none a := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨none,rfl,.rfl⟩
  | @tail u v hr e ih =>
    obtain ⟨a,rfl,ha⟩ := ih
    have hv := ((reachable_iff_reflTransGen _ _).mpr hr).trans e.reachable
    obtain ⟨b,rfl⟩ := (marked_range G v).mp hv
    exact ⟨b,rfl,ha.trans (comap_adj.mpr e).reachable⟩

lemma marked_iff :
    marked G = s ↔ (G.comap (inner s)).Connected ∧ isolated s G := by
  constructor
  · rintro rfl
    constructor
    · apply (connected_iff_exists_forall_reachable _).mpr
      refine ⟨none,fun a => ?_⟩
      obtain ⟨b,he,hr⟩ := marked_lift ((marked_range G _).mpr ⟨a,rfl⟩)
      exact ((inner (marked G)).injective he) ▸ hr
    intro a j e
    exact j.property (mem_marked.mpr (((marked_range G _).mpr ⟨a,rfl⟩).trans e.reachable))
  rintro ⟨hc,hs⟩
  ext i
  rw [mem_marked,← mem_side s i]
  refine ⟨fun h => hs.reach h,?_⟩
  rintro ⟨a,ha⟩
  rw [← ha]
  exact (hc none a).map (show G.comap (inner s) →g G from ⟨inner s,fun h => h⟩)

end

def combine (s : Finset ι) (A : SimpleGraph (Inside s)) (B : SimpleGraph (Trunk s)) :=
  A.map (inner s) ⊔ B.map (other s)

section
variable (s : Finset ι) (A : SimpleGraph (Inside s)) (B : SimpleGraph (Trunk s))

lemma adj_in (a a' : Inside s) :
    (combine s A B).Adj (inner s a) (inner s a') ↔ A.Adj a a' := by
  rw [combine,sup_adj,map_adj_apply,map_adj]
  simp

lemma adj_out (j j' : Trunk s) :
    (combine s A B).Adj (other s j) (other s j') ↔ B.Adj j j' := by
  rw [combine,sup_adj,map_adj,map_adj_apply]
  simp

lemma combine_isolated : isolated s (combine s A B) := by
  intro a j
  rw [combine,sup_adj,map_adj,map_adj]
  simp

lemma inside_eq : (combine s A B).comap (inner s) = A := by
  ext u v
  rw [comap_adj,adj_in]

lemma outside_eq : (combine s A B).comap (other s) = B := by
  ext u v
  rw [comap_adj,adj_out]

end

lemma isolated.restore (h : isolated s G) :
    combine s (G.comap (inner s)) (G.comap (other s)) = G := by
  ext u v
  rcases parts s u with ⟨a,rfl⟩|⟨b,rfl⟩ <;>
    rcases parts s v with ⟨a',rfl⟩|⟨b',rfl⟩
  · rw [adj_in,comap_adj]
  · exact iff_of_false (combine_isolated s _ _ a b') (h a b')
  · rw [adj_comm,adj_comm G]
    exact iff_of_false (combine_isolated s _ _ a' b) (h a' b)
  · rw [adj_out,comap_adj]

def allGraphs (ι : Type) [Fintype ι] : Finset (SimpleGraph ι) := univ

lemma marked_sum [Fintype ι] (s : Finset ι) (w : SimpleGraph (Option ι) → ℝ) :
    (∑ G ∈ (allGraphs (Option ι)).filter (fun J => marked J = s), w G) =
      ∑ A ∈ connectedGraphs (Branch s), ∑ B ∈ allGraphs (Trunk s), w (combine s A B) := by
  rw [← sum_product']
  refine sum_bij' (fun G _ => (G.comap (inner s), G.comap (other s)))
    (fun p _ => combine s p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro G h
    simp only [allGraphs,connectedGraphs,mem_product,mem_filter,mem_univ,true_and,and_true]
    exact (marked_iff.mp (mem_filter.mp h).2).1
  · rintro ⟨A,B⟩ h
    simp only [allGraphs,connectedGraphs,mem_product,mem_filter,mem_univ,true_and,and_true] at h ⊢
    apply marked_iff.mpr
    rw [inside_eq]
    exact ⟨h,combine_isolated s A B⟩
  · intro G h
    exact (marked_iff.mp (mem_filter.mp h).2).2.restore
  · rintro ⟨A,B⟩ _
    simp only [inside_eq,outside_eq]
  · intro G h
    exact congrArg w (marked_iff.mp (mem_filter.mp h).2).2.restore.symm

end
end MayerRatios.Canon
