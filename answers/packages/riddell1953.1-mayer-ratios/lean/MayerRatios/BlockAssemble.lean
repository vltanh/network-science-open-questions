module

public import MayerRatios.BlockConnected

@[expose] public section

namespace MayerRatios.Test.Block

open Finset SimpleGraph Graft
open scoped Classical
noncomputable section

variable {ι : Type} {s : Finset ι}

def spoke (s : Finset ι) (a : Inside s) := s(none,left s a)

lemma spoke_injective (s : Finset ι) : Function.Injective (spoke s) := by
  intro a b h
  rcases Sym2.eq_iff.mp h with ⟨_,he⟩|⟨he,_⟩
  · exact (left s).injective he
  · exact (root_ne_left s b he).elim

def rays (s : Finset ι) (U : Finset (Inside s)) : SimpleGraph (Full ι) :=
  fromEdgeSet ↑(U.image (spoke s))

/-- All edges within the two sides, together with the contacts to the test particle. -/
def assemble (s : Finset ι) (A : SimpleGraph (Inside s)) (B : SimpleGraph (Outside s))
    (U : Finset (Inside s)) : SimpleGraph (Full ι) :=
  A.map (left s) ⊔ B.map (right s) ⊔ rays s U

variable (s : Finset ι) (A : SimpleGraph (Inside s)) (B : SimpleGraph (Outside s))
    (U : Finset (Inside s))

lemma assembled_left (a a' : Inside s) :
    (assemble s A B U).Adj (left s a) (left s a') ↔ A.Adj a a' := by
  rw [assemble,sup_adj,sup_adj,map_adj_apply,map_adj]
  simp [rays,fromEdgeSet_adj,spoke]

lemma assembled_right (b b' : Outside s) :
    (assemble s A B U).Adj (right s b) (right s b') ↔ B.Adj b b' := by
  rw [assemble,sup_adj,sup_adj,map_adj_apply,map_adj]
  simp [rays,fromEdgeSet_adj,spoke]

lemma assembled_mixed (a : Inside s) (b : Outside s) :
    (assemble s A B U).Adj (left s a) (right s b) ↔ a ∈ U ∧ b = none := by
  rw [assemble,sup_adj,sup_adj,map_adj,map_adj]
  simp [rays,fromEdgeSet_adj,spoke,eq_comm (a := none) (b := right s b),
    (left s).injective.eq_iff]

lemma assembled_separated : Separated s (assemble s A B U) :=
  fun a b h => ((assembled_mixed s A B U a b).mp h).2

lemma assembled_portion : portion s (assemble s A B U) = A := by
  ext i j
  rw [portion,comap_adj,assembled_left]

lemma assembled_remainder : remainder s (assemble s A B U) = B := by
  ext i j
  rw [remainder,comap_adj,assembled_right]

lemma assembled_contacts : contacts s (assemble s A B U) = U := by
  ext i
  rw [contact_iff]
  exact (assembled_mixed s A B U i none).trans (and_iff_left rfl)

variable {s}

lemma Separated.mixed {G : SimpleGraph (Full ι)} (hs : Separated s G)
    (a : Inside s) (b : Outside s) :
    G.Adj (left s a) (right s b) ↔ a ∈ contacts s G ∧ b = none := by
  constructor
  · intro h
    have hb := hs a b h
    subst b
    exact ⟨contact_iff.mpr h,rfl⟩
  · rintro ⟨h,rfl⟩
    exact contact_iff.mp h

lemma Separated.restore {G : SimpleGraph (Full ι)} (hs : Separated s G) :
    assemble s (portion s G) (remainder s G) (contacts s G) = G := by
  ext u v
  rcases sides s u with ⟨a,rfl⟩|⟨b,rfl⟩ <;>
    rcases sides s v with ⟨a',rfl⟩|⟨b',rfl⟩
  · rw [assembled_left,portion,comap_adj]
  · rw [assembled_mixed,hs.mixed]
  · rw [adj_comm,adj_comm G,assembled_mixed,hs.mixed]
  · rw [assembled_right,remainder,comap_adj]

variable [Fintype ι]

abbrev Pieces (s : Finset ι) :=
  SimpleGraph (Inside s) × SimpleGraph (Outside s) × Finset (Inside s)

def choices (s : Finset ι) : Finset (Pieces s) :=
  connectedGraphs (Branch s) ×ˢ (connectedGraphs (Trunk s) ×ˢ
    ((univ : Finset (Finset (Inside s))).filter Finset.Nonempty))

lemma choices_iff {A : SimpleGraph (Inside s)} {B : SimpleGraph (Outside s)}
    {U : Finset (Inside s)} :
    (A,B,U) ∈ choices s ↔ A.Connected ∧ B.Connected ∧ U.Nonempty := by
  simp [choices,connectedGraphs]

lemma fiber_iff {G : SimpleGraph (Full ι)} :
    G ∈ (connectedGraphs (Option ι)).filter (fun J => piece J = s) ↔ Suitable s G := by
  simp [connectedGraphs,suitable_iff]

/-- Split a connected graph at the component of the marked vertex. -/
lemma fiber_sum (s : Finset ι) (w : SimpleGraph (Full ι) → ℝ) :
    (∑ G ∈ (connectedGraphs (Option ι)).filter (fun J => piece J = s), w G) =
      ∑ L ∈ connectedGraphs (Branch s), ∑ R ∈ connectedGraphs (Trunk s),
        ∑ T ∈ (univ : Finset (Finset (Inside s))).filter Finset.Nonempty, w (assemble s L R T) := by
  trans ∑ p ∈ choices s, w (assemble s p.1 p.2.1 p.2.2)
  · refine sum_bij' (fun G _ => (portion s G,remainder s G,contacts s G))
      (fun p _ => assemble s p.1 p.2.1 p.2.2) ?_ ?_ ?_ ?_ ?_
    · intro G h
      obtain ⟨ha,hb,hu,_⟩ := fiber_iff.mp h
      exact choices_iff.mpr ⟨ha,hb,hu⟩
    · rintro ⟨A,B,U⟩ hp
      obtain ⟨ha,hb,hu⟩ := choices_iff.mp hp
      apply fiber_iff.mpr
      simp only [Suitable,assembled_portion,assembled_remainder,assembled_contacts]
      exact ⟨ha,hb,hu,assembled_separated s A B U⟩
    · intro G h
      exact (fiber_iff.mp h).2.2.2.restore
    · rintro ⟨A,B,U⟩ _
      simp only [assembled_portion,assembled_remainder,assembled_contacts]
    · intro G h
      exact congrArg w (fiber_iff.mp h).2.2.2.restore.symm
  · simp only [choices,sum_product]

end
end MayerRatios.Test.Block
