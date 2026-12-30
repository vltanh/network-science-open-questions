module

public import FiberBound.RenewalClusters

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

open MeasureTheory Relation

namespace Renewal

variable {V G Ω : Type} [Group G]
variable {R : V → V → Prop} {e : G ≃ V} {S : Finset G}

/-- Membership of at most one marked vertex in a candidate cell. -/
def sparse (I : V → Prop) (K : Finset V) :=
  ∀ v ∈ K, I v → ∀ w ∈ K, I w → w = v

/-- Discard a proposed merger if it would identify different marked vertices. -/
def thin (I : V → Prop) (D : V → Finset V) (v : V) :=
  if sparse I (D v) then D v else {v}

lemma thin_cells (I : V → Prop) {D : V → Finset V} (hd : cells D) : cells (thin I D) := by
  refine ⟨fun v => ?_,fun v w h => ?_⟩
  · unfold thin
    split
    · exact hd.1 v
    · exact mem_singleton_self _
  · unfold thin at h ⊢
    split at h
    · rename_i ht
      rw [hd.2 v w h,ite_eq_left ht,ite_eq_left ht]
    · rw [mem_singleton.mp h]

lemma thin_sparse (I : V → Prop) (D : V → Finset V) (v : V) : sparse I (thin I D v) := by
  unfold thin
  split
  · assumption
  · exact fun _ hu _ _ hw _ => (mem_singleton.mp hw).trans (mem_singleton.mp hu).symm

lemma thin_map {I I' : V → Prop} {D D' : V → Finset V} (π : Equiv.Perm V)
    (hi : ∀ v, I' (π v) ↔ I v)
    (hd : ∀ v, D' (π v) = (D v).map π.toEmbedding) (v : V) :
    thin I' D' (π v) = (thin I D v).map π.toEmbedding := by
  have hs : sparse I' (D' (π v)) ↔ sparse I (D v) := by
    constructor
    · intro h x hx ix y hy iy
      exact π.injective (h _ (by simp [hd,hx]) ((hi x).mpr ix)
        _ (by simp [hd,hy]) ((hi y).mpr iy))
    · intro h x hx ix y hy iy
      obtain ⟨u,rfl⟩ := π.surjective x
      obtain ⟨w,rfl⟩ := π.surjective y
      exact congrArg π (h u (by simpa [hd] using hx) ((hi u).mp ix)
        w (by simpa [hd] using hy) ((hi w).mp iy))
  simp only [thin,hs]
  split
  · exact hd v
  · simp

variable [MeasurableSpace Ω] {μ : Measure Ω} {B : Ω → V → V → Prop}

lemma thin_readable [Countable V] {I : Ω → V → Prop} {D : Ω → V → Finset V}
    (hi : ∀ v, Measurable fun ω => I ω v) (hd : readable D) :
    readable fun ω => thin (I ω) (D ω) := by
  refine readable_of_mem fun v w => ?_
  have hs : Measurable fun ω => sparse (I ω) (D ω v) :=
    Measurable.forall fun x => (readable_mem hd v x).imp ((hi x).imp (Measurable.forall
      fun y => (readable_mem hd v y).imp ((hi y).imp measurable_const)))
  have eq : (fun ω => w ∈ thin (I ω) (D ω) v) =
      fun ω => if sparse (I ω) (D ω v) then w ∈ D ω v else w ∈ ({v} : Finset V) := by
    funext ω
    unfold thin
    split <;> rfl
  rw [eq]
  exact Measurable.ite (measurableSet_setOfPred.mpr hs) (readable_mem hd v w) measurable_const

namespace Law

variable (h : Law R e μ B)

lemma sparse_union (ω : Ω) (v w : V) (hv : ¬marked (B ω) v) :
    sparse (marked (B ω)) (h.pieces ω v ∪ h.pieces ω w) := by
  have eq (u : V) (hu : u ∈ h.pieces ω v ∪ h.pieces ω w) (hi : marked (B ω) u) :
      u = w := by
    have hw := (mem_union.mp hu).resolve_left fun h' => h.pieces_clear ω h' hv hi
    exact (h.pieces_pin ω (((h.pieces_cells ω).mem_iff _ _).mp hw) hi).symm
  exact fun _ hx ix _ hy iy => (eq _ hy iy).trans (eq _ hx ix).symm

lemma sparse_merge (ω : Ω) (D : V → Finset V) (v : V) :
    sparse (marked (B ω)) (merge (h.pieces ω) (thin (marked (B ω)) D) v) := by
  unfold merge
  split
  · exact thin_sparse _ _ _
  · intro u hu iu w hw iw
    rw [← (h.pieces_cells ω).2 v u hu] at hw
    exact h.pieces_pin ω hw iu

/-- If every finite component contains the neighbors of each of its vertices,
connectedness forces every vertex into a single component. -/
lemma marked_of_closed [Infinite V] (he : cayley R e S) (ω : Ω)
    (hω : ∀ g : G, ¬marked (B ω) (e g) → ∀ s ∈ S, e (g*s) ∈ h.pieces ω (e g)) :
    marked (B ω) (e 1) := by
  by_contra hf
  have hall (g : G) : e g ∈ h.pieces ω (e 1) := by
    have hg : g ∈ Subgroup.closure (S : Set G) := by rw [he.2.2.1]; trivial
    refine Subgroup.closure_induction_right (p := fun x _ => e x ∈ h.pieces ω (e 1))
      ((h.pieces_cells ω).1 _) ?_ ?_ hg
    · intro x _ s hs ih
      rw [← (h.pieces_cells ω).2 _ _ ih]
      exact hω x (h.pieces_clear ω ih hf) s hs
    · intro x _ s hs ih
      rw [← (h.pieces_cells ω).2 _ _ ih]
      exact hω x (h.pieces_clear ω ih hf) _ (he.2.1 _ hs)
  refine Set.infinite_univ.not_finite ((h.pieces ω (e 1)).finite_toSet.subset ?_)
  intro v _
  obtain ⟨g,rfl⟩ := e.surjective v
  exact hall g

/-- A boundary edge of a finite root component has a fixed finite pair of pieces
with positive probability. The other endpoint can be marked. -/
lemma boundary [Countable V] [Infinite V] [IsProbabilityMeasure μ] (he : cayley R e S)
    (hp : μ.real {ω | marked (B ω) (e 1)} < 1) :
    ∃ s ∈ S, ∃ K : Finset V, e 1 ∈ K ∧
      0 < μ {ω | ¬marked (B ω) (e 1) ∧ e s ∉ h.pieces ω (e 1) ∧
        K = h.pieces ω (e 1) ∪ h.pieces ω (e s)} := by
  by_contra! hn
  let : Countable G := e.countable_iff.mpr inferInstance
  have hu : ∀ᵐ ω ∂μ, ¬marked (B ω) (e 1) → ∀ s ∈ S, e s ∈ h.pieces ω (e 1) := by
    have hk : ∀ᵐ ω ∂μ, ∀ s ∈ S, ∀ K : Finset V, e 1 ∈ K →
        ¬ (¬marked (B ω) (e 1) ∧ e s ∉ h.pieces ω (e 1) ∧
          K = h.pieces ω (e 1) ∪ h.pieces ω (e s)) := by
      refine ae_all_iff.mpr fun s => ae_all_iff.mpr fun hs =>
        ae_all_iff.mpr fun K => ae_all_iff.mpr fun hK => ?_
      rw [ae_iff]
      simp only [not_not]
      exact nonpos_iff_eq_zero.mp (hn s hs K hK)
    exact hk.mono fun ω hω hf s hs => of_not_not fun hh =>
      hω s hs _ (mem_union_left _ ((h.pieces_cells ω).1 _)) ⟨hf,hh,rfl⟩
  have ht : ∀ᵐ ω ∂μ, ∀ g : G, ¬marked (B ω) (e g) → ∀ s ∈ S,
      e (g*s) ∈ h.pieces ω (e g) := by
    refine ae_all_iff.mpr fun g => ?_
    obtain ⟨τ,hτ,hg⟩ := h.shift g⁻¹
    filter_upwards [hτ.quasiMeasurePreserving.ae hu] with ω hω
    intro hf s hs
    have h₁ : move e g⁻¹ (e g) = e 1 := by simp [move_apply]
    have h₂ : move e g⁻¹ (e (g*s)) = e s := by simp [move_apply]
    have hf' : ¬marked (B (τ ω)) (e 1) := by
      rw [← h₁,marked_map _ (hg ω)]
      exact hf
    have hh := hω hf' s hs
    rwa [← h₁,← h₂,h.pieces_map τ _ hg,mem_map_equiv,Equiv.symm_apply_apply] at hh
  have hu' : {ω | marked (B ω) (e 1)} =ᵐ[μ] Set.univ :=
    ht.mono fun ω hω => iff_of_true (h.marked_of_closed he ω hω) trivial
  exact hp.ne ((measureReal_congr hu').trans probReal_univ)

end Law
end Renewal
end FiberBound
