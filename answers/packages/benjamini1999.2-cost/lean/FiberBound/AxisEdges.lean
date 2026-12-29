module

public import FiberBound.AxisGates

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Axis

namespace Edges

abbrev Arc := Σ _ : Gate, ℕ × ℕ
abbrev Pair := Σ _ : Point, Point

def source (p : Arc) : Point := point p.1.1 p.2.1
def target (p : Arc) : Point := point (turn p.1).1 p.2.2

def read (p : Arc) : Pair := ⟨source p,target p⟩

def arcs (A : Finset ℕ) (K : Finset Point) : Finset Arc :=
  ((starts A K) ×ˢ univ).sigma fun e =>
    slots A K e.1 ×ˢ slots A K (turn e).1

def links (A : Finset ℕ) (K : Finset Point) : Finset Pair :=
  K.sigma fun v => K.filter (adjacent A v)

variable {A : Finset ℕ} {K : Finset Point}

lemma is_arc (p : Arc) : p ∈ arcs A K ↔
    p.2.1 ∈ slots A K p.1.1 ∧ p.2.2 ∈ slots A K (turn p.1).1 := by
  simp only [arcs,mem_sigma,mem_product,mem_univ,and_true,mem_starts]
  exact ⟨And.right,fun h => ⟨⟨_,h.1⟩,h⟩⟩

lemma signed (p : Arc) :
    (target p).1 * (source p).1⁻¹ = jump p.2.1 p.2.2 p.1.2 := by
  simp [source,target,point,turn,jump,mul_assoc]

lemma unique : Function.Injective read := by
  rintro ⟨⟨x,d⟩,i,j⟩ ⟨⟨y,e⟩,m,n⟩ h
  have hh := congrArg (fun q : Pair => q.2.1*q.1.1⁻¹) h
  change (target _).1 * (source _).1⁻¹ = (target _).1 * (source _).1⁻¹ at hh
  rw [signed,signed] at hh
  obtain ⟨hi,hj,hd⟩ := jump_inj hh
  change i = m at hi
  change j = n at hj
  change d = e at hd
  subst m n e
  have he := congrArg (fun q : Pair => q.1.1) h
  change horiz^i * x = horiz^i * y at he
  rw [mul_left_cancel he]

lemma count_arcs (A : Finset ℕ) (K : Finset Point) :
    (arcs A K).card = (links A K).card := by
  refine card_bij (fun p _ => read p) ?_ (fun _ _ _ _ h => unique h) ?_
  · intro p hp
    obtain ⟨h₁,h₂⟩ := (is_arc _).mp hp
    obtain ⟨hi,hv⟩ := mem_slots.mp h₁
    obtain ⟨hj,hw⟩ := mem_slots.mp h₂
    refine mem_sigma.mpr ⟨hv,mem_filter.mpr ⟨hw,?_⟩⟩
    change (target p).1 * (source p).1⁻¹ ∈ jumps A
    rw [signed]
    exact jump_mem hi hj _
  rintro ⟨v,w⟩ h
  obtain ⟨hv,hf⟩ := mem_sigma.mp h
  obtain ⟨hw,he⟩ := mem_filter.mp hf
  change w.1 * v.1⁻¹ ∈ jumps A at he
  obtain ⟨i,hi,j,hj,d,hd⟩ := mem_jumps.mp he
  let p : Arc := ⟨((horiz^i)⁻¹*v.1,d),i,j⟩
  have hs : source p = v := Prod.ext (mul_inv_cancel_left _ _) rfl
  have ht : target p = w := by
    refine Prod.ext ?_ (Subsingleton.elim ..)
    have ht := signed p
    rw [hs] at ht
    exact mul_right_cancel (ht.trans hd)
  refine ⟨p,(is_arc p).mpr ⟨mem_slots.mpr ⟨hi,?_⟩,mem_slots.mpr ⟨hj,?_⟩⟩,?_⟩
  · change source p ∈ K
    rwa [hs]
  · change target p ∈ K
    rwa [ht]
  rw [read,hs,ht]

def reverse (p : Arc) : Arc := ⟨turn p.1,p.2.2,p.2.1⟩

@[simp] lemma reverse_reverse (p : Arc) : reverse (reverse p) = p := by
  simp [reverse]

lemma reverse_arc {p : Arc} (hp : p ∈ arcs A K) : reverse p ∈ arcs A K := by
  rw [is_arc] at hp ⊢
  simp [reverse,hp]

lemma count_half (A : Finset ℕ) (K : Finset Point) (r : Words) :
    (arcs A K).card = 2 * ∑ e ∈ gates A K r,
      (slots A K e.1).card * (slots A K (turn e).1).card := by
  let q := fun p : Arc => toward r p.1
  have twice : #{p ∈ arcs A K | q p} = #{p ∈ arcs A K | ¬ q p} := by
    refine card_bij' (fun p _ => reverse p) (fun p _ => reverse p) ?_ ?_
      (fun p _ => reverse_reverse p) (fun p _ => reverse_reverse p)
    · intro p h
      obtain ⟨hp,hq⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨reverse_arc hp,not_not.mpr hq ∘ (toward_flip _ _).mp⟩
    intro p h
    obtain ⟨hp,hq⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨reverse_arc hp,(toward_flip _ _).mpr hq⟩
  have split : {p ∈ arcs A K | q p} = (gates A K r).sigma
      (fun e => slots A K e.1 ×ˢ slots A K (turn e).1) := by
    ext p
    simp [arcs,gates,q,and_assoc,and_left_comm,and_comm]
  rw [←card_filter_add_card_filter_not (s := arcs A K) q,←twice,split,
    card_sigma,two_mul]
  simp only [card_product]

end Edges

def edgeCount (A : Finset ℕ) (K : Finset Point) (r : Words) :=
  ∑ e ∈ gates A K r, (slots A K e.1).card * (slots A K (turn e).1).card

lemma total_edges (A : Finset ℕ) (K : Finset Point) (r : Words) :
    ∑ v ∈ K, induced (adjacent A) K v = 2 * (edgeCount A K r : ℝ) := by
  unfold induced edgeCount
  have h := (Edges.count_arcs A K).symm.trans (Edges.count_half A K r)
  rw [Edges.links,card_sigma] at h
  exact_mod_cast h

end Axis

end FiberBound
