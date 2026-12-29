module

public import FiberBound.AxisExample

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Axis

namespace Lists

def origin : Point := (1,())

def opp (v : Point) : Point := (v.1⁻¹,())

@[simp] lemma opp_opp (v : Point) : opp (opp v) = v := by simp [opp]

@[simp] lemma to_origin (v : Point) : shift v.1⁻¹ v = origin := by simp [shift_apply,origin]

@[simp] lemma from_origin (v : Point) : shift v.1⁻¹ origin = opp v := by simp [shift_apply,origin,opp]

abbrev Cells := Point → Finset Point

def displaced (C D : Cells) (x : Words) : Prop :=
  ∀ v, D (shift x v) = (C v).map (shift x).toEmbedding

def localValue (f : Cells → Point → ℝ) : Prop :=
  ∀ C D : Cells, ∀ x, displaced C D x → ∀ v, f D (shift x v) = f C v

def valid {Ω : Type} (C : Ω → Cells) : Prop :=
  (∀ ω, cells (C ω)) ∧
  ∀ x : Words, ∃ τ : Equiv.Perm Ω, ∀ ω, displaced (C ω) (C (τ ω)) x

def average (C : Cells) (f : Cells → Point → ℝ) :=
  (∑ v ∈ C origin, f C v) / (C origin).card

lemma exchange {C D : Cells} {v : Point} (hc : cells C) (h : displaced C D v.1⁻¹) :
    opp v ∈ D origin ↔ v ∈ C origin := by
  rw [←to_origin v,h,to_origin v,←from_origin v]
  exact (mem_map' (shift v.1⁻¹).toEmbedding).trans (hc.mem_iff v origin)

variable {Ω : Type} [Fintype Ω] {C : Ω → Cells}

lemma balance (hc : valid C) {f : Cells → Point → ℝ} (hf : localValue f) :
    ∑ ω, average (C ω) f = ∑ ω, f (C ω) origin := by
  choose τ hτ using hc.2
  have h (ω : Ω) :
      ∑ _v ∈ C ω origin, (f (C ω) origin / (C ω origin).card) = f (C ω) origin := by
    have := (hc.1 ω).card_pos origin
    rw [sum_const,nsmul_eq_mul]
    field_simp
  conv_rhs =>
    arg 2; ext ω; rw [←h ω]
  simp only [average,sum_div]
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun p _ => ⟨τ p.2.1⁻¹ p.1,opp p.2⟩)
    (fun p _ => ⟨(τ p.2.1).symm p.1,opp p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨ω,v⟩ hp
    exact mem_sigma.mpr ⟨mem_univ _,(exchange (hc.1 ω) (hτ v.1⁻¹ ω)).mpr (mem_sigma.mp hp).2⟩
  · rintro ⟨ω,v⟩ hp
    have hm : v ∈ C ω origin := (mem_sigma.mp hp).2
    have he := hτ v.1 ((τ v.1).symm ω)
    rw [Equiv.apply_symm_apply] at he
    have hi : displaced (C ((τ v.1).symm ω)) (C ω) (opp v).1⁻¹ := by simpa [opp]
    refine mem_sigma.mpr ⟨mem_univ _,(exchange (hc.1 _) hi).mp ?_⟩
    simpa using hm
  · rintro ⟨ω,v⟩ _
    simp [opp]
  · rintro ⟨ω,v⟩ _
    simp [opp]
  rintro ⟨ω,v⟩ hp
  have hm : v ∈ C ω origin := (mem_sigma.mp hp).2
  have he := hτ v.1⁻¹ ω
  have hf' := hf _ _ _ he v
  have hh := he v
  rw [to_origin] at hf' hh
  dsimp
  rw [hf',hh,(hc.1 ω).2 _ _ hm,card_map]


def degree (C : Cells) (v : Point) := induced (adjacent Triple.A₀) (C v) v

lemma degree_local : localValue degree := by
  intro C D x h v
  have he := (axisGraph Triple.A₀ (by simp [Triple.A₀]) (by simp [Triple.A₀])).1.1
  rw [degree,h,←frame_shift,induced_map _ (he.move_iff _)]
  rfl

lemma average_degree (C : Cells) (hc : cells C) :
    average C degree = meanCell (induced (adjacent Triple.A₀)) (C origin) := by
  rw [average,meanCell]
  congr 1
  apply sum_congr rfl
  intro v hv
  rw [degree,hc.2 _ _ hv]

lemma root_eq : frame 1 = origin := by simp [origin,frame]

def outcome (C : Ω → Cells) := (∑ ω, degree (C ω) origin) / Fintype.card Ω

lemma realizes [Nonempty Ω] (h : valid C) :
    outcome C ∈ Virtual.periodic (adjacent Triple.A₀) frame := by
  refine ⟨Ω,inferInstance,C,inferInstance,h.1,?_,?_⟩
  · intro g
    have he : move frame g = shift g⁻¹ := by simpa using frame_shift g⁻¹
    rw [he]
    exact h.2 _
  rw [root_eq]
  rfl

lemma extract {b : ℝ} (h : b ∈ Virtual.periodic (adjacent Triple.A₀) frame) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (C : Ω → Cells),
      valid C ∧ outcome C = b := by
  obtain ⟨Ω,i,C,hn,hc,hs,rfl⟩ := h
  refine ⟨Ω,i,hn,C,⟨hc,fun x => ?_⟩,?_⟩
  · have hm := hs x⁻¹
    rw [frame_shift] at hm
    exact hm
  rw [root_eq]
  rfl

end Lists

end Axis

end FiberBound
