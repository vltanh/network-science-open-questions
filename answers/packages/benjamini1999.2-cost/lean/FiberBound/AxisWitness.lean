module

public import FiberBound.AxisRows

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Axis

namespace Tariff

open Triple

variable {C : Point → Finset Point} {K : Finset Point} {v w u : Point}
variable {x y z : Words} {i j : ℕ}

def record (C : Point → Finset Point) (v : Point) : Prop :=
  row v.1 = part (C v) (lineOf v)

def prior (v : Point) : Point := ((horiz^2)⁻¹*v.1,())

def witness (C : Point → Finset Point) (v : Point) : Prop := record C (prior v)

lemma in_cell (hv : record C v) (hi : i ∈ A₀) : point v.1 i ∈ C v := by
  have h : point v.1 i ∈ row v.1 := mem_image_of_mem _ hi
  rw [hv] at h
  exact (in_part.mp h).1

lemma intersect (hc : cells C) (hv : record C v) (hw : record C w)
    (hi : i ∈ A₀) (hj : j ∈ A₀) (h : point v.1 i = point w.1 j) : v = w := by
  have he : C v = C w := by
    rw [←hc.2 _ _ (in_cell hv hi),h,hc.2 _ _ (in_cell hw hj)]
  have hl : lineOf v = lineOf w := by
    simpa only [lineOf,show ∀ x i, lineId (point x i).1 = lineId x from line_point]
      using congrArg lineOf h
  have eq : row v.1 = row w.1 := by rw [hv,hw,he,hl]
  have hi' (t : ℕ) (ht : t ∈ A₀) : point v.1 t ∈ row w.1 := by
    rw [←eq]
    exact mem_image_of_mem _ ht
  exact Prod.ext (same_row a_zero (by simp [A₀] : 1 ∈ A₀) (by decide)
    (hi' _ a_zero) (hi' _ (by simp [A₀]))) rfl

lemma unique_witness (hc : cells C) (hi : i ∈ A₀) (hj : j ∈ A₀)
    (h : witness C (point x i)) (g : witness C (point x j)) : i=j := by
  have he : point (prior (point x i)).1 j = point (prior (point x j)).1 i := by
    refine Prod.ext ?_ rfl
    simp only [point,prior]
    group
  have ht := intersect hc h g hj hi he
  exact (point_inj x) (Prod.ext (mul_left_cancel (congrArg Prod.fst ht)) rfl)

lemma misses_current (hv : witness C v) : v ∉ C (prior v) := by
  intro h
  have hv' : point (prior v).1 2 = v := by simp [prior,point]
  have h₁ : point (prior v).1 2 ∈ part (C (prior v)) (lineOf (prior v)) :=
    in_part.mpr ⟨hv'.symm ▸ h,line_point _ _⟩
  rw [←show row (prior v).1 = _ from hv] at h₁
  obtain ⟨i,hi,hi'⟩ := mem_image.mp h₁
  have he := point_inj _ hi'
  simp [he,A₀] at hi

lemma touch (hi : i ∈ A₀) :
    ∃ j ∈ A₀, ∃ p ∈ A₀, point x j = point (prior (point x i)).1 p := by
  simp [A₀] at hi
  rcases hi with rfl | rfl | rfl
  · exact ⟨1,by simp [A₀],3,by simp [A₀],by refine Prod.ext ?_ rfl; simp only [point,prior]; group⟩
  · exact ⟨0,a_zero,1,by simp [A₀],by refine Prod.ext ?_ rfl; simp only [point,prior]; group⟩
  exact ⟨1,by simp [A₀],0,a_zero,by refine Prod.ext ?_ rfl; simp only [point,prior]; group⟩

lemma avoids (hc : cells C) (hs : K ⊆ C u) :
    Disjoint (unionRows K) (K.filter (witness C)) := by
  refine disjoint_left.mpr ?_
  intro v hv hw
  obtain ⟨x,hx,hh⟩ := mem_biUnion.mp hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hh
  obtain ⟨hm,hv'⟩ := mem_filter.mp hw
  obtain ⟨j,hj,p,hp,he⟩ := touch (x:=x) hi
  have hd := hc.2 _ _ (hs (wide_mem.mp hx _ hj))
  rw [he,hc.2 _ _ (in_cell hv' hp)] at hd
  exact misses_current hv' (hd.symm ▸ hs hm)

lemma cap (hc : cells C) (hs : K ⊆ C u) (h : (wide K).Nonempty) :
    (wide K).card + 2 + (K.filter (witness C)).card ≤ K.card := by
  have h₀ := card_le_card (union_subset (contains (K:=K)) (filter_subset (witness C) K))
  rw [card_union_of_disjoint (avoids hc hs)] at h₀
  exact le_trans (Nat.add_le_add_right (union_min h) _) h₀

lemma cap_two (hc : cells C) (hk : K.card = 2) (h : (medium K).Nonempty) :
    (K.filter (witness C)).card ≤ 1 := by
  obtain ⟨x,hx⟩ := h
  apply card_le_one.mpr
  intro v hv w hw
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (narrow hx hk (mem_filter.mp hv).1)
  obtain ⟨j,hj,rfl⟩ := mem_image.mp (narrow hx hk (mem_filter.mp hw).1)
  rw [unique_witness hc hi hj (mem_filter.mp hv).2 (mem_filter.mp hw).2]

lemma exists_record (hc : cells C) (hk : (part (C u) z).card = 3)
    (h : (wide (part (C u) z)).Nonempty) :
    1 ≤ ((part (C u) z).filter (record C)).card := by
  obtain ⟨x,hx⟩ := h
  have hv := wide_mem.mp hx 0 a_zero
  rw [point_zero] at hv
  obtain ⟨hm,hl⟩ := in_part.mp hv
  apply card_pos.mpr
  refine ⟨_,mem_filter.mpr ⟨hv,?_⟩⟩
  rw [record,hc.2 _ _ hm,hl]
  exact row_of_three hx hk

lemma shift_record {D : Point → Finset Point} {q : Words}
    (h : ∀ v, D (shift q v) = (C v).map (shift q).toEmbedding) (v : Point) :
    record D (shift q v) ↔ record C v := by
  have hr : row (shift q v).1 = (row v.1).map (shift q).toEmbedding := by
    rw [row,row,map_eq_image,image_image]
    apply image_congr
    intro i _
    simp [point,shift_apply,mul_assoc]
  have hp : part (D (shift q v)) (lineOf (shift q v)) =
      (part (C v) (lineOf v)).map (shift q).toEmbedding := by
    rw [h,part,part,filter_map]
    congr 1
    apply filter_congr
    intro u _
    simp only [Function.comp_apply,Equiv.toEmbedding_apply,shift_apply,lineOf,lineId_shift]
  rw [record,record,hr,hp,map_inj]

lemma shift_witness {D : Point → Finset Point} {q : Words}
    (h : ∀ v, D (shift q v) = (C v).map (shift q).toEmbedding) (v : Point) :
    witness D (shift q v) ↔ witness C v := by
  have hh : prior (shift q v) = shift q (prior v) := by simp [prior,shift_apply,mul_assoc]
  rw [witness,witness,hh,shift_record h]

end Tariff

end Axis

end FiberBound
