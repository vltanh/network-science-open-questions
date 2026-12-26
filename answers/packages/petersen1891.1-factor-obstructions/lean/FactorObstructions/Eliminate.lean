module

public import FactorObstructions.Directions
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

variable {F : Finset V} {z : E → ℝ}

omit [Fintype V] in
lemma Down.insert : G.Down (insert v F) z ↔
    G.Down F z ∧ ∑ e ∈ G.star v, z e ≤ 0 := by
  simp [Down,and_left_comm,and_comm]

omit [Fintype V] in
lemma Down.negative (G : Graph V E) (F : Finset V) : G.Down F (fun _ => -1) := by
  refine ⟨paired.const _ _,fun _ _ => ?_⟩
  simp

omit [Fintype V] in
lemma Down.combine (hx : G.Down F x) (hz : G.Down F z) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : G.Down F (fun e => a * x e + b * z e) := by
  refine ⟨hx.1.linear hz.1 a b,fun v hv => ?_⟩
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx.2 v hv))
    (mul_nonpos_of_nonneg_of_nonpos hb (hz.2 v hv))

def InBox (x : E → ℝ) (b : ℝ) : Prop := 0 ≤ b ∧ ∀ e, -b ≤ x e ∧ x e ≤ b

variable {R b c : ℝ}

omit [Fintype V] [Fintype E] in
lemma InBox.combine (hz : InBox z b) (hx : InBox x c) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    InBox (fun e => r * z e + s * x e) (r * b + s * c) := by
  refine ⟨add_nonneg (mul_nonneg hr hz.1) (mul_nonneg hs hx.1), fun e => ⟨?_,?_⟩⟩
  · linarith [mul_le_mul_of_nonneg_left (hz.2 e).1 hr,
      mul_le_mul_of_nonneg_left (hx.2 e).1 hs]
  exact add_le_add (mul_le_mul_of_nonneg_left (hz.2 e).2 hr)
    (mul_le_mul_of_nonneg_left (hx.2 e).2 hs)

def Controlled (G : Graph V E) (F : Finset V) (w : E → ℝ) (R : ℝ) : Prop :=
  ∀ z b, G.Down F z → InBox z b → weight w z ≤ R * b

omit [Fintype V] in
private lemma separated (hw : G.Controlled (insert v F) w R)
    (hx : G.Down F x) (hz : G.Down F z) (hbx : InBox x c) (hbz : InBox z b)
    (hp : 0 < ∑ e ∈ G.star v, x e) (hn : ∑ e ∈ G.star v, z e < 0) :
    (weight w x - R * c) / (∑ e ∈ G.star v, x e) ≤
      (weight w z - R * b) / (∑ e ∈ G.star v, z e) := by
  let r := ∑ e ∈ G.star v, x e
  let s := ∑ e ∈ G.star v, z e
  have hq : G.Down (insert v F) (fun e => r * z e + (-s) * x e) := by
    refine Down.insert.mpr ⟨hz.combine hx hp.le (neg_nonneg.mpr hn.le),?_⟩
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    change r * s + -s * r ≤ 0
    linarith
  have hg := hw _ _ hq (hbz.combine hbx hp.le (neg_nonneg.mpr hn.le))
  have hh : weight w (fun e => r * z e + -s * x e) = r * weight w z - s * weight w x := by
    simp only [weight,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [hh] at hg
  apply (le_div_iff_of_neg hn).mpr
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hp).mpr (show (weight w z - R * b) * r ≤ (weight w x - R * c) * s by
    change r * weight w z - s * weight w x ≤ R * (r * b + -s * c) at hg
    linarith)

omit [Fintype V] in
private lemma multiplier (hw : G.Controlled (insert v F) w R)
    (hv : 0 < ((G.star v).card : ℝ)) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ z b, G.Down F z → InBox z b →
      weight w z - R * b ≤ t * ∑ e ∈ G.star v, z e := by
  let T : Set ℝ := insert 0 {p | ∃ x c, G.Down F x ∧ InBox x c ∧
    (0 < ∑ e ∈ G.star v, x e) ∧
    (weight w x - R * c) / (∑ e ∈ G.star v, x e) = p}
  have upper (z b) (hz : G.Down F z) (hb : InBox z b) (hn : ∑ e ∈ G.star v, z e < 0) :
      ∀ p ∈ T, p ≤ (weight w z - R * b) / (∑ e ∈ G.star v, z e) := by
    rintro p (rfl|⟨x,c,hx,hc,hp,rfl⟩)
    · exact div_nonneg_of_nonpos (sub_nonpos.mpr
        (hw _ _ (Down.insert.mpr ⟨hz,hn.le⟩) hb)) hn.le
    exact separated hw hx hz hc hb hp hn
  have hb : BddAbove T := by
    have hn : (∑ _ ∈ G.star v, (-1 : ℝ)) < 0 := by simpa using hv
    exact ⟨_,upper _ 1 (Down.negative G F) ⟨zero_le_one,by norm_num⟩ hn⟩
  have h₀ : (0 : ℝ) ∈ T := Set.mem_insert _ _
  refine ⟨sSup T, le_csSup hb h₀, fun z b hz hbz => ?_⟩
  rcases lt_trichotomy (∑ e ∈ G.star v, z e) 0 with hn|he|hp
  · exact (le_div_iff_of_neg hn).mp (csSup_le ⟨_,h₀⟩ (upper z _ hz hbz hn))
  · rw [he,mul_zero]
    exact sub_nonpos.mpr (hw _ _ (Down.insert.mpr ⟨hz,he.le⟩) hbz)
  exact (div_le_iff₀ hp).mp (le_csSup hb (Set.mem_insert_of_mem _
    (show ∃ x c, G.Down F x ∧ InBox x c ∧ (0 < ∑ e ∈ G.star v, x e) ∧
    (weight w x - R * c) / (∑ e ∈ G.star v, x e) = _ from ⟨z,b,hz,hbz,hp,rfl⟩)))

omit [Fintype V] in
lemma Controlled.prices (hF : ∀ v ∈ F, 0 < ((G.star v).card : ℝ))
    (hw : G.Controlled F w R) :
    ∃ t : V → ℝ, (∀ v, 0 ≤ t v) ∧ ∀ z b, G.paired z → InBox z b →
      weight w z ≤ R * b + ∑ v ∈ F, t v * ∑ e ∈ G.star v, z e := by
  induction F using Finset.induction generalizing w with
  | empty =>
    refine ⟨fun _ => 0,fun _ => le_rfl,fun z b hz hb => ?_⟩
    rw [sum_empty,add_zero]
    exact hw _ _ ⟨hz, by simp⟩ hb
  | @insert v F hv ih =>
    obtain ⟨a,ha,hm⟩ := multiplier hw (hF _ (mem_insert_self _ _))
    let c (e : E) := w e - (if e ∈ G.star v then a else 0)
    have eq (z) : weight c z = weight w z - a * ∑ e ∈ G.star v, z e := by
      simp [c,weight,sub_mul,sum_sub_distrib,ite_mul,sum_ite_mem,mul_sum]
    have hc : G.Controlled F c R := by
      intro z b hz hb
      rw [eq]
      linarith [hm z b hz hb]
    obtain ⟨t,ht,hr⟩ := ih (fun u hu => hF _ (mem_insert_of_mem hu)) hc
    refine ⟨fun u => if u = v then a else t u, fun u => by by_cases hu : u = v <;> simp [hu,ha,ht],?_⟩
    intro z b hz hb
    simp only [sum_insert hv, ↓reduceIte]
    have he := hr _ _ hz hb
    rw [eq] at he
    have hrw : (∑ u ∈ F, (if u = v then a else t u) * ∑ e ∈ G.star u, z e) =
        (∑ u ∈ F, t u * ∑ e ∈ G.star u, z e) := by
      exact sum_congr rfl fun u hu => by
        have hn : u ≠ v := fun h => hv (h ▸ hu)
        simp [hn]
    rw [hrw]
    linarith

omit [Fintype V] in
lemma price_representation (hF : ∀ v ∈ F, 0 < ((G.star v).card : ℝ))
    (hw : ∀ z, G.Down F z → weight w z ≤ 0) :
    ∃ t : V → ℝ, (∀ v, 0 ≤ t v) ∧ ∀ z, G.paired z →
      weight w z = ∑ v ∈ F, t v * ∑ e ∈ G.star v, z e := by
  have hc : G.Controlled F w 0 := fun z b hz _ => by simpa using hw _ hz
  obtain ⟨t,ht,hr⟩ := hc.prices hF
  have hh (z) (hz : G.paired z) :
      weight w z ≤ ∑ v ∈ F, t v * ∑ e ∈ G.star v, z e := by
    let b := ∑ e, |z e|
    have hb : InBox z b :=
      ⟨sum_nonneg fun _ _ => abs_nonneg _, fun e =>
        abs_le.mp (single_le_sum (f := fun e => |z e|) (fun _ _ => abs_nonneg _) (mem_univ e))⟩
    simpa using hr _ _ hz hb
  refine ⟨t,ht,fun z hz => le_antisymm (hh _ hz) ?_⟩
  have hneg := hh _ hz.neg
  simp only [weight,mul_neg,sum_neg_distrib] at hneg
  exact neg_le_neg_iff.mp hneg

end FactorObstructions.Graph
