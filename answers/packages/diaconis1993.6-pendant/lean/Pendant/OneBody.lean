module

public import Pendant.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Pendant
namespace Rayleigh

variable {V : Type} [Fintype V]

def size (g : V → ℝ) := ∑ i, g i^2

def form (G : SimpleGraph V) (t : ℝ) (g : V → ℝ) :=
  vertexEnergy G g - t*vertexCost G g 0

def moment (G : SimpleGraph V) (g : V → ℝ) := ∑ i, (G.degree i : ℝ)*g i

def shift (g u : V → ℝ) (z : ℝ) := fun i => g i + z*u i

private lemma formContinuous (G : SimpleGraph V) (t : ℝ) :
    Continuous (form G t) := by
  have c : Continuous (fun g : V → ℝ => vertexCost G g 0) := by
    simp only [vertexCost,sub_zero]
    exact continuous_finsetSum _ (fun i _ => continuous_const.mul ((continuous_apply i).pow 2))
  have e : Continuous (vertexEnergy G) := by
    apply Continuous.div_const
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    by_cases h : G.Adj i j
    · simp only [h,↓reduceIte]
      exact ((continuous_apply i).sub (continuous_apply j)).pow 2
    simp only [h,↓reduceIte]
    exact continuous_const
  exact e.sub (continuous_const.mul c)

private lemma formScale (G : SimpleGraph V) (t : ℝ) (g : V → ℝ) (c : ℝ) :
    form G t (fun i => c*g i) = c^2 * form G t g := by
  have d : vertexCost G (fun i => c*g i) 0 = c^2 * vertexCost G g 0 := by
    simp only [vertexCost,sub_zero,mul_pow,mul_sum]
    exact sum_congr rfl (fun i _ => by ring)
  have e : vertexEnergy G (fun i => c*g i) = c^2 * vertexEnergy G g := by
    rw [vertexEnergy,vertexEnergy,← mul_div_assoc]
    simp only [← mul_sub,mul_pow,mul_sum,mul_ite,mul_zero]
  rw [form,form,d,e]
  ring

/-- The minimum of the shifted quadratic form on the Euclidean unit sphere. -/
lemma minimum (G : SimpleGraph V) (t : ℝ) (hn : 0 < Fintype.card V) :
    ∃ u : V → ℝ, size u = 1 ∧ ∀ g, form G t u * size g ≤ form G t g := by
  let S := Set.Icc (fun _ : V => (-1:ℝ)) (fun _ => 1) ∩ {g | size g = 1}
  have c : Continuous (size (V := V)) :=
    continuous_finsetSum _ (fun i _ => (continuous_apply i).pow 2)
  have k : IsCompact S := isCompact_Icc.inter_right (isClosed_eq c continuous_const)
  obtain ⟨o⟩ := Fintype.card_pos_iff.mp hn
  have ne : S.Nonempty := by
    refine ⟨fun i => if o=i then 1 else 0, ⟨?_,?_⟩, ?_⟩
    · intro i
      dsimp
      split <;> norm_num
    · intro i
      dsimp
      split <;> norm_num
    · change size _ = 1
      simp [size,ite_pow]
  obtain ⟨u,hu,best⟩ := k.exists_isMinOn ne (formContinuous G t).continuousOn
  refine ⟨u,hu.2,?_⟩
  intro g
  have s : 0 ≤ size g := sum_nonneg (fun _ _ => sq_nonneg _)
  rcases s.eq_or_lt with z|p
  · have zero (i : V) : g i = 0 := by
      have h := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (g j))).mp z.symm i (mem_univ i)
      exact sq_eq_zero_iff.mp h
    simp [form,vertexEnergy,vertexCost,size,zero]
  let b := 1 / Real.sqrt (size g)
  let v := fun i => b*g i
  have id : b^2 * size g = 1 := by
    rw [show b = _ from rfl,div_pow,one_pow,Real.sq_sqrt s,one_div,inv_mul_cancel₀ p.ne']
  have unit : size v = 1 := by
    simp only [v,size,mul_pow,← mul_sum]
    exact id
  have bound (i : V) : -1 ≤ v i ∧ v i ≤ 1 := by
    have h : v i^2 ≤ size v :=
      single_le_sum (f := fun j => v j^2) (fun _ _ => sq_nonneg _) (mem_univ i)
    rw [unit] at h
    constructor <;> nlinarith
  have hb : form G t u ≤ form G t v :=
    best ⟨⟨fun i => (bound i).1,fun i => (bound i).2⟩,unit⟩
  have h := mul_le_mul_of_nonneg_right hb s
  dsimp [v] at h
  rw [formScale,mul_right_comm (b^2),id,one_mul] at h
  exact h

private lemma sizeShift (g u : V → ℝ) (z : ℝ) :
    size (shift g u z) = size g + 2*z*(∑ i, u i*g i) + z^2 * size u := by
  rw [size,size,size,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by unfold shift; ring)

private lemma formShift (G : SimpleGraph V) (t : ℝ) (g u : V → ℝ) :
    ∃ c : ℝ, ∀ z : ℝ, form G t (shift g u z) =
      form G t g + z*c + z^2 * form G t u := by
  let e := ∑ i, ∑ j, if G.Adj i j then 2*(g i-g j)*(u i-u j) else 0
  let d := ∑ i, (G.degree i:ℝ)*(2*g i*u i)
  refine ⟨e/2-t*d,?_⟩
  intro z
  have m : vertexCost G (shift g u z) 0 =
      vertexCost G g 0 + z*d + z^2*vertexCost G u 0 := by
    simp only [vertexCost,d,sub_zero,mul_sum,← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by unfold shift; ring)
  have r : vertexEnergy G (shift g u z) =
      vertexEnergy G g + z*(e/2) + z^2*vertexEnergy G u := by
    rw [vertexEnergy,vertexEnergy,vertexEnergy,← mul_div_assoc,← mul_div_assoc,
      ← add_div,← add_div]
    congr 1
    simp only [e,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases a : G.Adj i j <;> simp [a,shift]
    ring
  rw [form,form,form,r,m]
  ring

private lemma affineZero (a b : ℝ) (h : ∀ z : ℝ, 0 ≤ a + z*b) : b = 0 := by
  by_contra ne
  have s := h ((-a-1)/b)
  rw [div_mul_cancel₀ _ ne] at s
  linarith

private lemma stationary (G : SimpleGraph V) (t : ℝ) (u : V → ℝ) (hu : size u = 1)
    (best : ∀ g, form G t u * size g ≤ form G t g) (g : V → ℝ) (z : ℝ) :
    form G t (shift g u z) = form G t g +
      form G t u * (2*z*(∑ i, u i*g i) + z^2) := by
  obtain ⟨c,q⟩ := formShift G t g u
  have h : c - 2 * form G t u * (∑ i, u i*g i) = 0 := by
    apply affineZero (form G t g - form G t u * size g)
    intro y
    have b := best (shift g u y)
    rw [sizeShift,hu,q] at b
    linarith only [b]
  rw [q,sub_eq_zero.mp h]
  ring

/-- A lower bound on the kernel of the degree moment can lose at most one
direction. The minimizing vector supplies that direction. -/
lemma rankOne (G : SimpleGraph V) (a b t : ℝ) (hn : 0 < Fintype.card V) (hab : 0 ≤ a+b)
    (lower : ∀ g, -b*size g ≤ form G t g)
    (centered : ∀ g, moment G g = 0 → a*size g ≤ form G t g) :
    ∃ u : V → ℝ, size u = 1 ∧ ∀ g : V → ℝ,
      a*size g - (a+b)*(∑ i, u i*g i)^2 ≤ form G t g := by
  obtain ⟨u,hu,best⟩ := minimum G t hn
  refine ⟨u,hu,?_⟩
  intro g
  rcases le_or_gt a (form G t u) with h|h
  · have s : 0 ≤ size g := sum_nonneg (fun _ _ => sq_nonneg _)
    exact (sub_le_self _ (mul_nonneg hab (sq_nonneg _))).trans
      ((mul_le_mul_of_nonneg_right h s).trans (best g))
  have ne : moment G u ≠ 0 := by
    intro e
    have l := centered u e
    rw [hu,mul_one] at l
    exact h.not_ge l
  let z := -(moment G g) / moment G u
  have zero : moment G (shift g u z) = 0 := by
    have m : moment G (shift g u z) = moment G g + z * moment G u := by
      rw [moment,moment,moment,mul_sum,← sum_add_distrib]
      exact sum_congr rfl (fun _ _ => by unfold shift; ring)
    rw [m,show z*moment G u = -(moment G g) from div_mul_cancel₀ _ ne,add_neg_cancel]
  have l := centered _ zero
  rw [sizeShift,hu,stationary G t u hu best] at l
  have v := lower u
  rw [hu,mul_one] at v
  have q := mul_nonneg (sub_nonneg.mpr h.le) (sq_nonneg (z + ∑ i, u i*g i))
  linarith only [l,q,mul_le_mul_of_nonneg_right v (sq_nonneg (∑ i, u i*g i))]

private lemma vertexFloor (G : SimpleGraph V) (s : ℝ)
    (hd : ∀ i, s ≤ (G.degree i:ℝ)) (g : V → ℝ) :
    s * size g ≤ vertexCost G g 0 := by
  simp only [size,vertexCost,sub_zero,mul_sum]
  exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hd i) (sq_nonneg _))

private lemma vertexCeiling (G : SimpleGraph V) (g : V → ℝ) :
    vertexCost G g 0 ≤ (Fintype.card V - 1 : ℝ) * size g := by
  simp only [size,vertexCost,sub_zero,mul_sum]
  apply sum_le_sum
  intro i _
  have t : (G.degree i : ℝ)+1 ≤ Fintype.card V := by
    exact_mod_cast (G.degree_lt_card_verts i)
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

private lemma vertexCenter (G : SimpleGraph V) (g : V → ℝ) (hg : moment G g = 0) (c : ℝ) :
    vertexCost G g 0 ≤ vertexCost G g c := by
  have t : vertexCost G g 0 - 2*c*moment G g ≤ vertexCost G g c := by
    simp only [vertexCost,moment,sub_zero,mul_sum,← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) (G.degree i)) (sq_nonneg c)]
  simpa [hg] using t

lemma lower (G : SimpleGraph V) (t : ℝ) (ht : 0 ≤ t) (g : V → ℝ) :
    -(t*(Fintype.card V - 1 : ℝ))*size g ≤ form G t g := by
  have e : 0 ≤ vertexEnergy G g := by
    apply div_nonneg _ (by norm_num)
    refine sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => ?_))
    split
    · exact sq_nonneg _
    exact le_rfl
  rw [form]
  linarith only [e,mul_le_mul_of_nonneg_left (vertexCeiling G g) ht]

lemma centered (G : SimpleGraph V) (s γ τ : ℝ)
    (hd : ∀ i, s ≤ (G.degree i : ℝ)) (hγ : 0 ≤ γ)
    (hw : Controls (vertexCost G) (vertexEnergy G) γ) (ht : τ ≤ 1)
    (g : V → ℝ) (hg : moment G g = 0) :
    (1-τ)*s*γ * size g ≤ form G (τ*γ) g := by
  obtain ⟨c,b⟩ := hw g
  have t := (mul_le_mul_of_nonneg_left (vertexCenter G g hg c) hγ).trans b
  have v := mul_le_mul_of_nonneg_left (vertexFloor G s hd g)
    (mul_nonneg (sub_nonneg.mpr ht) hγ)
  rw [form]
  linarith only [t,v]

end Rayleigh

/-- The degree penalty in the walk form produces a quadratic lower bound
with a correction in the direction of a unit vector. See `lem:onebody`. -/
theorem oneBody {V : Type} [Fintype V] (G : SimpleGraph V)
    (s γ τ : ℝ) (hn : 0 < Fintype.card V) (hs : 0 ≤ s)
    (hd : ∀ i, s ≤ (G.degree i : ℝ)) (hγ : 0 ≤ γ)
    (hw : Controls (vertexCost G) (vertexEnergy G) γ) (ht : 0 ≤ τ) (ht' : τ ≤ 1) :
    let a := (1-τ)*s*γ
    let b := τ*γ*(Fintype.card V - 1 : ℝ)
    ∃ u : V → ℝ, (∑ i, u i^2) = 1 ∧ ∀ g : V → ℝ,
      a*(∑ i, g i^2) - (a+b)*(∑ i, u i*g i)^2 ≤
        vertexEnergy G g - τ*γ*vertexCost G g 0 := by
  have hn' : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have p := sub_nonneg.mpr hn'
  have q := sub_nonneg.mpr ht'
  exact Rayleigh.rankOne G ((1-τ)*s*γ) (τ*γ*(Fintype.card V - 1 : ℝ))
    (τ*γ) hn (by positivity) (Rayleigh.lower G _ (mul_nonneg ht hγ))
      (Rayleigh.centered G s γ τ hd hγ hw ht')

end Pendant
