module

public import FiberBound.ProductLaws
public import FiberBound.Envelope

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Clique

open MeasureTheory

variable {V G H : Type} [Group G] [Group H] [Fintype H]
variable {R : V → V → Prop} {e : G ≃ V} {S : Finset G}

def attainable (x y : ℝ) :=
    ∀ (ε : ℝ), 0 < ε → ∀ (n : ℕ),
      ∃ (V G : Type) (_ : Countable V) (_ : Group G) (R : V → V → Prop)
        (e : G ≃ V) (S : Finset G) (a b : ℝ), cayley R e S ∧ n < S.card ∧
        IsLUB (finiteScores R) a ∧ IsLUB (lawScores R e) b ∧ a < S.card ∧
        |a/S.card-x| < ε ∧ |b/S.card-y| < ε

lemma comparison {x y ε : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (h : |x-y| < ε) : |x/(2-x)-y/(2-y)| < 2*ε := by
  rw [abs_lt] at h ⊢
  rcases le_total x y with hxy|hyx
  · have hm := Layer.compare hx hxy hy'
    constructor <;> linarith
  · have hm := Layer.compare hy hyx hx'
    constructor <;> linarith

lemma boundary {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : attainable x (x/(2-x)) := by
  intro ε hε n
  let t := min (ε/4) (1/4)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have ht' : t ≤ ε/4 := min_le_left _ _
  have ht'' : t ≤ 1/4 := min_le_right _ _
  let y := x*(1-2*t)+t
  have hy : 0 < y := by dsimp [y]; nlinarith
  have hy' : y < 1 := by dsimp [y]; nlinarith
  have hc : |y-x| < ε/3 := by
    rw [abs_lt]
    dsimp [y]
    constructor <;> nlinarith
  have hf := comparison hy.le hy'.le hx hx' hc
  obtain ⟨V,G,v,g,R,e,S,a,b,he,hs,ha,hb,had,ha',hb'⟩ :=
    sharpEnvelope y (ε/3) hy hy' (by positivity) n
  refine ⟨V,G,v,g,R,e,S,a,b,he,hs,ha,hb,had,?_,?_⟩
  · exact (abs_sub_le _ y _).trans_lt (by linarith)
  · exact (abs_sub_le _ (y/(2-y)) _).trans_lt (by linarith)

lemma round_parameter {t d δ : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hd : 0 < d)
    (hδ : 1 < δ*d) : ∃ k : ℕ, t ≤ d/(d+k) ∧ d/(d+k) < t+δ := by
  let k := ⌊d*(1-t)/t⌋₊
  have hm : 0 ≤ d*(1-t)/t := div_nonneg (mul_nonneg hd.le (by linarith)) ht.le
  have he : (k:ℝ) ≤ d*(1-t)/t := Nat.floor_le hm
  have he' : d*(1-t)/t < (k:ℝ)+1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ ht] at he
  rw [div_lt_iff₀ ht] at he'
  refine ⟨k,(le_div_iff₀ (by positivity)).mpr (by linarith),?_⟩
  have hδ' : 0 < δ := by nlinarith
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

lemma distance {a x t d δ : ℝ} {k : ℕ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hd : 0 < d)
    (h : |a/d-x| < δ) (ht : t ≤ d/(d+k)) (ht' : d/(d+k) < t+δ) :
    |(a+k)/(d+k)-(1-t+t*x)| < 2*δ := by
  have h0 : 0 < d+k := by positivity
  have hw : 0 < d/(d+k) := by positivity
  have hw' : d/(d+k) ≤ 1 := (div_le_one h0).mpr (by simp)
  have he : (a+k)/(d+k) - (1-t+t*x) =
      d/(d+k)*(a/d-x) - (d/(d+k)-t)*(1-x) := by
    field_simp
    ring
  rw [he]
  have ha : |d/(d+k)*(a/d-x)| < δ := by
    rw [abs_mul,abs_of_pos hw]
    exact (mul_le_of_le_one_left (abs_nonneg _) hw').trans_lt h
  have hb : |(d/(d+k)-t)*(1-x)| < δ := by
    rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hx'))]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr ht) (by linarith)).trans_lt (by linarith)
  exact (abs_sub _ _).trans_lt (by linarith)

lemma interpolate {x y t : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (ht : 0 < t) (ht' : t ≤ 1) (h : attainable x y) :
    attainable (1-t+t*x) (1-t+t*y) := by
  intro ε hε n
  let δ := ε/2
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨m,hm⟩ := exists_nat_gt (1/δ)
  obtain ⟨V,G,v,g,R,e,S,a,b,he,hs,ha,hb,had,ha',hb'⟩ := h _ hδ (n+m)
  have hd : 0 < (S.card:ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  have hd' : 1 < δ*S.card := by
    rw [mul_comm,← div_lt_iff₀ hδ]
    exact hm.trans (by exact_mod_cast (show m < S.card by omega))
  obtain ⟨k,hk,hk'⟩ := round_parameter ht ht' hd hd'
  let H := Multiplicative (ZMod (k+1))
  have hc : Fintype.card H = k+1 := by simp [H,ZMod.card]
  refine ⟨V × H,G × H,inferInstance,inferInstance,adj R,chart e H,generators S H,a+k,b+k,
    model he _,?_,score_limit he _ hc ha,law_limit he _ hc hb,?_,?_,?_⟩
  · rw [card_generators,hc];omega
  · rw [card_generators,hc,Nat.add_sub_cancel,Nat.cast_add]; linarith
  · rw [card_generators,hc,Nat.add_sub_cancel,Nat.cast_add]
    simpa only [δ,mul_div_cancel₀ ε (show (2:ℝ) ≠ 0 by norm_num)] using
      distance hx hx' hd ha' hk hk'
  · rw [card_generators,hc,Nat.add_sub_cancel,Nat.cast_add]
    simpa only [δ,mul_div_cancel₀ ε (show (2:ℝ) ≠ 0 by norm_num)] using
      distance hy hy' hd hb' hk hk'

lemma inside (x y : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : x/(2-x) ≤ y) (hy' : y ≤ x) :
    attainable x y := by
  rcases hx'.eq_or_lt with h|h
  · subst x
    norm_num at hy
    have h := le_antisymm hy' hy
    subst y
    have h := boundary (x := 1) (by norm_num) le_rfl
    norm_num at h
    exact h
  let p := 2*(x-y)/(1-y)
  have hy0 : 0 < 1-y := by linarith
  have hp : 0 ≤ p := div_nonneg (mul_nonneg (by norm_num) (by linarith)) hy0.le
  have hp' : p ≤ x := by
    rw [div_le_iff₀ (by linarith)] at hy
    exact (div_le_iff₀ hy0).mpr (by linarith)
  have hp1 : p < 1 := by linarith
  let t := (1-x)/(1-p)
  have ht : 0 < t := div_pos (by linarith) (by linarith)
  have ht' : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hf0 : 0 ≤ p/(2-p) := div_nonneg hp (by linarith)
  have hf1 : p/(2-p) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hv := interpolate hp hp1.le hf0 hf1 ht ht' (boundary hp hp1.le)
  have he : t*(1-p) = 1-x := div_mul_cancel₀ _ (by linarith)
  have he' : p*(1-y) = 2*(x-y) := div_mul_cancel₀ _ hy0.ne'
  have ha : 1-t+t*p = x := by linarith
  have hb : 1-t+t*(p/(2-p)) = y := by
    have ht0 : 0 < 2-p := by linarith
    rw [← mul_div_assoc,← eq_sub_iff_add_eq',div_eq_iff ht0.ne']
    linarith
  rwa [ha,hb] at hv

lemma window {x y ε : ℝ} (h : attainable x y) (hε : 0 < ε) :
    ∃ u v : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ u/(2-u) ≤ v ∧ v ≤ u ∧ |u-x| < ε ∧ |v-y| < ε := by
  obtain ⟨V,G,v,g,R,e,S,a,b,he,hs,ha,hb,had,ha',hb'⟩ := h _ hε 0
  have hd : 0 < (S.card:ℝ) := by exact_mod_cast hs
  obtain ⟨a',b',ha₀,hb₀,ha1,ha2,hb1,hp,_⟩ := universal _ _ _ he (card_pos.mp hs)
  obtain rfl := ha₀.unique ha
  obtain rfl := hb₀.unique hb
  exact ⟨_,_,div_nonneg ha1.le hd.le,(div_le_one hd).mpr ha2,Layer.rescale hd ha2 hp,
    div_le_div_of_nonneg_right hb1 hd.le,ha',hb'⟩

lemma necessary (x y : ℝ) (h : attainable x y) :
    0 ≤ x ∧ x ≤ 1 ∧ x/(2-x) ≤ y ∧ y ≤ x := by
  have hx : 0 ≤ x := by
    by_contra! h'
    obtain ⟨u,v,hu,_,_,_,h₁,_⟩ := window h (neg_pos.mpr h')
    rw [abs_lt] at h₁
    linarith
  have hx' : x ≤ 1 := by
    by_contra! h'
    obtain ⟨u,v,_,hu,_,_,h₁,_⟩ := window h (sub_pos.mpr h')
    rw [abs_lt] at h₁
    linarith
  refine ⟨hx,hx',?_,?_⟩
  · by_contra! hh
    have h' : 0 < (x/(2-x)-y)/3 := div_pos (sub_pos.mpr hh) (by norm_num)
    obtain ⟨u,v,hu,hu',hv,_,h₁,h₂⟩ := window h h'
    have hc := comparison hu hu' hx hx' h₁
    rw [abs_lt] at hc h₂
    linarith
  · by_contra! hh
    have h' : 0 < (y-x)/2 := div_pos (sub_pos.mpr hh) (by norm_num)
    obtain ⟨u,v,_,_,_,hv,h₁,h₂⟩ := window h h'
    rw [abs_lt] at h₁ h₂
    linarith

end Clique

end FiberBound
