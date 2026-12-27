module

public import VirialSigns.Results

public section

open VirialSigns

namespace VirialSignsChallenge

open Finset MeasureTheory
open scoped BigOperators Classical Pointwise

section

variable {E I : Type*} [DecidableEq E] [DecidableEq I]

theorem spoke_image (label : E → I) (S : Finset E) (D : Finset I) :
    spokeSum label D S = if S.image label = D then (-1)^D.card else 0 := by
  exact VirialSigns.spoke_image label S D

theorem leaf_sum (label : E → I) (D : Finset I) (A B : Finset E)
    (hn : D.Nonempty) (hd : Disjoint A B) :
    leafSum label D A B =
      (if (A ∪ B).image label = D then (-1)^D.card else 0) -
      (if A.image label = D then (-1)^D.card else 0) -
      (if B.image label = D then (-1)^D.card else 0) := by
  exact VirialSigns.leaf_sum label D A B hn hd

theorem block_sum (A B : Finset E) :
    blockSum A B = (if A.Nonempty ∧ B.Nonempty then 1 else 0) - ((A ∩ B).card : ℤ) := by
  exact VirialSigns.block_sum A B

end

section

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]

theorem triangle_bounds (W : α × α → ℝ) (hmeas : Measurable W)
    (hs : ∀ x y, W (x,y) = W (y,x)) (hr : ∀ a, 0 ≤ W a ∧ W a ≤ 1) :
    2*wedge μ W - mass μ*pair μ W ≤ triangle μ W ∧
    triangle μ W ≤ mass μ^3 - 3*mass μ*pair μ W + 3*wedge μ W := by
  exact VirialSigns.triangle_bounds μ W hmeas hs hr

theorem clique_lower (W : α × α → ℝ) (hmeas : Measurable W)
    (hs : ∀ x y, W (x,y) = W (y,x)) (hr : ∀ a, 0 ≤ W a ∧ W a ≤ 1)
    (hy : 0 < pair μ W) :
    (triangle μ W)^2 / pair μ W - mass μ * wedge μ W +
      (wedge μ W)^2 / pair μ W ≤ clique μ W := by
  exact VirialSigns.clique_lower μ W hmeas hs hr hy

end

theorem chord_ratio (t : ℝ) (h₁ : 1 ≤ t) (h₂ : t ≤ Real.sqrt 3) :
    0.01849*((4-t^2)^3 - 4*(4-t^2)*Real.sqrt (4-t^2) + 3*(4-t^2)) ≤
      (3/4)*(12-4*Real.sqrt 3)*((2-t)^2*(4+t)/16)^2 := by
  exact VirialSigns.chord_ratio t h₁ h₂

theorem cap_bound (q u v w : ℝ) (hu : u ≤ p) (hv : v ≤ p)
    (hw : 0 ≤ w) (hwu : w ≤ u) (hwv : w ≤ v) :
    capWeight (u-w) (v-w) (q-u-v+w) + τ*(q-u-v+w) ≤
      q^2 - (u*(q-u/2)+v*(q-v/2)) + τ*(q-(u+v)/2) := by
  exact VirialSigns.cap_bound q u v w hu hv hw hwu hwv

theorem exterior_gap (a b l h c da db ma mb ml mu : ℝ)
    (hh : h = a + b - l) (ha : ma = a^2 - da) (hb : mb = b^2 - db)
    (hl : l^2 - db ≤ ml) (hu : mu = ma+mb-ml+2*c) :
    2*((a-l)*(b-l)-c) ≤ h^2 - da - mu := by
  exact VirialSigns.exterior_gap a b l h c da db ma mb ml mu hh ha hb hl hu

section

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

theorem coupled_integrals (ν : Measure α) [IsFiniteMeasure ν]
    (μ : Measure β) [IsFiniteMeasure μ] (f : Caps α) (g : Exterior β)
    (hq : BM f.q) (hu : BM f.u) (hv : BM f.v) (hw : BM f.w)
    (hf : ∀ x, f.u x ≤ p ∧ f.v x ≤ p ∧ 0 ≤ f.w x ∧ f.w x ≤ f.u x ∧ f.w x ≤ f.v x)
    (hh : BM g.h) (ha : BM g.available) (hc : BM g.c) (hg : BM g.gap)
    (he : ∀ x, 0 ≤ g.h x ∧ 0 ≤ g.c x ∧ g.c x ≤ g.available x ∧
      2*(g.available x - g.c x) ≤ g.gap x)
    (htransfer : (∫ x, g.c x ∂μ) = ∫ x, f.outside x ∂ν)
    (dM dS E K₀ : ℝ)
    (hdiff : dM = dS + E - ∫ x, g.h x * g.gap x ∂μ)
    (hclique : K₀ ≤ 12 * ∫ x, f.weight x ∂ν) :
    12*dM + 2*K₀ ≤ 12*dS + 12*E - 24*clipped μ g +
      24*((∫ x, f.q x^2 ∂ν) - 2*(∫ x, f.gain x ∂ν) +
        τ*((∫ x, f.q x ∂ν) - (∫ x, f.mean x ∂ν))) := by
  exact VirialSigns.coupled_integrals ν μ f g hq hu hv hw hf hh ha hc hg he htransfer dM dS E K₀ hdiff hclique

end

theorem cancellation (Y₁ Y₂ YF Y₅ A₀ P S Z H G E D dM M₄₂ M₄₃ M₄₄ K₀ gain loss : ℝ)
    (hgain : 0 ≤ gain)
    (hmark : loss ≤ 12*(M₄₂-YF) + 6*A₀)
    (hchord : A₀ ≤ Y₅/4)
    (hcomp : 12*dM + 2*K₀ ≤ 12*(S-2*(10477/573440)) + 12*E - 24*D +
        24*(X₂ Y₂ - 2*G + τ*(X₁ Y₁-H))) :
    12*YF - 3/2*Y₅ - 8*M₄₃ + 2*M₄₄ - 24*(X₂ Y₂ - 2*G)
      - 12*(P-2*(2789/71680)) + 24*(Z-2*(34439/860160)) - 8*(S-2*(10477/573440))
      - 12*E + 24*D - 24*τ*(X₁ Y₁-H)
    ≤ cutPart P S Z dM + gain - loss + 2*(6*M₄₂ - 4*M₄₃ + M₄₄ - K₀) := by
  exact VirialSigns.cancellation Y₁ Y₂ YF Y₅ A₀ P S Z H G E D dM M₄₂ M₄₃ M₄₄ K₀ gain loss hgain hmark hchord hcomp

theorem virial_signs {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (W : α × α → ℝ) (hmeas : Measurable W) (hsym : ∀ x y, W (x,y) = W (y,x))
    (hbond : ∀ a, 0 ≤ W a ∧ W a ≤ 1) (hmass : mass μ = p)
    (Y₁ Y₂ YF YJ Y₅ A₀ A P S Z H G E D dM M₄₂ M₄₃ K₀ gain loss B₅ B₆ : ℝ)
    (hy : 0.079178 ≤ pair μ W ∧ pair μ W ≤ 0.079185)
    (hr : 0.020552 ≤ wedge μ W ∧ wedge μ W ≤ 0.020559)
    (hy₁ : 0.043297 ≤ Y₁ ∧ Y₁ ≤ 0.043304) (hy₂ : Y₂ ≤ 0.025378)
    (hyF : 0.015318 ≤ YF) (hyJ : YJ ≤ 0.002310) (hy₅ : Y₅ ≤ 0.001048)
    (ha : 0.148719 ≤ A ∧ A ≤ 0.148735)
    (hp : P ≤ 0.065141) (hs : S ≤ 0.035443) (hz : 0.067645 ≤ Z)
    (hh : 0.003026 ≤ H ∧ H ≤ 0.003114)
    (hg : 0.000983 ≤ G) (he : E ≤ 0.001032) (hd : 0.001482 ≤ D)
    (hgain : 0 ≤ gain)
    (hmark : loss ≤ 12*(M₄₂-YF) + 6*A₀)
    (hchord : A₀ ≤ Y₅/4)
    (htrip : M₄₃ ≤ p*triangle μ W+3*p*YJ)
    (hcomp : 12*dM + 2*K₀ ≤ 12*(S-2*(10477/573440)) + 12*E - 24*D +
        24*(X₂ Y₂ - 2*G + τ*(X₁ Y₁-H)))
    (h₅ : B₅ = 4/3 * contact₃ (pair μ W) (third A Y₁ H (triangle μ W)))
    (h₆ : B₆ = 2/3 * contact₄ (pair μ W) (3/4*B₅)
      (cutPart P S Z dM + gain - loss + 2*(6*M₄₂ - 4*M₄₃ + clique μ W - K₀))) :
    0.1096 < B₅ ∧ B₅ < 0.1126 ∧ 0.01 < B₆ := by
  exact VirialSigns.virial_signs μ W hmeas hsym hbond hmass
    Y₁ Y₂ YF YJ Y₅ A₀ A P S Z H G E D dM M₄₂ M₄₃ K₀ gain loss B₅ B₆
    hy hr hy₁ hy₂ hyF hyJ hy₅ ha hp hs hz hh hg he hd hgain hmark hchord htrip hcomp h₅ h₆

section

variable {u w : ℕ → ℝ}

theorem renewal_supermultiplicative (hr : Renewal w u) (hw : ∀ j, 0 ≤ w (j+1)) (m n : ℕ) :
    u m * u n ≤ u (m+n) := by
  exact VirialSigns.renewal_supermultiplicative hr hw m n

theorem renewal_lower (hr : Renewal w u) (hw : ∀ j, 0 ≤ w (j+1)) (k : ℕ) (hk : 0 < k)
    (a c : ℝ) (ha : 0 < a) (hc : 0 ≤ c)
    (hpoly : 1 ≤ ∑ i ∈ range k, w (i+1) / a^(i+1))
    (hstart : ∀ i < k, c*a^i ≤ u i) (j : ℕ) : c*a^j ≤ u j := by
  exact VirialSigns.renewal_lower hr hw k hk a c ha hc hpoly hstart j

theorem renewal_iff (hr : Renewal w u) (hw : ∀ j, 0 ≤ w (j+1)) (x : ℝ) (hx : 0 ≤ x) :
    Summable (fun j => u j*x^j) ↔
      ∃ s : ℝ, s < 1 ∧ ∀ k, ∑ i ∈ range k, w (i+1)*x^(i+1) ≤ s := by
  exact VirialSigns.renewal_iff hr hw x hx

end

theorem weights (w : ℕ → ℝ) (h₁ : diagonal w 1 = 1) (h₂ : diagonal w 2 = 5/8) :
    w 1 = 1 ∧ w 2 = 17/64 ∧ w 3 = 19/96 + diagonal w 3/6 ∧
    w 4 = 3*w 3 - 3613/8192 - 5*diagonal w 4/64 ∧
    w 5 = 4*w 4 - 79*w 3/16 + 4497/10240 + 3*diagonal w 5/80 := by
  exact VirialSigns.weights w h₁ h₂

theorem layer_bounds {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (W : α × α → ℝ) (hmeas : Measurable W)
    (hs : ∀ y z, W (y,z) = W (z,y)) (hr : ∀ a, 0 ≤ W a ∧ W a ≤ 1)
    (x e : ℝ) (hx : 19/16 ≤ x) (hm : mass μ = x^3)
    (hg : mass μ ^ 2 - mass μ + 9/16*x^2 - 1/32 ≤ pair μ W)
    (hu : pair μ W ≤ mass μ ^ 2 - 215/256)
    (he : 5/16*(mass μ ^ 2-1) - 27/32*(mass μ-1) + 6291/8960*(x^2-1) ≤ e) :
    3/16*(pair μ W-17/32) ≤ e ∧
    1.104*(mass μ-1) + 0.42*(mass μ-15/8) ≤ (pair μ W-17/32)/2 ∧
    0.30*(mass μ-1) + 23/60*(mass μ-1.83) ≤ triangle μ W/6 - 0.024 := by
  exact VirialSigns.layer_bounds μ W hmeas hs hr x e hx hm hg hu he

theorem layer_recurrence (w s t T : ℕ → ℝ)
    (ht : ∀ j, 2 ≤ j → 0 ≤ t j) (hT : ∀ j, 2 ≤ j → 0 ≤ T j)
    (hsum : ∀ j, 2 ≤ j → w j = s j + t j)
    (h₁ : ∀ j, 3 ≤ j → 7/8*t j + 7/24*T j ≤ s (j+1))
    (h₂ : ∀ j, 3 ≤ j → 1.104*s (j+1) ≤ t (j+2) - T (j+2))
    (h₃ : ∀ j, 2 ≤ j → 0.30*s (j+1) ≤ T (j+3))
    (k : ℕ) :
    7/8*w (k+5) + 1/5*w (k+4) + 7/80*w (k+3) ≤ w (k+6) := by
  exact VirialSigns.layer_recurrence w s t T ht hT hsum h₁ h₂ h₃ k

theorem mayer_from_diagonal (V : ℝ) (hV : 0 < V) (b w : ℕ → ℝ)
    (hr : Renewal w (fun j : ℕ => (-1:ℝ)^j * ((j:ℝ)+1) * b (j+1) / V^j))
    (hw : ∀ j, 0 ≤ w (j+1)) (s t T : ℕ → ℝ)
    (ht : ∀ j, 2 ≤ j → 0 ≤ t j) (hT : ∀ j, 2 ≤ j → 0 ≤ T j)
    (hsum : ∀ j, 2 ≤ j → w j = s j + t j)
    (hl₁ : ∀ j, 3 ≤ j → 7/8*t j + 7/24*T j ≤ s (j+1))
    (hl₂ : ∀ j, 3 ≤ j → 1.104*s (j+1) ≤ t (j+2) - T (j+2))
    (hl₃ : ∀ j, 2 ≤ j → 0.30*s (j+1) ≤ T (j+3))
    (h₁ : diagonal w 1 = 1) (h₂ : diagonal w 2 = 5/8)
    (h₃ : 0.2869425 ≤ diagonal w 3)
    (h₄ : diagonal w 4 < 0.1126)
    (h₅ : 0.01 < diagonal w 5)
    (j : ℕ) :
    7/16 * (25/16*V)^j ≤ (-1:ℝ)^j * ((j:ℝ)+1) * b (j+1) := by
  exact VirialSigns.mayer_from_diagonal V hV b w hr hw s t T ht hT hsum hl₁ hl₂ hl₃ h₁ h₂ h₃ h₄ h₅ j

section

variable {E : Type*} [DecidableEq E]

theorem bond_cover (S : Finset E) (c w : Finset E → ℝ)
    (h : ∀ A ⊆ S, |∑ T ∈ A.powerset, c T| ≤ ∑ T ∈ A.powerset, w T)
    (x : E → ℝ) (hx : ∀ i ∈ S, 0 ≤ x i ∧ x i ≤ 1) :
    |bondPoly S c x| ≤ bondPoly S w x := by
  exact VirialSigns.bond_cover S c w h x hx

theorem cover_dual (S : Finset E) (allowed : Finset E → Prop) (v w y : Finset E → ℝ)
    (h : ∀ A ⊆ S, |v A| ≤ ∑ T ∈ A.powerset, w T)
    (hw : ∀ T ⊆ S, 0 ≤ w T) (hs : ∀ T ⊆ S, w T ≠ 0 → allowed T)
    (hy : ∀ A ⊆ S, 0 ≤ y A)
    (hp : ∀ T ⊆ S, allowed T → ∑ A ∈ S.powerset, (if T ⊆ A then y A else 0) ≤ 1) :
    ∑ A ∈ S.powerset, y A * |v A| ≤ ∑ T ∈ S.powerset, w T := by
  exact VirialSigns.cover_dual S allowed v w y h hw hs hy hp

end

theorem stable (B F r d s : ℝ) (hb : 1/100 < B)
    (hd : 0 ≤ d) (hd' : d ≤ 1/265) (hs : s ≤ 1/210000) (hr : -5*d ≤ r)
    (h : |F-B*(1+r)| ≤ 480*s + 520*(1+d)^3*d^2) :
    1/30000 < F := by
  exact VirialSigns.stable B F r d s hb hd hd' hs hr h

theorem spectral_tail {ι : Type*} (a w : ι → ℝ) (m S : ℝ) (hm : 0 < m)
    (hw : ∀ i, m ≤ w i) (hs : HasSum (fun i => w i * a i ^ 2) S) :
    Summable (fun i => w i * a i ^ 3) ∧
    |∑' i, w i * a i ^ 3| ≤ S * Real.sqrt (S/m) := by
  exact VirialSigns.spectral_tail a w m S hm hw hs

theorem soft_transition (C D K B s : ℝ → ℝ)
    (he : ∀ k > 3, B k = 6*D k - 3*C k - K k)
    (hk : ∀ k > 3, 0 ≤ K k ∧ K k ≤ D k)
    (hl : ∀ k > 3, k ≤ 4.5 → 6*D k - 3*C k < 0)
    (hu : ∀ k, 6.75 ≤ k → 0 < 5*D k - 3*C k)
    (hc : ContinuousOn B (Set.Icc 4.5 6.75))
    (hd : ∀ k ∈ Set.Ioo (4.5 : ℝ) 6.75, HasDerivAt B (s k) k)
    (hs : ∀ k ∈ Set.Ioo (4.5 : ℝ) 6.75, 0 < s k)
    (ht : ∀ k ∈ Set.Ioo (5.45995 : ℝ) 5.45996, 1/4 < s k)
    (hp : 0 < B 5.45996 ∧ B 5.45996 < 0.0000025) :
    ∃ k₀ ∈ Set.Ioo (5.45995 : ℝ) 5.45996, B k₀ = 0 ∧
      ∀ k > 3, (k < k₀ → B k < 0) ∧ (k₀ < k → 0 < B k) := by
  exact VirialSigns.soft_transition C D K B s he hk hl hu hc hd hs ht hp

end VirialSignsChallenge
