module

public import FiberBound.Copies

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Layer

open Incidence
open scoped BigOperators

variable {Q : Type}

lemma choose_ratio (x δ : ℝ) (hx : 0 < x) (hx' : x < 1) (hδ : 0 < δ) :
    ∃ r N : ℕ, 1 < r ∧ r < N ∧ x-δ < r/(N:ℝ) ∧ r/(N:ℝ) ≤ x ∧
      3/((r:ℝ)*(r/(N:ℝ))^2) < δ := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max (1/δ) ((12/(δ*x^2)+2)/x))
  have h₁ : 1/δ < N := lt_of_le_of_lt (le_max_left _ _) hN
  have h₂ : (12/(δ*x^2)+2)/x < N := lt_of_le_of_lt (le_max_right _ _) hN
  rw [div_lt_iff₀ hδ] at h₁
  rw [div_lt_iff₀ hx] at h₂
  have hn : 0 < (N:ℝ) := by nlinarith
  let r := ⌊x*N⌋₊
  have hu : (r:ℝ) ≤ x*N := Nat.floor_le (by positivity)
  have hl : x*N < (r:ℝ)+1 := Nat.lt_floor_add_one _
  have hr : 1 < (r:ℝ) := by linarith [show 0 < 12/(δ*x^2) by positivity]
  have hr' : (r:ℝ) < N := by nlinarith
  have he : 12/(δ*x^2) < (r:ℝ) := by linarith
  have hx2 : x/2 ≤ r/(N:ℝ) := (le_div_iff₀ hn).mpr (by linarith)
  refine ⟨r,N,by exact_mod_cast hr,by exact_mod_cast hr',?_,(div_le_iff₀ hn).mpr hu,?_⟩
  · rw [lt_div_iff₀ hn]
    linarith
  · rw [div_lt_iff₀ (by positivity)] at he
    have hy : 0 < (r:ℝ)/N := by linarith
    rw [div_lt_iff₀ (by positivity)]
    have h' : δ * (r*(x/2)^2) ≤ δ * (r*(r/(N:ℝ))^2) := by gcongr
    linarith

lemma choose_ambient (r N : ℕ) (hr : r < N) (δ : ℝ) (hδ : 0 < δ) :
    ∃ q : ℕ, N ≤ q ∧ 3 * ((r:ℝ)^2 / (q-r:ℝ)) < δ := by
  obtain ⟨q,hq⟩ := exists_nat_gt ((N:ℝ)+3*r^2/δ)
  have hn : (N:ℝ) < q := by linarith [show 0 ≤ 3*(r:ℝ)^2/δ by positivity]
  have hu : (r:ℝ) < N := by exact_mod_cast hr
  refine ⟨q,by exact_mod_cast hn.le,?_⟩
  have h : 3*(r:ℝ)^2/δ < q-r := by linarith
  rw [div_lt_iff₀ hδ] at h
  rw [← mul_div_assoc,div_lt_iff₀ (by linarith)]
  linarith

lemma profile_eval [Fintype Q] (R : Finset Q) (hr : 1 < R.card) :
    profile R =
      ((R.card:ℝ)/Fintype.card Q) / (2-(R.card:ℝ)/Fintype.card Q) +
      3 / ((R.card:ℝ)*(R.card/(Fintype.card Q:ℝ))^2) := by
  have hp : 0 < (R.card:ℝ) := by exact_mod_cast (show 0 < R.card by omega)
  have hq : (R.card:ℝ) ≤ Fintype.card Q := by exact_mod_cast card_le_univ _
  have hq' := hp.trans_le hq
  have he : 0 < (2:ℝ)*Fintype.card Q-R.card := by linarith
  unfold profile center
  congr 1 <;> field_simp

lemma quantitative (x δ : ℝ) (hx : 0 < x) (hx' : x < 1) (hδ : 0 < δ) (n : ℕ) :
    ∃ (V G : Type) (_ : Countable V) (_ : Group G) (R : V → V → Prop)
      (e : G ≃ V) (S : Finset G) (a b : ℝ), cayley R e S ∧ n < S.card ∧
      IsLUB (finiteScores R) a ∧ IsLUB (lawScores R e) b ∧ 0 < a ∧ a ≤ S.card ∧
      S.card * a / (2*S.card-a) ≤ b ∧ x-δ < a/S.card ∧ b/S.card < x/(2-x) + 3*δ := by
  obtain ⟨r,N,hr,hn,hxδ,hx1,he⟩ := choose_ratio x δ hx hx' hδ
  obtain ⟨q,hq,he'⟩ := choose_ambient r N hn δ hδ
  let : NeZero N := ⟨by omega⟩
  let : NeZero q := ⟨by omega⟩
  let R := (univ : Finset (Fin r)).map (Fin.castLEEmb hn.le)
  have hR : R.card = r := by simp [R]
  let u := Fin.castLEEmb hq
  obtain ⟨V,G,v,g,A,e,S,a,b,hA,hS,ha,hb,ha0,ha1,hp,ha',hb'⟩ :=
    mixture_example u R (by omega) (by simpa [hR]) (by simp [hR];omega) δ hδ n
  rw [hR,Fintype.card_fin] at ha'
  rw [profile_eval _ (by omega),error,card_map u,hR,Fintype.card_fin,Fintype.card_fin] at hb'
  have hlow : 0 ≤ r/(N:ℝ) := by positivity
  have hf : (r/(N:ℝ))/(2-r/(N:ℝ)) ≤ x/(2-x) := by gcongr; linarith
  exact ⟨V,G,v,g,A,e,S,a,b,hA,hS,ha,hb,ha0,ha1,hp,hxδ.trans_le ha',by linarith⟩

lemma compare {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) :
    (y-x)/2 ≤ y/(2-y)-x/(2-x) ∧ y/(2-y)-x/(2-x) ≤ 2*(y-x) := by
  have hy' : 0 < 2-y := by linarith
  have hx' : 0 < 2-x := by linarith
  have hp : 1 ≤ (2-y)*(2-x) := by nlinarith
  have hq : (2-y)*(2-x) ≤ 4 := by nlinarith
  rw [div_sub_div _ _ hy'.ne' hx'.ne']
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr h)]
  · rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr h)]

lemma rescale {a b d : ℝ} (hd : 0 < d) (had : a ≤ d)
    (hb : d*a/(2*d-a) ≤ b) : (a/d)/(2-a/d) ≤ b/d := by
  have h0 : 0 < 2*d-a := by linarith
  have h1 : 0 < 2-a/d := sub_pos.mpr ((div_lt_iff₀ hd).mpr (by linarith))
  rw [div_le_iff₀ h0] at hb
  rw [div_le_div_iff₀ h1 hd]
  field_simp
  linarith

end Layer

end FiberBound
