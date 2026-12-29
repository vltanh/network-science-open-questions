module

public import FiberBound.Family
public import FiberBound.Four
public import FiberBound.Region
public import FiberBound.Strict

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

open scoped BigOperators

/-- Lemma 17 `lem:selector`.
Selectors on independent uniform flags agree at most at the mean Jaccard rate. -/
theorem selector {Q : Type} [Fintype Q] (J : Finset Q) (hJ : J.Nonempty)
    (f g : Equiv.Perm Q → Q) (hf : ∀ σ, f σ ∈ chosen J σ) (hg : ∀ τ, g τ ∈ chosen J τ) :
    (𝔼 σ, 𝔼 τ, if f σ = g τ then (1:ℝ) else 0) ≤
      𝔼 σ, 𝔼 τ, ((chosen J σ ∩ chosen J τ).card:ℝ) / (chosen J σ ∪ chosen J τ).card := by
  let : Nonempty Q := hJ.to_set.nonempty
  exact Layer.cross_bound hJ f g hf hg

/-- Equation (17) `eq:envelopeEstimate`.
Finite parameters give explicit errors at arbitrarily large degrees. -/
theorem envelopeEstimate (r N q : ℕ) (hr : 2 ≤ r) (hn : r < N) (hq : N ≤ q)
    (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    ∃ (V G : Type) (_ : Countable V) (_ : Group G) (R : V → V → Prop)
      (e : G ≃ V) (S : Finset G) (a b : ℝ), cayley R e S ∧ n < S.card ∧
      IsLUB (finiteScores R) a ∧ IsLUB (bondScores R e S) b ∧
      r / (N:ℝ) ≤ a/S.card ∧
      b/S.card < (r/(N:ℝ))/(2-r/(N:ℝ)) + 3/(r*(r/(N:ℝ))^2) + 3*(r:ℝ)^2/(q-r:ℝ) + δ := by
  let : NeZero N := ⟨by omega⟩
  let : NeZero q := ⟨by omega⟩
  let J := (univ : Finset (Fin r)).map (Fin.castLEEmb hn.le)
  have hJ : J.card = r := by simp [J]
  let u := Fin.castLEEmb hq
  obtain ⟨V,G,v,g,R,e,S,a,b,he,hs,ha,hb,_,_,_,ha',hb'⟩ :=
    Layer.mixture_example u J (by omega) (by simpa [hJ]) (by simp [hJ];omega) δ hδ n
  rw [hJ,Fintype.card_fin] at ha'
  rw [Layer.profile_eval _ (by omega),Layer.error,card_map u,hJ,Fintype.card_fin,
    Fintype.card_fin,← mul_div_assoc] at hb'
  exact ⟨V,G,v,g,R,e,S,a,b,he,hs,ha,bond_lub he hb,ha',hb'⟩

/-- Theorems 3 and 4, bond formulation `thm:strictBound`.
The direct bond threshold, its nonattainment and its finite-degree improvement. -/
theorem bondThreshold {G V : Type} [Group G] [Countable V] [Infinite V]
    (R : V → V → Prop) (e : G ≃ V) (S : Finset G) (he : cayley R e S) (hs : S.Nonempty) :
    ∃ a b : ℝ, IsGLB (boundaryRatios e S) (S.card-a) ∧ IsLUB (finiteScores R) a ∧
      IsLUB (bondScores R e S) b ∧ b ∉ bondScores R e S ∧ 0 < a ∧ a ≤ S.card ∧
      b ≤ a ∧ S.card*a/(2*S.card-a) ≤ b ∧ a/2 < b ∧
      a-b < (3-2*Real.sqrt 2)*S.card ∧
      (a < S.card → S.card*a/(2*S.card-a) +
        Real.exp (-Real.log (2*S.card)/(1-a/S.card))/8 ≤ b) := by
  obtain ⟨a,b,ha,hb,ha0,had,hba,hlo,hh,_⟩ := universal R e S he hs
  have hl := bond_lub he hb
  refine ⟨a,b,(isoperimetry _ _ _ he a).mp ha,ha,hl,?_,ha0,had,hba,hlo,hh,?_,
    fun h => (strictBound R e S he hs a b ha hb h).1⟩
  · intro ht
    obtain ⟨d,hd,h⟩ := nonattainment R e S he b ht
    exact h.not_ge (hl.1 hd)
  · rcases had.eq_or_lt with h|h
    · have hd := ha0.trans_eq h
      rw [h] at hlo
      rw [show S.card*(S.card:ℝ)/(2*S.card-S.card) = S.card by
        rw [show 2*(S.card:ℝ)-S.card = S.card by ring,mul_div_cancel_right₀ _ hd.ne']] at hlo
      have hp : 0 < 3-2*Real.sqrt 2 := by nlinarith [Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)]
      linarith [mul_pos hp hd]
    · exact (strictBound R e S he hs a b ha hb h).2.2

/-- Theorem 2 `thm:closedRegion`.
The normalized limit region for invariant open-bond laws with finite clusters. -/
theorem bondRegion (x y : ℝ) :
    (0 ≤ x ∧ x ≤ 1 ∧ x/(2-x) ≤ y ∧ y ≤ x) ↔
    ∀ (ε : ℝ), 0 < ε → ∀ (n : ℕ),
      ∃ (V G : Type) (_ : Countable V) (_ : Infinite V) (_ : Group G)
        (R : V → V → Prop) (e : G ≃ V) (S : Finset G) (a b : ℝ),
        cayley R e S ∧ n < S.card ∧ IsGLB (boundaryRatios e S) (S.card-a) ∧
        IsLUB (finiteScores R) a ∧ IsLUB (bondScores R e S) b ∧ a < S.card ∧
        |a/S.card-x| < ε ∧ |b/S.card-y| < ε := by
  rw [closedRegion]
  constructor
  · intro h ε hε n
    obtain ⟨V,G,v,g,R,e,S,a,b,he,hs,ha,hb,had,h₁,h₂⟩ := h ε hε n
    exact ⟨V,G,v,he.infinite ha had,g,R,e,S,a,b,he,hs,(isoperimetry _ _ _ he a).mp ha,
      ha,bond_lub he hb,had,h₁,h₂⟩
  · intro h ε hε n
    obtain ⟨V,G,v,_,g,R,e,S,a,b,he,hs,_,ha,hb,had,h₁,h₂⟩ := h ε hε n
    obtain ⟨_,b',_,hb',_⟩ := universal R e S he (card_pos.mp (by omega))
    obtain rfl := hb.unique (bond_lub he hb')
    exact ⟨V,G,v,g,R,e,S,a,b,he,hs,ha,hb',had,h₁,h₂⟩

end FiberBound
