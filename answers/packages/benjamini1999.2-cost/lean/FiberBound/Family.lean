module

public import FiberBound.Bounds

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

lemma from_star (r a b d : ℝ) (hr : 1 < r) (hd : 0 < d)
    (ha : d / r ≤ a) (had : a ≤ d) (hb : d*a/(2*d-a) ≤ b) :
    d / (2*r-1) ≤ b := by
  refine le_trans ?_ hb
  rw [div_le_iff₀ (by linarith)] at ha
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left ha hd.le]

/-- Theorem 19 `thm:flagFamily`.
The flag Cayley graph has the stated degree and bounds on both thresholds. -/
theorem flagFamily (M Q : Type) [Group M] [Fintype M] [Fintype Q] (J : Finset Q)
    (m q r : ℕ) (hm : 2 ≤ m) (hr : 2 ≤ r)
    (hM : Fintype.card M = m) (hQ : Fintype.card Q = q) (hJ : J.card = r) :
    ∃ (G : Type) (_ : Group G) (e : G ≃ Flag M Q) (S : Finset G) (a b d : ℝ),
      cayley (joined J) e S ∧ d = S.card ∧ 0 < d ∧
      d = r * (m-1:ℝ) * (Fintype.card (Equiv.Perm Q) * (r:ℝ) / q) ∧
      IsLUB (finiteScores (joined (M := M) J)) a ∧ IsLUB (lawScores (joined J) e) b ∧
      d / r ≤ a ∧ a ≤ d * ((m+1:ℝ) / (r*(m-1:ℝ))) ∧
      d / (2*r-1:ℝ) ≤ b ∧
      b ≤ d * (1 / (2*r-1:ℝ) + (r-1:ℝ)^2/(r*(2*r-1:ℝ)*(q-1:ℝ)) + 2/(r*(m-1:ℝ))) := by
  have hq : r ≤ q := by simpa [hQ,hJ] using card_le_univ J
  have hj : 1 < J.card := by omega
  have hM' : 1 < Fintype.card M := by omega
  let : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
  let : Countable (Bags M Q) := Incidence.countable_bags
  obtain ⟨S,he,hd⟩ := Incidence.frame_model hM' J hj
  rw [hJ,hM] at hd
  have hr' : 1 < (r:ℝ) := by exact_mod_cast hr
  have hr0 : 0 < (r:ℝ) := by linarith
  have hm' : 1 < (m:ℝ) := by exact_mod_cast hm
  have hm0 : 0 < (m-1:ℝ) := by linarith
  have hd0 : 0 < (S.card:ℝ) := by
    rw [hd]
    exact mul_pos (mul_pos hr0 hm0) (Incidence.width_pos (by omega))
  have hs : S.Nonempty := card_pos.mp (by exact_mod_cast hd0)
  obtain ⟨a,b,ha,hb,_,had,_,hl,_⟩ := universal _ _ S he hs
  have ha0 : S.card / (r:ℝ) ≤ a := by
    have h := Incidence.star J (by omega) a ha.1
    rw [hM] at h
    refine le_trans (le_of_eq ?_) h
    rw [hd]; field_simp
  refine ⟨_,_,_,S,a,b,S.card,he,rfl,hd0,?_,ha,hb,ha0,?_,from_star r a b _ hr' hd0 ha0 had hl,?_⟩
  · simpa only [Incidence.width,hJ,hQ] using hd
  · refine (ha.2 (Incidence.finite_bound J)).trans_eq ?_
    rw [hM,hd]
    field_simp
  · have h := hb.2 (Incidence.law_bound J hj hM' he)
    rw [Incidence.bound,hQ,hM,hJ,← hd] at h
    exact h

lemma approx_family (r : ℕ) (hr : 2 ≤ r) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (V G : Type) (_ : Group G) (R : V → V → Prop) (e : G ≃ V)
      (S : Finset G) (a b : ℝ), cayley R e S ∧ IsLUB (finiteScores R) a ∧
      IsLUB (lawScores R e) b ∧ 0 < (S.card:ℝ) ∧ S.card / (r:ℝ) ≤ a ∧ a < S.card ∧
      b < S.card/(2*r-1:ℝ) + S.card*δ/r := by
  obtain ⟨n,hn⟩ := exists_nat_gt (((r-1:ℝ)^2+2) / δ)
  let q := n+r+4
  have hq : 4 ≤ q := by unfold q; omega
  have hrq : r ≤ q := by unfold q; omega
  have hq0 : 0 < q := by omega
  let : NeZero q := ⟨hq0.ne'⟩
  let M := Multiplicative (ZMod q)
  let J := (univ : Finset (Fin r)).map (Fin.castLEEmb hrq)
  have hM : Fintype.card M = q := by simp [M,ZMod.card]
  have hJ : J.card = r := by simp [J]
  obtain ⟨G,g,e,S,a,b,d,he,rfl,hd,_,ha,hb,ha0,ha1,_,hb1⟩ :=
    flagFamily M (Fin q) J q q r (by omega) hr hM (Fintype.card_fin _) hJ
  have hq' : 4 ≤ (q:ℝ) := by exact_mod_cast hq
  have hq1 : 0 < (q-1:ℝ) := by linarith
  have hr' : 2 ≤ (r:ℝ) := by exact_mod_cast hr
  have hr1 : 0 < (r:ℝ) := by linarith
  have hr2 : 0 < (2*r-1:ℝ) := by linarith
  refine ⟨_,_,_,_,_,_,a,b,he,ha,hb,hd,ha0,ha1.trans_lt ?_,hb1.trans_lt ?_⟩
  · apply mul_lt_of_lt_one_right hd
    rw [div_lt_one (by positivity)]
    nlinarith
  have hnq : (n:ℝ) < q-1 := by dsimp [q]; push_cast; linarith
  have he' : (r-1:ℝ)^2+2 < (q-1:ℝ)*δ := (div_lt_iff₀ hδ).mp (hn.trans hnq)
  have herr : (r-1:ℝ)^2 / (r*(2*r-1:ℝ)*(q-1:ℝ)) + 2/(r*(q-1:ℝ)) < δ/r := by
    calc
      _ ≤ (r-1:ℝ)^2/(r*(q-1:ℝ)) + 2/(r*(q-1:ℝ)) := by
        gcongr
        nlinarith
      _ < _ := by
        rw [← add_div]
        field_simp
        linarith
  calc
    _ = (S.card:ℝ)/(2*r-1) + S.card *
        ((r-1:ℝ)^2 / (r*(2*r-1:ℝ)*(q-1:ℝ)) + 2/(r*(q-1:ℝ))) := by ring
    _ < _ := by rw [mul_div_assoc]; gcongr

/-- Corollary 21 `cor:sharpFactor`.
Ratios approach one half along nonamenable Cayley graphs. -/
theorem sharpFactor (ε : ℝ) (hε : 0 < ε) :
    ∃ (V G : Type) (_ : Group G) (R : V → V → Prop) (e : G ≃ V)
      (S : Finset G) (a b : ℝ), cayley R e S ∧ IsLUB (finiteScores R) a ∧
      IsLUB (lawScores R e) b ∧ 0 < a ∧ a < S.card ∧ b < (1/2+ε)*a := by
  obtain ⟨r,hr⟩ := exists_nat_gt (1/ε+2)
  have hr' : 2 < (r:ℝ) := by linarith [show 0 < 1/ε by positivity]
  have hr0 : 0 < (r:ℝ) := by linarith
  have hr1 : 0 < (2*r-1:ℝ) := by linarith
  have hm : 2 ≤ r := by exact_mod_cast hr'.le
  obtain ⟨V,G,g,R,e,S,a,b,he,ha,hb,hd,ha0,ha1,hb0⟩ :=
    approx_family r hm (ε/2) (by positivity)
  refine ⟨V,G,g,R,e,S,a,b,he,ha,hb,(div_pos hd hr0).trans_le ha0,ha1,hb0.trans_le ?_⟩
  have hsmall : (r:ℝ)/(2*r-1:ℝ) ≤ 1/2+ε/2 := by
    rw [div_le_iff₀ hr1]
    have hm := (div_lt_iff₀ hε).mp (show 1/ε < r-2 by linarith)
    nlinarith
  calc
    _ = ((r:ℝ)/(2*r-1:ℝ) + ε/2) * (S.card/(r:ℝ)) := by field_simp
    _ ≤ (1/2+ε/2+ε/2) * a := by gcongr
    _ = _ := by ring

/-- Equation (23) `eq:additiveExamples`.
The single-label construction approaches discrepancy one sixth of the degree. -/
theorem additiveExamples (ε : ℝ) (hε : 0 < ε) :
    ∃ (V G : Type) (_ : Group G) (R : V → V → Prop) (e : G ≃ V)
      (S : Finset G) (a b : ℝ), cayley R e S ∧ IsLUB (finiteScores R) a ∧
      IsLUB (lawScores R e) b ∧ 0 < a ∧ a < S.card ∧ (1/6-ε)*S.card < a-b := by
  obtain ⟨V,G,g,R,e,S,a,b,he,ha,hb,hd,ha0,ha1,hb0⟩ :=
    approx_family 2 le_rfl ε hε
  norm_num at ha0 hb0
  exact ⟨V,G,g,R,e,S,a,b,he,ha,hb,by linarith,ha1,by nlinarith⟩

end FiberBound
