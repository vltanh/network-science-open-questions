module

public import CliqueSubdivisions.PivotLower

/-! Endpoint estimates control every intervening graph by monotonicity.
The resulting ratio bound compares total slots to branch slots. -/

@[expose] public section

namespace CliqueSubdivisions.Pivot

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Forest Simplicity

variable {n D R b k : ℕ} {a c : ℝ}

def budget (a c : ℝ) := 54*c^2/(a^3/24)

lemma budget_pos (ha : 0 < a) (hc : 0 < c) : 0 < budget a c := by unfold budget; positivity

structure Wide (n D R k : ℕ) (a c : ℝ) : Prop where
  large : ((k^7+32+2*R*D:ℕ):ℝ) ≤ a^3/24 * baseScale D n
  slope : 160*((D:ℝ)+1)*(27*c^3) ≤ a^2/8 * factorD D n

lemma wide_eventually (hD : 4 ≤ D) (R k : ℕ) (ha : 0 < a) (c : ℝ) :
    ∀ᶠ n in atTop, Wide n D R k a c := by
  have hu := (base_grows hD).const_mul_atTop (show 0 < a^3/24 by positivity)
  have hs := (factor_grows hD).const_mul_atTop (show 0 < a^2/8 by positivity)
  filter_upwards [hu.eventually (eventually_ge_atTop (((k^7+32+2*R*D:ℕ):ℝ))),
    hs.eventually (eventually_ge_atTop (160*((D:ℝ)+1)*(27*c^3)))] with n hl hr
  exact ⟨hl,hr⟩

lemma good_between (hn : 0 < n) (ha : 0 < a) (hc : 0 < c) (hw : Wide n D R k a c)
    {X S Y : EdgeSet n} (hx : X ⊆ S) (hy : S ⊆ Y) (hl : Box D a X) (hr : Box D c Y)
    (he : lower D R X) (hh : ¬ hubs (D+1) 1 Y) :
    good D R k (budget a c * factorD D n) S := by
  have hf := factor_pos hn D
  have hb := base_pos hn D
  have hn' : ¬ hubs (D+1) 1 S := fun h => hh (hubs_mono _ _ hy h)
  have hlo := hl.loSurplus.trans (Nat.cast_le.mpr (surplus_mono hx))
  have hhi := (Nat.cast_le.mpr (size_mono hy)).trans hr.hiSize
  have hi : k^7+32+2*R*D ≤ coreSurplus S := Nat.cast_le.mp (hw.large.trans hlo)
  have hs : 160*(D+1)*coreSurplus S ≤ coreSize S := by
    have hu := (Nat.cast_le.mpr (surplus_mono hy)).trans hr.hiSurplus
    have ht := hl.loSize.trans (Nat.cast_le.mpr (size_mono hx))
    have he' := mul_le_mul_of_nonneg_right hw.slope hb.le
    have hc' := mul_le_mul_of_nonneg_left hu (show 0 ≤ 160*((D:ℝ)+1) by positivity)
    exact_mod_cast (show 160*((D:ℝ)+1)*coreSurplus S ≤ coreSize S by
      linarith only [he',hc',ht])
  have hu : coreSurplus S ≤ coreSize S :=
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < 160*(D+1))).trans hs
  refine ⟨by omega,by omega,hs,?_,?_,hn'⟩
  · have hm : slots (size S) ≤ 3*coreSize S := by
      rw [slots_eq]
      exact_mod_cast (show 2*size S ≤ 3*coreSize S by have := profile_eq S;omega)
    calc
      _ ≤ 3*(18*c^2*factorD D n*baseScale D n) :=
        hm.trans (mul_le_mul_of_nonneg_left hhi (by norm_num))
      _ = budget a c * factorD D n * (a^3/24 * baseScale D n) := by
        unfold budget
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (mul_pos (budget_pos ha hc) hf).le
  rcases he with he|he
  · subst D
    change 2*R ≤ supply (host S) 3
    have := surplus_bound hn'
    omega
  exact hubs_mono _ _ hx he

def early (D R b : ℕ) (a : ℝ) (S : EdgeSet n) :=
  Box D a S ∧ lower D R S ∧ ¬ hubs D b S

def late (D b : ℕ) (c : ℝ) (S : EdgeSet n) :=
  Box D c S ∧ (¬ hubs (D+1) 1 S) ∧ hubs D b S

def observe (D : ℕ) (t : ℝ) (E : EdgeSet n → Prop) (π : Ordering n) :=
  ∃ i : ℕ, |rescaled n D i - t| < t/2 ∧ E (reveal π i)

lemma bracket (hn : 0 < n) (ha : 0 < a) (hc : 0 < c) (hw : Wide n D R k a c)
    {π : Ordering n} (he : observe D a (early D R b a) π)
    (hl : observe D c (late D b c) π) :
    covered D R b k (budget a c * factorD D n) (steps n D (a/2) (2*c)) π := by
  obtain ⟨i,hi,hx,he',h₀⟩ := he
  obtain ⟨j,hj,hy,hh,h₁⟩ := hl
  have ht : ∃ t, hubs D b (reveal π t) := ⟨j,h₁⟩
  let t := Nat.find ht
  have hf : arrives (hubs D b) π t := ⟨Nat.find_spec ht,fun _ hu => Nat.find_min ht hu⟩
  have ht₀ : i < t := by
    by_contra! h
    exact h₀ (hubs_mono _ _ (reveal_mono π h) hf.1)
  have ht₁ : t ≤ j := Nat.find_min' ht h₁
  have ht₂ : t ≤ n.choose 2 := by
    by_contra! h
    apply hf.2 _ h
    rw [reveal_full _ _ le_rfl,← reveal_full π t h.le]
    exact hf.1
  have ht₃ : a/2 < rescaled n D t :=
    lt_trans (show a/2 < rescaled n D i by linarith only [(abs_lt.mp hi).1])
      (rescaled_strict hn D (Nat.cast_lt.mpr ht₀))
  have ht₄ : rescaled n D t ≤ 2*c := by
    refine (rescaled_strict hn D).monotone (Nat.cast_le.mpr ht₁) |>.trans ?_
    linarith only [(abs_lt.mp hj).2,hc]
  have hg := good_between hn ha hc hw (reveal_mono π ht₀.le)
    (reveal_mono π ht₁) hx hy he' hh
  let m : Fin (n.choose 2) := ⟨t-1,by omega⟩
  have hm : m.val+1 = t := by dsimp [m];omega
  refine ⟨m,mem_filter.mpr ⟨mem_univ _,?_⟩,?_,?_⟩
  · rw [hm]; exact ⟨ht₃,ht₄⟩
  · rw [hm]; exact hf
  rw [← reveal_step,hm]
  exact hg

end

end CliqueSubdivisions.Pivot
