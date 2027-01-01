module

public import CliqueSubdivisions.InsertionTrack

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions

open Insertion

theorem insertion_lower {m : ℕ} (D : ℕ) (hD : 4 ≤ D) (i : Fin (m+1))
    (r : Fin (m+1) → ℝ) (p q : ℕ → ℝ)
    (hp : Tendsto (fun n : ℕ => (n:ℝ) * p n) atTop (𝓝 1))
    (hq : Tendsto (fun n : ℕ => (n:ℝ) * q n) atTop (𝓝 1))
    (hpq : ∀ᶠ n in atTop, p n ≤ q n) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (U B : Fin (m+1) → Finset (Fin n)) (C : Fin (m+1) → Fin n → Fin n → Prop),
      Monotone U → (∀ j x y, C j x y → C j y x) →
      (∀ j, |(U j).card / width n D - r j| ≤ ε) →
      (∀ j, (B j).card / width n D ≤ ε) →
      (∀ j x, (univ.filter (C j x)).card / width n D ≤ ε) →
      insertionRate D i r - δ ≤ (n:ℝ) *
        prob (incidentWeight (p n) (q n)) (insertTrack D i U B C) := by
  by_contra! h
  let ε (k : ℕ) := 1 / ((k:ℝ)+1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he (k) : 0 < ε k := by unfold ε; positivity
  have hbad (k : ℕ) := (frequently_atTop.mp (h (ε k) (he k))) (k+1)
  choose N hN U B C hu hs hv hb hc hlt using hbad
  have hn (k : ℕ) : 0 < N k := Nat.succ_pos k |>.trans_le (hN k)
  have hlarge : Tendsto N atTop atTop :=
    tendsto_atTop_mono (f := fun k => k) (fun k => (Nat.le_succ k).trans (hN k)) tendsto_id
  have hU (j) : Tendsto (fun k => (U k j).card / width (N k) D) atTop (𝓝 (r j)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε
      (fun _ => norm_nonneg _) (fun k => by rw [Real.norm_eq_abs]; exact hv k j)
  have hL := cap_zero m D hn hε he
  have hB : Tendsto (fun k => (univ.biUnion (B k)).card / width (N k) D) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL
      (fun k => div_nonneg (Nat.cast_nonneg _) (width_pos (hn k) D).le) ?_
    exact fun k => div_le_div_of_nonneg_right (Nat.cast_le.mpr (union_cap (hn k) (hb k)))
      (width_pos (hn k) D).le
  have hsym (k) (x y : Fin (N k)) : conflicts (C k) x y → conflicts (C k) y x := by
    rintro ⟨j,hj⟩
    exact ⟨j,hs k j x y hj⟩
  have hsub (k) : previous ∅ (U k) i ⊆ U k i ∧ U k i ⊆ U k (Fin.last m) :=
    ⟨previous_subset (hu k) i, hu k (Fin.le_last i)⟩
  have hp' : Tendsto (fun k => N k * p (N k)) atTop (𝓝 1) := hp.comp hlarge
  have hq' : Tendsto (fun k => N k * q (N k)) atTop (𝓝 1) := hq.comp hlarge
  have hpq' := hlarge.eventually hpq
  have ht := insertion_limit D hD N hlarge _ _ hp' hq' hpq'
    (fun k => previous ∅ (U k) i) (fun k => U k i) (fun k => U k (Fin.last m))
    (fun k => univ.biUnion (B k)) (fun k => conflicts (C k)) (fun k => cap m (N k) D (ε k))
    (previous 0 r i) (r i) hsub hsym (fun k => conflict_cap (hn k) (hc k))
    (previous_limit D hU i) (hU i) (width_scale hD hlarge _ _ (hU (Fin.last m))) hB hL
  have hr := rates_eventually hlarge _ _ hp' hq' hpq'
  have hlt' : insertionRate D i r - δ < insertionRate D i r := sub_lt_self _ hδ
  obtain ⟨k,hk,hw⟩ := ((ht.eventually_const_lt hlt').and hr).exists
  exact (hlt k).not_ge (hk.le.trans (mul_le_mul_of_nonneg_left
    (prob_mono hw.nonneg fun _ => track_of_ok (hu k) i) (Nat.cast_nonneg _)))

end CliqueSubdivisions
