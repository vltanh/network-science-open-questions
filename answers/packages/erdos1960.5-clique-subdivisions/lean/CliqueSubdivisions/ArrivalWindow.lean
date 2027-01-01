module

public import CliqueSubdivisions.AttachDefs
public import CliqueSubdivisions.Orthants
public import CliqueSubdivisions.ContactBad
public import CliqueSubdivisions.ForestFit

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace CliqueSubdivisions
namespace Arrival

variable {D d : ℕ} {p : ℕ → ℝ} {t : ℝ}
/-- Edge probabilities in a positive degree window. -/
def Window (D : ℕ) (t : ℝ) (p : ℕ → ℝ) : Prop :=
  (∀ n, p n ∈ Set.Icc (0:ℝ) 1) ∧
    Tendsto (fun n : ℕ => ((n:ℝ)*p n-1) * (n:ℝ)^(1/(D:ℝ))) atTop (𝓝 t)

def Nice (n d D : ℕ) (t ε : ℝ) (S : EdgeSet n) : Prop :=
  |(cyc S).card / width n d - (if D = d then 2*t else 0)| ≤ ε ∧
  (badContact S).card / width n d ≤ ε ∧
  ∀ v, (cluster S v).card / width n d ≤ ε

open Forest

theorem Window.np (hD : 4 ≤ D) (hp : Window D t p) :
    Tendsto (fun n : ℕ => (n:ℝ)*p n) atTop (𝓝 1) := by
  have he := (hp.2.div_atTop (factor_grows hD)).add_const 1
  rw [zero_add] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  change ((n:ℝ)*p n-1) * factorD D n / factorD D n + 1 = _
  rw [mul_div_cancel_right₀ _ (factor_pos hn D).ne',sub_add_cancel]

lemma Window.zero (hD : 4 ≤ D) (hp : Window D t p) : Tendsto p atTop (𝓝 0) := by
  apply ((hp.np hD).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact mul_div_cancel_left₀ _ (show (n:ℝ) ≠ 0 by positivity)

lemma Window.small (hD : 4 ≤ D) (hp : Window D t p) :
    Tendsto (fun n => p n * factorD D n) atTop (𝓝 0) := by
  have hd : 0 < 1-1/(D:ℝ) :=
    sub_pos.mpr (one_div_lt_one_div_of_lt zero_lt_one
      (show (1:ℝ) < D by exact_mod_cast (show 1 < D by omega)) |>.trans_eq (div_one 1))
  have hg := (tendsto_rpow_atTop hd).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply ((hp.np hD).div_atTop hg).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n:ℝ) := by positivity
  simp only [Function.comp_apply,Real.rpow_sub hn',Real.rpow_one,factorD]
  field_simp

theorem Window.shift (hD : 4 ≤ D) (hp : Window D t p) :
    Window D t (fun n => p (n+1)) := by
  refine ⟨fun n => hp.1 (n+1),?_⟩
  have hr := (tendsto_natCast_div_add_atTop (1:ℝ)).rpow_const
    (p := 1/(D:ℝ)) (Or.inl one_ne_zero)
  have hs := ((hp.2.sub (hp.small hD)).comp (tendsto_add_atTop_nat 1)).mul hr
  rw [sub_zero,Real.one_rpow,mul_one] at hs
  apply hs.congr
  intro n
  simp only [Function.comp_apply,factorD,Nat.cast_add,Nat.cast_one]
  rw [Real.div_rpow (by positivity) (by positivity)]
  field_simp
  ring

private def oddsShift (p : ℕ → ℝ) (n : ℕ) := (n:ℝ)*p n / (1-p n) - 1

private lemma odds_limit (hD : 4 ≤ D) (hp : Window D t p) :
    Tendsto (fun n => oddsShift p n * factorD D n) atTop (𝓝 t) := by
  have he := (hp.2.add (hp.small hD)).div ((hp.zero hD).const_sub 1)
    (by norm_num : (1:ℝ)-0 ≠ 0)
  rw [add_zero,sub_zero,div_one] at he
  apply he.congr'
  filter_upwards [(hp.zero hD).eventually_lt_const zero_lt_one] with n hn
  have hh := (sub_pos.mpr hn).ne'
  rw [Pi.div_apply]
  unfold oddsShift factorD
  field_simp
  ring

private lemma fit_eq {n : ℕ} {z : ℝ} (hn : 0 < n) (hz : 0 < z)
    (he : parameter z = 1 + oddsShift p n) : probAt n z = p n := by
  have hu : parameter z = n*p n/(1-p n) := by rw [he,oddsShift]; ring
  have hn' : 0 < (n:ℝ) := by positivity
  have hpn : 1-p n ≠ 0 := by
    intro h
    rw [h,div_zero] at hu
    exact (parameter_pos hz).ne' hu
  rw [prob_at hn hz]
  have hpos := parameter_pos hz
  rw [div_eq_iff (by positivity),hu]
  field_simp
  ring

/-- At the saddle parameter, the edge law is exact and the scaled tilt tends to 2t. -/
lemma Window.fit (hD : 4 ≤ D) (ht : 0 < t) (hp : Window D t p) :
    ∃ ζ : ℕ → ℝ, (∀ᶠ n in atTop, 0 < ζ n) ∧ Tendsto ζ atTop (𝓝 0) ∧
      Tendsto (fun n => ζ n * factorD D n) atTop (𝓝 (2*t)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)*ζ n^3 / Real.log n) atTop atTop ∧
      ∀ᶠ n in atTop, probAt n (ζ n) = p n := by
  let b := oddsShift p
  let ζ := fun n => solve (b n)
  have hs : Tendsto (fun n => b n*factorD D n) atTop (𝓝 t) := odds_limit hD hp
  have hb : Tendsto b atTop (𝓝 0) := by
    apply (hs.div_atTop (factor_grows hD)).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact mul_div_cancel_right₀ _ (factor_pos hn D).ne'
  have hg : ∀ᶠ n in atTop, 0 < ζ n ∧ ζ n ≤ 2*b n ∧
      2*b n - 8*(b n)^2 ≤ ζ n ∧ probAt n (ζ n) = p n := by
    filter_upwards [hs.eventually_const_lt ht,eventually_gt_atTop 0,
      hb.eventually_le_const (show (0:ℝ) < 1/4 by norm_num)] with n he hn h
    obtain ⟨hz,hu,hl,hfit⟩ := solve_spec (pos_of_mul_pos_left he (factor_pos hn D).le) h
    exact ⟨hz,hu,hl,fit_eq hn hz hfit⟩
  have hf : Tendsto (fun n => ζ n * factorD D n) atTop (𝓝 (2*t)) := by
    have hu := hs.const_mul 2
    have hl := hu.sub ((hb.mul hs).const_mul 8)
    rw [zero_mul,mul_zero,sub_zero] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
    · filter_upwards [hg,eventually_gt_atTop 0] with n he hn
      have hh := mul_le_mul_of_nonneg_right he.2.2.1 (factor_pos hn D).le
      linarith only [hh]
    filter_upwards [hg,eventually_gt_atTop 0] with n he hn
    exact (mul_le_mul_of_nonneg_right he.2.1 (factor_pos hn D).le).trans_eq (mul_assoc _ _ _)
  refine ⟨ζ,hg.mono (fun _ h => h.1),?_,hf,?_,hg.mono (fun _ h => h.2.2.2)⟩
  · have hu := hb.const_mul 2
    rw [mul_zero] at hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (hg.mono fun _ h => h.1.le) (hg.mono fun _ h => h.2.1)
  apply ((hf.pow 3).pos_mul_atTop (by positivity) (root_relative hD)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h := factor_pos hn D
  change (ζ n*factorD D n)^3 * _ = _
  field_simp

theorem Window.supply (hD : 4 ≤ D) (ht : 0 < t) (hp : Window D t p) (b : ℕ) :
    Tendsto (fun n => prob (independent (p n)) (hubs (n := n) D b))
      atTop (𝓝 (tail (intensity D t) b)) := by
  obtain ⟨ζ,hζ,hz,hf,hg,he⟩ := hp.fit hD ht
  have hm : Tendsto (fun n : ℕ => (n:ℝ)*ζ n^D) atTop (𝓝 ((2*t)^D)) := by
    apply (hf.pow D).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hD' : 0 < (D:ℝ) := Nat.cast_pos.mpr (by omega)
    rw [mul_pow,factorD,← Real.rpow_mul_natCast (Nat.cast_nonneg n),
      div_mul_cancel₀ _ hD'.ne',Real.rpow_one,mul_comm]
  let w (n : ℕ) : EdgeSet n → ℝ := independent (p n)
  have hw (n : ℕ) : ∀ S, 0 ≤ w n S := independent_nonneg (hp.1 n).1 (hp.1 n).2
  have hw₁ (n : ℕ) : ∑ S, w n S = 1 := independent_sum _ _
  have htight : TightProfiles w ζ := by
    intro ε hε
    obtain ⟨C,hC,hC'⟩ := concentration hζ hz hg ε hε
    refine ⟨C,hC,?_⟩
    filter_upwards [he,hC'] with n he' hc
    rw [he'] at hc
    exact hc
  apply supply_from_histogram D b hD t ht w ζ hw hζ hz hm
  apply core_histogram_limit w ζ hw hw₁ hζ hz (grows hg) htight
  exact simplicity_of_tightness w ζ hw hw₁ (fun _ _ _ h => by simp only [w,independent,h])
    hζ hz (grows hg) htight

private lemma mass_scale {ζ : ℕ → ℝ} (hD : 4 ≤ D) (hd : D ≤ d)
    (hf : Tendsto (fun n => ζ n * factorD D n) atTop (𝓝 (2*t))) :
    Tendsto (fun n : ℕ => (n:ℝ)*ζ n / width n d)
      atTop (𝓝 (if D = d then 2*t else 0)) := by
  have h : Tendsto (fun n => ζ n * factorD d n) atTop (𝓝 (if D = d then 2*t else 0)) := by
    by_cases he : D = d
    · subst d
      rwa [ite_eq_left rfl]
    rw [ite_eq_right he]
    have hlt : 1/(d:ℝ) < 1/(D:ℝ) :=
      one_div_lt_one_div_of_lt (Nat.cast_pos.mpr (show 0 < D by omega))
        (by exact_mod_cast lt_of_le_of_ne hd he)
    have hq := (tendsto_rpow_neg_atTop (sub_pos.mpr hlt)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have hv := hf.mul hq
    rw [mul_zero] at hv
    apply hv.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n:ℝ) := by positivity
    rw [Function.comp_apply,neg_sub,Real.rpow_sub hn',factorD,factorD]
    field_simp
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n:ℝ) := by positivity
  rw [width,Real.rpow_sub hn',Real.rpow_one,factorD]
  field_simp

private lemma nice_of_bounds {n : ℕ} {z ε δ : ℝ} {S : EdgeSet n}
    (hn : 0 < n) (hε : 0 < ε)
    (hs : |n*z / width n d - (if D = d then 2*t else 0)| ≤ ε/2)
    (hu : δ * (n*z / width n d) ≤ ε/2)
    (hc : |((cyc S).card:ℝ) - n*z| ≤ δ*(n*z))
    (hb : ((badContact S).card:ℝ) ≤ δ*(n*z))
    (hl : ∀ v, ((cluster S v).card:ℝ) ≤ δ*(n*z)) :
    Nice n d D t ε S := by
  have hw := width_pos hn d
  have h {x : ℝ} (hx : x ≤ δ*(n*z)) : x / width n d ≤ ε/2 :=
    (div_le_div_of_nonneg_right hx hw.le).trans (by rwa [mul_div_assoc])
  unfold Nice
  refine ⟨?_,(h hb).trans (half_le_self hε.le),fun v => (h (hl v)).trans (half_le_self hε.le)⟩
  apply (abs_sub_le _ (n*z / width n d) _).trans
  rw [← sub_div,abs_div,abs_of_pos hw]
  exact (add_le_add (h hc) hs).trans_eq (add_halves ε)

theorem Window.nice (hD : 4 ≤ D) (hd : D ≤ d) (ht : 0 < t) (hp : Window D t p)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => prob (independent (p n)) (fun S => ¬ Nice n d D t ε S))
      atTop (𝓝 0) := by
  obtain ⟨ζ,hζ,hz,hf,hg,he⟩ := hp.fit hD ht
  let δ := ε / 2 / (2*t+1)
  have hδ : 0 < δ := by unfold δ; positivity
  let L := if D = d then 2*t else 0
  have hL : L < 2*t+1 := by unfold L; split <;> linarith only [ht]
  have hs := mass_scale hD hd hf
  have hs' := (hs.sub_const L).abs
  change Tendsto _ _ (𝓝 |L-L|) at hs'
  rw [sub_self,abs_zero] at hs'
  have hlim := (cyclic_concentration ζ hζ hz hg δ hδ).add (bad_contact_limit ζ hζ hz hg δ hδ)
  rw [add_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun n =>
    prob_nonneg (independent_nonneg (hp.1 n).1 (hp.1 n).2) _) ?_ hlim
  filter_upwards [eventually_gt_atTop 0,he,hs'.eventually_le_const (half_pos hε),
    hs.eventually_le_const hL] with n hn hf' hs'' hL'
  rw [← hf']
  apply prob_add (independent_nonneg (show 0 ≤ probAt n (ζ n) by rw [hf']; exact (hp.1 n).1)
    (show probAt n (ζ n) ≤ 1 by rw [hf'];exact (hp.1 n).2))
  intro S hS ho
  apply lt_of_not_ge
  intro hb
  obtain ⟨hc,hl⟩ := not_or.mp ho
  refine hS (nice_of_bounds hn hε hs'' ?_ (le_of_not_gt hc) hb
    (fun v => le_of_not_gt fun hv => hl ⟨v,hv⟩))
  exact (mul_le_mul_of_nonneg_left hL' hδ.le).trans_eq
    (div_mul_cancel₀ _ (by positivity : 2*t+1 ≠ 0))

end Arrival
end CliqueSubdivisions
