module

public import FiberBound.AxisSelection
public import FiberBound.Transport

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Axis

namespace Selection

def line (x : ℤ) : Point := (horiz^x,())

def marks (A : Finset ℕ) (C : Point → Finset Point) : Set ℤ :=
  {x | horiz^x ∈ pick A (C (line x))}

lemma point_line (x : ℤ) (i : ℕ) :
    point (horiz^(x-i)) i = line x := by
  refine Prod.ext ?_ rfl
  change horiz^i * horiz^(x-i) = horiz^x
  rw [←zpow_natCast,←zpow_add,add_sub_cancel]

variable {A : Finset ℕ} {C : Point → Finset Point} {x : ℤ} {i : ℕ}

lemma here (hc : cells C) (hi : i ∈ A) (hx : x-i ∈ marks A C) :
    horiz^(x-i) ∈ pick A (C (line x)) := by
  change horiz^(x-i) ∈ pick A (C (line (x-i))) at hx
  have hh : point (horiz^(x-i)) i ∈ C (line (x-i)) :=
    (fits_chosen _ _ _).1 _ hx _ hi
  rw [point_line] at hh
  rwa [hc.2 _ _ hh]

lemma is_packing (A : Finset ℕ) (hc : cells C) : packing A (marks A C) := by
  intro x i hi j hj hu hv
  have h := point_line x i
  have h' := h.trans (point_line x j).symm
  have hxy := (fits_chosen A (C (line x)) (Virtual.Label.pin (C (line x)))).2
    _ (here hc hi hu) _ (here hc hj hv) i hi j hj (congrArg Prod.fst h')
  rw [hxy] at h'
  exact point_inj _ h'

lemma line_iff (h₀ : 0 ∈ A) (hc : cells C) (x : ℤ) :
    line x ∈ occupied A (C (line x)) ↔ hit A (marks A C) x := by
  rw [covered_slot]
  constructor
  · rintro ⟨z,hz,i,hi,he⟩
    have hv : z = horiz^(x-i) := mul_left_cancel
      (congrArg Prod.fst (he.trans (point_line x i).symm))
    subst z
    have hm : line (x-i) ∈ C (line x) := selected_in h₀ hz
    exact ⟨i,hi,show horiz^(x-i) ∈ pick A (C (line (x-i))) by rwa [hc.2 _ _ hm]⟩
  rintro ⟨i,hi,hm⟩
  exact ⟨_,here hc hi hm,i,hi,point_line x i⟩

lemma covered_sum (A : Finset ℕ) (T : Set ℤ) (L : ℕ) :
    covered A T L = (∑ i ∈ range L, if hit A T (i : ℕ) then (1:ℝ) else 0) / L := by
  rw [covered,←sum_filter,sum_const,nsmul_eq_mul,mul_one]

lemma local_bound (h₀ : 0 ∈ A) (hc : cells C)
    (L : ℕ) (hL : 0 < L) (ρ : ℝ) (hr : ∀ T, packing A T → covered A T L ≤ ρ) :
    (∑ i ∈ range L, credit A (C (line i)) (line i)) ≤ ρ * L := by
  have h := hr _ (is_packing A hc)
  rw [covered_sum,div_le_iff₀ (by positivity)] at h
  simpa only [credit,line_iff h₀ hc] using h

open MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → Point → Finset Point}

lemma credit_norm (A : Finset ℕ) (K : Finset Point) (v : Point) :
    ‖credit A K v‖ ≤ 1 := by
  unfold credit
  split <;> simp

lemma mean_here (h₀ : 0 ∈ A) (hs : stable μ Y) (v : Point) :
    (∫ ω, credit A (Y ω v) v ∂μ) = ∫ ω, credit A (Y ω (1,())) (1,()) ∂μ := by
  have hv : shift v.1 (1,()) = v := by simp [shift_apply]
  obtain ⟨τ,hτ,h⟩ := hs v.1
  rw [←hτ.integral_comp' (fun ω => credit A (Y ω v) v)]
  apply integral_congr_ae
  filter_upwards with ω
  simpa only [hv] using
    (show credit A (Y (τ ω) (shift v.1 (1,()))) (shift v.1 (1,())) =
      credit A (Y ω (1,())) (1,()) by rw [h,shifted_credit h₀])

lemma mean_bound [IsProbabilityMeasure μ]
    (h₀ : 0 ∈ A) (hc : ∀ ω, cells (Y ω)) (ho : readable Y) (hs : stable μ Y)
    (L : ℕ) (hL : 0 < L) (ρ : ℝ) (hr : ∀ T, packing A T → covered A T L ≤ ρ) :
    (∫ ω, credit A (Y ω (1,())) (1,()) ∂μ) ≤ ρ := by
  have hi (i : ℕ) (_ : i ∈ range L) :
      Integrable (fun ω => credit A (Y ω (line i)) (line i)) μ :=
    ho.int _ (fun K => credit A K (line i)) 1 (fun _ => credit_norm _ _ _)
  have h := integral_mono (integrable_finsetSum _ hi)
    (integrable_const (μ := μ) (ρ*L)) (fun ω => local_bound h₀ (hc ω) L hL ρ hr)
  rw [integral_finsetSum _ hi] at h
  simp only [mean_here h₀ hs,sum_const,card_range,nsmul_eq_mul] at h
  simp only [integral_const,probReal_univ,one_smul] at h
  rw [mul_comm] at h
  exact le_of_mul_le_mul_right h (by positivity)

end Selection

end Axis

end FiberBound
