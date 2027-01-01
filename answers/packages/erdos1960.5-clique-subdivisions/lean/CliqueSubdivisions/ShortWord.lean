module

public import CliqueSubdivisions.ShortSearch
public import CliqueSubdivisions.ShortRouter
public import CliqueSubdivisions.ShortScale
public import CliqueSubdivisions.BranchShort
public import CliqueSubdivisions.BareDistance

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace CliqueSubdivisions
namespace Short


open Bare Bare.Branch Pivot Simplicity

variable {s m n B b T J : ℕ} {v : Word s m} {S : EdgeSet n}
  {lam τ ρ δ z : ℝ}

lemma big_card (v : Word s m) (hl : ∀ x, 2 ≤ freq v x) :
    (big v univ).card = ∑ x, if 3 ≤ freq v x then freq v x else 0 := by
  rw [card_eq_sum_card_fiberwise (f := v) (t := univ) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro x _
  have hn := hl x
  have hx : (big v univ).filter (fun i => v i = x) =
      if 3 ≤ freq v x then Arms.fibre v x else ∅ := by
    ext i
    by_cases hi : v i = x
    · have he : (Arms.fibre v x).card ≠ 2 ↔ 3 ≤ freq v x := by
        change freq v x ≠ 2 ↔ _
        omega
      simp [big,clean,hi,he]
      split <;> simp_all
    split <;> simp [big,hi]
  rw [hx]
  split <;> rfl

lemma big_bounds (v : Word s m) (hl : ∀ x, 2 ≤ freq v x) :
    3*(heavy v 3).card ≤ (big v univ).card ∧ (big v univ).card ≤ 3*surplus v := by
  rw [big_card v hl,heavy,card_filter, surplus,mul_sum,mul_sum]
  constructor
  · refine sum_le_sum fun x _ => ?_
    split <;> omega
  refine sum_le_sum fun x _ => ?_
  split <;> omega

lemma volumes (hr : Regular z (δ/100) S) (hv : Records v S) :
    (1-δ/100)*surplusScale n z/z ≤ Fintype.card (Slot m) ∧
    (Fintype.card (Slot m):ℝ) ≤ (1+δ/100)*surplusScale n z/z ∧
    (1-δ/100)*surplusScale n z/2 ≤ (big v univ).card ∧
    ((big v univ).card:ℝ) ≤ 3*surplusScale n z := by
  have he : Fintype.card (Slot m) = volume S := by
    simp only [volume,hv.volume,Slot,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    omega
  rw [he]
  obtain ⟨hh,hu⟩ := big_bounds v hv.low
  rw [← hv.supply_eq] at hh
  rw [← hv.total] at hu
  refine ⟨hr.low,hr.high,?_,?_⟩
  · have h : 3*(supply (host S) 3:ℝ) ≤ (big v univ).card := by exact_mod_cast hh
    linarith only [hr.heavy,h]
  exact le_trans (by exact_mod_cast hu : ((big v univ).card:ℝ) ≤ 3*coreSurplus S)
    (mul_le_mul_of_nonneg_left hr.total (by norm_num))

lemma word_bound (hr : Regular z (δ/100) S) (hv : Records v S)
    (hh : ¬ hubs (B+1) 1 S) (hc : B ≤ supply (host S) 3)
    {p : ℝ} (hcst : ∀ A N K : ℕ, A ≤ (B+1)^2 →
      (1-δ/100)*surplusScale n z/z ≤ N →
      (N:ℝ) ≤ (1+δ/100)*surplusScale n z/z →
      (1-δ/100)*surplusScale n z/2 ≤ K →
      (K:ℝ) ≤ 3*surplusScale n z →
      Budget B A N K b T J lam τ ρ ∧ price A N b T J lam τ ρ ≤ p) :
    avg (fun π => bit (¬ Nonempty (Router (wordGraph v π) B (2*T+J+1)))) ≤ p := by
  obtain ⟨ρ₀,hs⟩ := sorted_roots (hc.trans_eq (hv.supply_eq 3))
  have hd (i) : 3 ≤ freq v (ρ₀ i) := hs i 3 ((i.isLt.trans_le hc).trans_eq (hv.supply_eq 3))
  have hmax := hv.max_degree hh
  obtain ⟨r,he,hr'⟩ := allocate_ports hv.low hmax ρ₀ hd
  have hA := port_count (d := freq v ∘ ρ₀) fun _ => hmax _
  obtain ⟨h₁,h₂,h₃,h₄⟩ := volumes hr hv
  obtain ⟨hb,hp⟩ := hcst _ _ _ hA h₁ h₂ h₃ h₄
  have h := search (f := v) hb (Arms.law_shuffle m) hr'.separate
    (fun i => hv.low (v i)) (fun i => hmax (v i))
  rw [avg,div_le_iff₀ (by positivity),Arms.mass_eq,mul_comm p,← card_univ]
  exact (Arms.mass_mono fun π _ hn hconn => hn (router v π hd hs he hr' hconn)).trans
    (h.trans (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)))

end Short
end CliqueSubdivisions
