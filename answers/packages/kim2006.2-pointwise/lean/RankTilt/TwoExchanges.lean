module

public import RankTilt.Auxiliaries
public import RankTilt.Linearization

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

variable {V : Type} {m D : ℕ} {H : V → Finset V} {a b : ℝ}
variable {U : Finset V} {e i f j : V}

/-- The labels of the exchanges are distinct and outside the spectator set. -/
structure FreeSwaps (U : Finset V) (e i f j : V) : Prop where
  ei : e ≠ i
  fj : f ≠ j
  ef : e ≠ f
  ej : e ≠ j
  if' : i ≠ f
  ij : i ≠ j
  eu : e ∉ U
  fu : f ∉ U
  iu : i ∉ U
  ju : j ∉ U

theorem free_of_aux (he : e ∉ U) (hf : f ∉ U) (hef : e ≠ f)
    (hi : i ∉ insert e (insert f U)) (hj : j ∉ insert i (insert e (insert f U))) :
    FreeSwaps U e i f j := by
  simp only [mem_insert,not_or] at hi hj
  constructor <;> grind

def moving (e i f j : V) : Finset V := {e,i,f,j}

theorem moving_size (e i f j : V) : (moving e i f j).card ≤ 4 :=
  (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))

theorem moving_disjoint (hs : FreeSwaps U e i f j) (v : V) (hv : v ∈ moving e i f j) : v ∉ U := by
  simp only [moving,mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact hs.eu
  · exact hs.iu
  · exact hs.fu
  · exact hs.ju

def rankKernel (e i f j : V) (π : Fin m ≃ V) : ℝ :=
  ∑ s ∈ Ioc 0 m, signedTest e i f j s π / s

theorem kernel_rank_bound {S : Finset V} (hs : FreeSwaps U e i f j)
    (he : e ∈ S) (hi : i ∈ S) (π : Fin m ≃ V) :
    |rankKernel e i f j π| ≤ ∑ v ∈ S, rankCost π v := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ s ∈ Ioc 0 m, (present π s e / s + present π s i / s) := by
      refine sum_le_sum (fun s _ => ?_)
      rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) s),← add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [signedTest,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (present_diff_le _ _ _ _)).trans
        (present_diff_add _ _ _ _)
    _ = ∑ v ∈ ({e,i} : Finset V), rankCost π v := by
      rw [sum_add_distrib,rank_cost_sum,rank_cost_sum,sum_insert (by simp [hs.ei]),sum_singleton]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (insert_subset he (singleton_subset_iff.mpr hi)) (fun _ _ _ => cost_nonneg _ _)

variable [Fintype V] [Nonempty (Fin m ≃ V)]

theorem signed_exchange (h : pairModel D H) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hs : FreeSwaps U e i f j) (g R : (Fin m ≃ V) → ℝ) (hg : rankSupport U g)
    (hr : ∀ σ : Equiv.Perm V, (∀ v, v ∉ moving e i f j → σ v = v) →
      ∀ π, R (relabel m σ π) = R π ∧
        |pairExponent m H a (relabel m σ π) - pairExponent m H a π| ≤ R π) (t : ℕ) :
    let F := pairExponent m H a
    let B := fun π => g π * signedTest e i f j t π
    |4 * mean F b B + b*a*crossSign H e i f j *
      mean F b (fun π => B π * rankKernel e i f j π)| ≤
        6 * mean F b (fun π => |B π| * R π ^ 2) := by
  let F := pairExponent m H a
  let B := fun π => g π * signedTest e i f j t π
  let σ := Equiv.swap e i
  let τ := Equiv.swap f j
  have hσ (v : V) (hv : v ∉ moving e i f j) : σ v = v := by
    simp [moving] at hv
    exact Equiv.swap_apply_of_ne_of_ne hv.1 hv.2.1
  have hτ (v : V) (hv : v ∉ moving e i f j) : τ v = v := by
    simp [moving] at hv
    exact Equiv.swap_apply_of_ne_of_ne hv.2.2.1 hv.2.2.2
  have hh (v : V) (hv : v ∉ moving e i f j) : (σ.trans τ) v = v := by
    rw [Equiv.trans_apply,hσ v hv,hτ v hv]
  have hg' (ρ : Equiv.Perm V) (hρ : ∀ v, v ∉ moving e i f j → ρ v = v)
      (π : Fin m ≃ V) : g (relabel m ρ π) = g π := by
    refine hg _ _ (fun v hv => ?_)
    rw [rank_relabel,hρ v (fun hn => moving_disjoint hs v hn hv)]
  have he (π) : B (relabel m σ π) = - B π := by
    unfold B
    rw [hg' σ hσ]
    simp only [signedTest,present_relabel,σ,Equiv.swap_apply_left,Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hs.ef.symm hs.if'.symm,
      Equiv.swap_apply_of_ne_of_ne hs.ej.symm hs.ij.symm]
    ring
  have hf (π) : B (relabel m τ π) = - B π := by
    unfold B
    rw [hg' τ hτ]
    simp only [signedTest,present_relabel,τ,Equiv.swap_apply_left,Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hs.ef hs.ej,Equiv.swap_apply_of_ne_of_ne hs.if' hs.ij]
    ring
  have hw := mixedEstimate (relabel m σ) (relabel m τ) F B R b he hf
    (fun π => ⟨(hr _ hσ π).1,(hr _ hτ π).1⟩)
    (fun π => ⟨(hr _ hσ π).2,(hr _ hτ π).2,(hr _ hh π).2⟩)
  have hx (π : Fin m ≃ V) : B π * mixed (relabel m σ) (relabel m τ) F π =
      (-a*crossSign H e i f j) * (B π * rankKernel e i f j π) := by
    unfold σ τ F rankKernel
    rw [pairExchange h _ e i f j hs.ei hs.fj hs.ef hs.ej hs.if' hs.ij π]
    ring
  simp only [hx,mean_scale] at hw
  have hh' : 6*b^2 ≤ 6 := by nlinarith [hb.1,hb.2]
  have hw' := hw.trans (mul_le_mul_of_nonneg_right hh' (mean_nonneg (fun π => by positivity)))
  exact (congrArg abs (show 4 * mean F b B + b*a*crossSign H e i f j *
      mean F b (fun π => B π * rankKernel e i f j π) = _ by ring)).le.trans hw'

end RankTilt
