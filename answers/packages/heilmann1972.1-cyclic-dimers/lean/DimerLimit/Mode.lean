module

public import DimerLimit.Reflection

@[expose] public section

open Finset

namespace DimerLimit

open Real

variable {V : Type*} [DecidableEq V] {G M N : Edges V} {S T e : Finset V}
    {i k j : ℕ} {b : Finset V → ℝ}

omit [DecidableEq V] in
theorem sized_down (n : (sized G k).Nonempty) (le : i ≤ k) :
    (sized G i).Nonempty := by
  obtain ⟨M,hm⟩ := n
  obtain ⟨a,h⟩ := mem_filter.mp hm
  obtain ⟨N,s,e⟩ := exists_subset_card_eq (show i ≤ #M by omega)
  obtain ⟨sub,m⟩ := mem_ensemble.mp a
  exact ⟨N,mem_filter.mpr ⟨mem_ensemble.mpr ⟨s.trans sub,m.subset s⟩,e⟩⟩

omit [DecidableEq V] in
theorem nonneg_total (F : Finset (Edges V)) (b : Finset V → ℝ) : 0 ≤ total F b := by
  apply sum_nonneg
  intro M _
  rw [mass_exp]
  exact (exp_pos _).le

omit [DecidableEq V] in
theorem fiber_tilt (G : Edges V) (b : Finset V → ℝ) (k : ℕ) (μ : ℝ) :
    total (sized G k) (tilt b μ) = total (sized G k) b * exp (k*μ) := by
  rw [total,total,sum_mul]
  apply sum_congr rfl
  intro M hm
  simp only [mass_exp,tilt,sum_add_distrib,sum_const,nsmul_eq_mul,(mem_filter.mp hm).2,exp_add]

theorem peak (g : Pairs G) (n : (sized G k).Nonempty) (b : Finset V → ℝ)
    (left : ∀ i : ℕ, k = i+1 → total (sized G i) b ≤ total (sized G k) b)
    (right : total (sized G (k+1)) b ≤ total (sized G k) b) (j : ℕ) :
    total (sized G j) b ≤ total (sized G k) b := by
  have p := total_pos n b
  rcases le_total k j with h|h
  · induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j h ih =>
      apply le_of_mul_le_mul_left _ p
      exact (log_concavity g b h).trans (mul_le_mul right ih (nonneg_total _ _) p.le)
  · induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j h ih =>
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      apply le_of_mul_le_mul_right _ p
      exact (log_concavity g b (show j ≤ k by omega)).trans
        (mul_le_mul ih (left k rfl) (nonneg_total _ _) p.le)

theorem choose_peak (g : Pairs G) (n : (sized G k).Nonempty) (b : Finset V → ℝ) :
    ∃ μ : ℝ, ∀ j, total (sized G j) (tilt b μ) ≤ total (sized G k) (tilt b μ) := by
  have p := total_pos n b
  cases k with
  | zero =>
    let u := total (sized G 0) b
    let v := total (sized G 1) b
    have y : 0 < u := p
    have r : 0 ≤ v := nonneg_total _ _
    refine ⟨log (u/(1+v)),peak g n _ (fun i h => by omega) ?_⟩
    rw [fiber_tilt,fiber_tilt,Nat.cast_zero,zero_mul,exp_zero,mul_one]
    simp only [zero_add,Nat.cast_one,one_mul,exp_log (show 0 < u/(1+v) by positivity)]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    change v*u ≤ u*(1+v)
    linarith
  | succ k =>
    have q := total_pos (sized_down n (Nat.le_succ k)) b
    let μ := log (total (sized G k) b / total (sized G (k+1)) b)
    have eq : total (sized G k) (tilt b μ) = total (sized G (k+1)) (tilt b μ) := by
      rw [fiber_tilt,fiber_tilt,Nat.cast_add,Nat.cast_one,add_mul,one_mul,exp_add]
      unfold μ
      rw [exp_log (div_pos q p)]
      field_simp
    refine ⟨μ,peak g n _ (fun i h => by obtain rfl : i = k := Nat.succ.inj h.symm; exact eq.le) ?_⟩
    have l := log_concavity g (tilt b μ) (Nat.le_succ k)
    rw [eq] at l
    exact le_of_mul_le_mul_left l (total_pos n _)

variable [Fintype V]

theorem match_size (g : Pairs G) (h : M ∈ ensemble G) : #M ≤ Fintype.card V := by
  obtain ⟨s,m⟩ := mem_ensemble.mp h
  have l := card_le_univ (covered M)
  rw [twice m (g.subset s)] at l
  omega

theorem centered_peak (g : Pairs G) (n : (sized G k).Nonempty) (b : Finset V → ℝ) :
    ∃ μ : ℝ, loss G b k μ ≤ canonical G b k + log (sizeOfGraph V+1) := by
  obtain ⟨μ,r⟩ := choose_peak g n b
  let F := range (Fintype.card V + 1)
  have u : total (ensemble G) (tilt b μ) ≤ (sizeOfGraph V + 1) * total (sized G k) (tilt b μ) := by
    have c : (F.card : ℝ) = sizeOfGraph V + 1 := by simp [F,sizeOfGraph]
    rw [← c,← nsmul_eq_mul,total]
    have m : ∀ M ∈ ensemble G, #M ∈ F := fun M h =>
      mem_range.mpr (Nat.lt_succ_of_le (match_size g h))
    rw [← sum_fiberwise_of_maps_to m]
    exact sum_le_card_nsmul F (fun j => total (sized G j) (tilt b μ)) _ (fun j _ => r j)
  have bound := log_le_log (total_pos (exists_match G) _) u
  have y : 0 < sizeOfGraph V+1 := by unfold sizeOfGraph; positivity
  rw [log_mul y.ne' (total_pos n _).ne',fiber_tilt,
    log_mul (total_pos n _).ne' (exp_pos _).ne',log_exp] at bound
  refine ⟨μ,?_⟩
  rw [loss,grand,pressure,canonical]
  linarith

end DimerLimit
