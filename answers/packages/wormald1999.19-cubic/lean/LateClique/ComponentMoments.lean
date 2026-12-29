module

public import LateClique.OccurrenceMean
public import LateClique.Disconnection

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {s k n K d t : ℕ} {G : Graph (Fin n)}
  {S T : Finset (Fin n)} {P : EdgeSet k} {F : EdgeSet K}
  {m r : Fin s → ℕ} {E : ∀ i, EdgeSet (m i)} {e : Pieces m r ≃ Fin K}

open Filter Topology

lemma target_even_exterior (hh : Target d F) (hd : 1 ≤ d) :
    ∀ᶠ n in evenOrders d, Even (d * (n-K)) := by
  have he : Even (d*K) := by
    rw [Nat.mul_comm,← hh.size hd,two_mul]
    exact ⟨_,rfl⟩
  filter_upwards [evenOrders_even d,(eventually_ge_atTop K).filter_mono (evenOrders_le d)]
    with n hn hK
  rw [Nat.mul_sub,Nat.even_sub (Nat.mul_le_mul_left d hK)]
  exact iff_of_true hn he

/-- Joint factorial moments of distinct connected regular component counts. See `cor:mixed`. -/
theorem componentMoments {s K d : ℕ} (hd : 3 ≤ d) (hk : 1 ≤ K)
    (m r : Fin s → ℕ) (E : ∀ i, EdgeSet (m i)) (F : EdgeSet K)
    (hf : Target d F) (hc : ∀ i, onePiece (adjacency (E i)) univ)
    (hi : ∀ i j, i ≠ j → ¬isomorphic (E i) (E j))
    (e : Pieces m r ≃ Fin K) (he : assembles e E F) :
    ∃ L : ℝ, 0 < L ∧
      Filter.Tendsto (fun j : ℕ => (j:ℝ)^K * tailProb F F j)
        Filter.atTop (nhds L) ∧
      Filter.Tendsto (fun n => mixedMoment n d r E * (Real.log n)^(K*(d-1)))
        (evenOrders d)
        (nhds ((2*((d-1).factorial:ℝ))^K * L / automorphismFactor r E)) := by
  obtain ⟨L,hL,ht,hr⟩ := prescribedLaw hk hd _ hf
  refine ⟨L,hL,ht,?_⟩
  have heven := target_even_exterior hf (by omega)
  have h := (((((factorial_quotient K).mono_left (evenOrders_le d)).mul
    (hr.comp (exterior_tendsto (evenOrders_le d) heven))).div_const
      (automorphismFactor r E:ℝ)).div (finishLaw d (by omega)) one_ne_zero)
  rw [one_mul,div_one] at h
  refine h.congr' ?_
  filter_upwards [(eventually_ge_atTop K).filter_mono (evenOrders_le d)] with n hn
  have hn' : 0 < n := hk.trans hn
  simp only [Pi.div_apply,Function.comp_apply,Nat.sub_add_cancel hn,costScale,packing_exact hf hc hi he]
  rw [mul_pow,Nat.mul_comm K,pow_mul]
  field_simp

end LateClique
