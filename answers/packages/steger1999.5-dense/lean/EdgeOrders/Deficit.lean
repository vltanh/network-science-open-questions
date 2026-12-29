module

public import EdgeOrders.Uniform
public import EdgeOrders.Centered

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

variable {V : Type} [LinearOrder V] {G : Finset (V × V)} {d t : ℕ}

def rowPairs (v : V) (t : ℕ) (π : Fin G.card ≃ ↥G) : ℝ :=
  ∑ e ∈ incident G v, ∑ f ∈ (incident G v).erase e, live π t e * live π t f

def rowTriples (g : V × V) (t : ℕ) (π : Fin G.card ≃ ↥G) : ℝ :=
  ∑ e ∈ (incident G g.1).erase g, ∑ f ∈ (incident G g.2).erase g,
    live π t e * live π t f * (1-live π t g)

theorem live_degree (v : V) (t : ℕ) (π : Fin G.card ≃ ↥G) :
    (∑ e ∈ incident G v, live π t e) = (degree (residualSet π t) v:ℝ) := by
  unfold live
  rw [sum_boole, degree]
  congr 2
  ext e
  simp only [incident, mem_filter]
  exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨residual_subset _ _ h.1,h.2⟩,h.1⟩⟩

theorem pairs_value (v : V) (t : ℕ) (π : Fin G.card ≃ ↥G) :
    rowPairs v t π = degree (residualSet π t) v * ((degree (residualSet π t) v:ℝ)-1) := by
  let S := incident G v
  calc
    _ = ∑ e ∈ S, live π t e * ((degree (residualSet π t) v:ℝ)-1) := by
      unfold rowPairs
      refine sum_congr rfl (fun e he => ?_)
      have h := sum_erase_add (incident G v) (live π t) he
      rw [live_degree] at h
      rw [← mul_sum, eq_sub_of_add_eq h, mul_sub, live_idem, mul_sub, mul_one]
    _ = _ := by rw [← sum_mul, show S = incident G v from rfl, live_degree]

theorem triples_value (g : V × V) (t : ℕ) (π : Fin G.card ≃ ↥G) :
    rowTriples g t π =
      if g ∈ residualSet π t then 0 else ways (residualSet π t) g := by
  unfold rowTriples
  split
  · rename_i hg
    simp [show live π t g = 1 by simp [live,hg]]
  · rename_i hg
    have hx : live π t g = 0 := by simp [live,hg]
    simp only [hx, sub_zero, mul_one, ← mul_sum, ← sum_mul, sum_erase _ hx, live_degree, ways]

theorem rowPairs_mean (hr : regular G d) (ht : t ≤ G.card) (v : V) :
    orderMean (fun π : Fin G.card ≃ ↥G => rowPairs v t π) =
      d * ((d:ℝ)-1) * ((t:ℝ) * (t-1:ℝ) / ((G.card:ℝ)*(G.card-1:ℝ))) := by
  let p := (t:ℝ) * (t-1:ℝ) / ((G.card:ℝ)*(G.card-1:ℝ))
  unfold rowPairs
  rw [orderMean_sum]
  calc
    _ = ∑ _ ∈ incident G v, ((d:ℝ)-1)*p := by
      refine sum_congr rfl (fun e he => ?_)
      rw [orderMean_sum]
      have hh : 0 < (incident G v).card := card_pos.mpr ⟨e,he⟩
      calc
        _ = ∑ _ ∈ (incident G v).erase e, p := by
          refine sum_congr rfl (fun f hf => ?_)
          obtain ⟨hne,hf⟩ := mem_erase.mp hf
          exact livePair G t ht e f (mem_filter.mp he).1 (mem_filter.mp hf).1 hne.symm
        _ = _ := by
          rw [sum_const, nsmul_eq_mul, card_erase_of_mem he, Nat.cast_sub hh,
            Nat.cast_one, show (incident G v).card = d from hr v]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, show (incident G v).card = d from hr v, mul_assoc]

theorem triple_distinct (hg : simple G) {g e f : V × V} (hg' : g ∈ G)
    (he : e ∈ (incident G g.1).erase g) (hf : f ∈ (incident G g.2).erase g) :
    e ≠ f := by
  rintro rfl
  obtain ⟨hne,he⟩ := mem_erase.mp he
  obtain ⟨h₁,h₂⟩ := mem_filter.mp he
  have h₃ := (mem_filter.mp (mem_erase.mp hf).2).2
  have hl := hg g hg'
  have hl' := hg e h₁
  apply hne
  apply Prod.ext <;> rcases h₂ with h | h <;> rcases h₃ with h' | h' <;> grind

theorem rowTriples_mean (hg : simple G) (hr : regular G d) (ht : t ≤ G.card)
    (g : V × V) (hg' : g ∈ G) :
    orderMean (fun π : Fin G.card ≃ ↥G => rowTriples g t π) =
      ((d:ℝ)-1)^2 * ((t:ℝ)*(t-1:ℝ)*(G.card-t:ℝ) /
        ((G.card:ℝ)*(G.card-1:ℝ)*(G.card-2:ℝ))) := by
  let p := (t:ℝ)*(t-1:ℝ)*(G.card-t:ℝ) /
    ((G.card:ℝ)*(G.card-1:ℝ)*(G.card-2:ℝ))
  have hc (v : V) (h : g.1 = v ∨ g.2 = v) :
      (((incident G v).erase g).card:ℝ) = (d:ℝ)-1 := by
    have he : g ∈ incident G v := mem_filter.mpr ⟨hg',h⟩
    have hp := card_pos.mpr (show (incident G v).Nonempty from ⟨g,he⟩)
    rw [card_erase_of_mem he, Nat.cast_sub hp, Nat.cast_one,
      show (incident G v).card = d from hr v]
  unfold rowTriples
  rw [orderMean_sum]
  calc
    _ = ∑ _ ∈ (incident G g.1).erase g, ((d:ℝ)-1)*p := by
      refine sum_congr rfl (fun e he => ?_)
      rw [orderMean_sum]
      calc
        _ = ∑ _ ∈ (incident G g.2).erase g, p := by
          refine sum_congr rfl (fun f hf => ?_)
          exact liveTriple G t ht e f g (mem_filter.mp (mem_erase.mp he).2).1
            (mem_filter.mp (mem_erase.mp hf).2).1 hg' (triple_distinct hg hg' he hf)
            (mem_erase.mp he).1 (mem_erase.mp hf).1
        _ = _ := by rw [sum_const, nsmul_eq_mul, hc _ (.inr rfl)]
    _ = _ := by rw [sum_const, nsmul_eq_mul, hc _ (.inl rfl), sq, mul_assoc]

variable [Fintype V]

theorem liveExpansion (G : Finset (V × V)) (t : ℕ) (π : Fin G.card ≃ ↥G) :
    blocked G (residualSet π t) =
      (1/2:ℝ)*(∑ v, rowPairs v t π) + ∑ g ∈ G, rowTriples g t π := by
  unfold blocked
  congr 1
  · rw [mul_sum]
    refine sum_congr rfl (fun v _ => ?_)
    rw [pairs_value]
    ring
  · rw [show G \ residualSet π t = G.filter (· ∉ residualSet π t) by ext; simp, sum_filter]
    exact sum_congr rfl (fun g _ => by simp [triples_value])

/-- The exact forbidden count in expectation is independent of the regular target. -/
theorem uniformDeficit (G : Finset (V × V)) (d t : ℕ) (hg : simple G) (hr : regular G d)
    (hm : 3 ≤ G.card) (ht : t ≤ G.card) :
    orderMean (fun π : Fin G.card ≃ ↥G => blocked G (residualSet π t)) =
      deficitMean G.card d t := by
  have hh : (Fintype.card V:ℝ) * d = 2 * (G.card:ℝ) := by
    simpa only [show ∀ v, degree G v = d from hr, sum_const, card_univ, nsmul_eq_mul]
      using degree_sum_real hg
  simp_rw [liveExpansion]
  rw [orderMean_add, orderMean_scale, orderMean_sum, orderMean_sum]
  simp_rw [rowPairs_mean hr ht]
  have h := sum_congr (s₁ := G) rfl (rowTriples_mean hg hr ht)
  rw [h, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul]
  have hp : (3:ℝ) ≤ G.card := by exact_mod_cast hm
  have h₁ : 0 < (G.card:ℝ)-1 := by linarith
  have h₂ : 0 < (G.card:ℝ)-2 := by linarith
  have h₃ : 0 < (G.card:ℝ) := by linarith
  unfold deficitMean
  field_simp
  linear_combination ((d:ℝ)-1)*t*(t-1:ℝ)*(G.card-2:ℝ) * hh

/-- The exact centred identity for uniform orders of a regular graph. -/
theorem centeredDeficit (G : Finset (V × V)) (d t : ℕ) (hg : simple G) (hr : regular G d)
    (hm : 3 ≤ G.card) (ht : t ≤ G.card) (π : Fin G.card ≃ ↥G) :
    blocked G (residualSet π t) - deficitMean G.card d t =
      (1-2*((d:ℝ)-1)*((t:ℝ)/G.card))*fluctuation (pairStat G t) π +
      (1-(t:ℝ)/G.card)*fluctuation (outerStat G t) π - fluctuation (tripleStat G t) π := by
  let p := (t:ℝ)/G.card
  let ℓ := (d:ℝ)-1
  let C := (G.card : ℝ) * (ℓ*p^2 + (1-p)*ℓ^2*p^2)
  have hp : 0 < (G.card:ℝ) := Nat.cast_pos.mpr (by omega)
  have h (ρ : Fin G.card ≃ ↥G) :
      blocked G (residualSet ρ t) = C + (1-2*ℓ*p)*pairStat G t ρ +
          (1-p)*outerStat G t ρ - tripleStat G t ρ :=
    centeredCount G _ d p hg hr (residual_subset _ _)
      (by rw [residual_card _ ht]; exact (mul_div_cancel₀ _ hp.ne').symm)
  have hu := orderMean_congr h
  rw [uniformDeficit _ _ _ hg hr hm ht, orderMean_sub, orderMean_add, orderMean_add,
    orderMean_const, orderMean_scale, orderMean_scale] at hu
  rw [h π, hu]
  unfold fluctuation
  dsimp [ℓ,p]
  ring

end EdgeOrders
