module

public import FactorObstructions.Series

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

variable {d : ℝ} {p : V → ℝ}

lemma Certificate.optimal (hc : G.Certificate d w p) (gl : G.Loopless) (hd : 0 ≤ d) :
    G.BaselineOptimal d w := by
  intro M hm
  have ht := hc.value (paired.const G 1)
  simp only [weight,mul_one,sum_const,nsmul_eq_mul] at ht
  rw [← mark_weight,hc.value (hm.relax gl 3).paired,ht,mul_sum,mul_sum]
  refine sum_le_sum fun v hv => ?_
  rw [mem_full.mp hv]
  have hi := mul_le_mul_of_nonneg_left (hm.degree v) (hc.1 v)
  linarith [mul_le_mul_of_nonneg_left hi hd]

/-- Exact dual test for equality in the uniform packing bound. -/
theorem optimal_iff_certificate (gl : G.Loopless) (hg : G.Bridgeless) (hd : G.DegreeCap d)
    (h₄ : 4 ≤ d) (w : E → ℝ) :
    G.BaselineOptimal d w ↔ ∃ p, G.Certificate d w p := by
  constructor
  · intro hb
    have hf (v) (hv : v ∈ G.full d) : 0 < ((G.star v).card : ℝ) := by
      rw [mem_full.mp hv]
      linarith
    obtain ⟨p,hp,he⟩ := price_representation hf fun _ hz => hb.direction gl hg hd h₄ hz
    refine ⟨p,hp,fun e => ?_⟩
    have hs := he _ (paired.series G e)
    rw [mark_weight] at hs
    simpa [mark,sum_ite_mem] using hs
  rintro ⟨p,hp⟩
  exact hp.optimal gl (by linarith)

def NoPairs (G : Graph V E) : Prop := ∀ S, (G.cut S).card ≠ 2

omit [Fintype V] in
lemma NoPairs.singleton (h : G.NoPairs) (e : E) : G.series e = {e} := by
  have hd (z : E → ℝ) : G.paired z :=
    fun S a b hn hc => (h S (hc ▸ card_pair hn)).elim
  ext a
  rw [mem_singleton]
  constructor
  · intro ha
    have hh := (hd (mark {e})).equal ha
    by_contra hn
    simp [mark,hn] at hh
  rintro rfl
  exact G.series_self _

noncomputable def paid (G : Graph V E) (d : ℝ) (p : V → ℝ) (v : V) :=
  if v ∈ G.full d then p v else 0

lemma ends (gl : G.Loopless) (p : V → ℝ) (d : ℝ) (e : E) :
    (∑ v ∈ G.full d, p v * ((G.star v ∩ {e}).card : ℝ)) =
      G.paid d p (G.left e) + G.paid d p (G.right e) := by
  have hv (v : V) : p v * ((G.star v ∩ {e}).card : ℝ) =
      (if G.left e = v then p v else 0) + (if G.right e = v then p v else 0) := by
    rw [inter_comm]
    by_cases hl : G.left e = v
    · have hr : G.right e ≠ v := fun h => gl e (hl.trans h.symm)
      have he : e ∈ G.star v := mem_star.mpr (.inl hl)
      simp [hl,hr,he]
    by_cases hr : G.right e = v
    · have he : e ∈ G.star v := mem_star.mpr (.inr hr)
      simp [hl,hr,he]
    have he : e ∉ G.star v := by simp [mem_star,hits,hl,hr]
    simp [hl,hr,he]
  simp only [hv,sum_add_distrib,sum_ite_eq,paid]

lemma NoPairs.certificate (h : G.NoPairs) (gl : G.Loopless) :
    G.Certificate d w p ↔ (∀ v, 0 ≤ p v) ∧
      ∀ e, w e = G.paid d p (G.left e) + G.paid d p (G.right e) := by
  simp only [Certificate,h.singleton,sum_singleton,ends gl]

end FactorObstructions.Graph
