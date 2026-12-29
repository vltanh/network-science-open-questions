module

public import LateClique.Witnesses

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {n L t b d i j W : ℕ} {ω : Drawing n L} {p : Slot L} {v : Fin n}

variable {χ ψ : Pattern L}
variable {r J : ℕ} {z ρ α : ℝ} {x : Fin n} {c : Bool}

def score (χ : Pattern L) (r t : ℕ) (z : ℝ) (ω : Drawing n L) :=
  if consistent χ ω t then z ^ #(witnesses χ ω r t) else 0

lemma score_nonneg (hz : 0 ≤ z) (χ : Pattern L) (r t : ℕ) (ω : Drawing n L) :
    0 ≤ score χ r t z ω := by unfold score; split <;> positivity

lemma score_mono (hz : 0 ≤ z) (hu : z ≤ 1) (hp : position p = t)
    (hx : x ∉ witnesses χ ω r t) :
    score χ r (t+1) z (Function.update ω p x) ≤ score χ r t z ω := by
  unfold score
  split
  · rename_i h
    rw [ite_eq_left (h.update_pre hp)]
    exact pow_le_pow_of_le_one hz hu (card_le_card (witnesses_mono hp hx))
  split <;> positivity

lemma score_drop (hz : 0 < z) (hu : z ≤ 1) (hp : position p = t)
    (χ : Pattern L) (r : ℕ) (ω : Drawing n L) (x : Fin n) :
    score χ r (t+1) z (Function.update ω p x) ≤ score χ r t z ω / z := by
  apply (le_div_iff₀ hz).mpr
  unfold score
  split
  · rename_i h
    rw [ite_eq_left (h.update_pre hp),← pow_succ]
    exact pow_le_pow_of_le_one hz.le hu (witness_drop hp _ _ _ _)
  split <;> rw [zero_mul]; positivity

lemma score_red (hz : 0 < z) (hu : z ≤ 1) (hp : position p = t)
    (χ : Pattern L) (r : ℕ) (ω : Drawing n L) (x : Fin n) :
    score χ r (t+1) z (Function.update ω p x) ≤ score χ r t z ω +
      if x ∈ witnesses χ ω r t then score χ r t z ω * ((1-z)/z) else 0 := by
  split
  · refine (score_drop hz hu hp _ _ _ _).trans (le_of_eq ?_)
    field_simp
    ring
  rw [add_zero]
  exact score_mono hz.le hu hp (by assumption)

lemma score_blue (hz : 0 ≤ z) (hu : z ≤ 1) (hp : position p = t)
    (hχ : χ p = false) (r : ℕ) (ω : Drawing n L) (x : Fin n) :
    score χ r (t+1) z (Function.update ω p x) ≤ score χ r t z ω -
      if x ∈ witnesses χ ω r t then score χ r t z ω else 0 := by
  split
  · rename_i hx
    rw [sub_self,score,ite_eq_right]
    intro h
    exact Bool.false_ne_true (hχ.symm.trans (witness_hit hp hx h))
  rw [sub_zero]
  exact score_mono hz hu hp (by assumption)

lemma score_early (hz : 0 < z) (hu : z ≤ 1) (hp : position p = t)
    (hr : t < r) (hχ : χ p = true) (ω : Drawing n L) (x : Fin n) :
    score χ r (t+1) z (Function.update ω p x) ≤ score χ r t z ω * z +
      if x ∈ touched ω t then score χ r t z ω * (1/z-z) else 0 := by
  split
  · refine (score_drop hz hu hp _ _ _ _).trans (le_of_eq ?_)
    ring
  rename_i hx
  rw [add_zero]
  unfold score
  split
  · rename_i h
    rw [ite_eq_left (h.update_pre hp),← pow_succ]
    exact pow_le_pow_of_le_one hz.le hu (witness_new hp hr hχ hx)
  split <;> positivity

end LateClique
