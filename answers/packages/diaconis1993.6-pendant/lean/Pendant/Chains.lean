module

public import Pendant.Transition
public import Pendant.Finite
public import Pendant.Attachment

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Pendant
open FiniteChain

variable {V : Type} [Fintype V]

private lemma layer_nontrivial (r : ℕ) (hr : 0 < r) (hn : r < Fintype.card V) :
    (layer V r).Nontrivial := by
  suffices t : ∀ n k : ℕ, 0 < k → k < n → 1 < n.choose k by
    rw [← one_lt_card_iff_nontrivial,layer,card_powersetCard,card_univ]
    exact t _ _ hr hn
  rintro (_|n) (_|k) h h' <;> try omega
  rw [Nat.choose_succ_succ]
  have h₀ := Nat.choose_pos (show k ≤ n by omega)
  have h₁ := Nat.choose_pos (show k.succ ≤ n by omega)
  omega

private lemma constant_walk {G : SimpleGraph V} {g : V → ℝ}
    (h : vertexEnergy G g = 0) (i j : V) (p : G.Walk i j) : g i = g j := by
  have edge (a b : V) (e : G.Adj a b) : g a = g b := by
    let D := fun u v => if G.Adj u v then (g u-g v)^2 else 0
    have hd (u v) : 0 ≤ D u v := by unfold D; split <;> positivity
    have ht : (g a-g b)^2 ≤ ∑ i, ∑ j, D i j := by
      rw [show (g a-g b)^2 = D a b from (ite_eq_left e).symm]
      exact (single_le_sum (fun j _ => hd a j) (mem_univ b)).trans
        (single_le_sum (fun u _ => sum_nonneg (fun j _ => hd u j)) (mem_univ a))
    change (∑ i, ∑ j, D i j) / 2 = 0 at h
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [ht,h,sq_nonneg (g a-g b)]))
  induction p with
  | nil => rfl
  | cons e _ ih => exact (edge _ _ e).trans ih

private lemma strict_walk (G : SimpleGraph V) (hc : G.Connected)
    (hd : ∀ i, 1 ≤ (G.degree i:ℝ))
    (h : second univ (fun i => (G.degree i:ℝ)) (walkStep G) (1-0)) : False := by
  obtain ⟨g,hc₀,hN,he⟩ := h.1
  have hz : vertexEnergy G g = 0 := by
    rw [vertex_form,form_identity _ _ _ _ _ (vertex_proposals G hd)]
    apply sum_eq_zero
    intro i hi
    rw [he i hi]
    ring
  obtain ⟨a⟩ := hc.nonempty
  have ha (i : V) : g i = g a := (hc.preconnected i a).elim (constant_walk hz i a)
  have ht : (∑ i, (G.degree i:ℝ)) * g a = 0 := by
    rw [sum_mul]
    exact (sum_congr rfl (fun i _ => congrArg (fun y => (G.degree i:ℝ)*y) (ha i).symm)).trans hc₀
  have hw : 0 < (∑ i, (G.degree i:ℝ)) :=
    sum_pos (fun i _ => zero_lt_one.trans_le (hd i)) ⟨a,mem_univ _⟩
  have h₀ (i : V) : g i = 0 := (ha i).trans ((mul_eq_zero.mp ht).resolve_left hw.ne')
  simp [h₀] at hN

/-- The expectation operators are reversible, and their second eigenvalues
give the best free-center inequalities. See `thm:chains`. -/
theorem chains {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (hG : G.Connected) (hr : 0 < r) (hn : r < Fintype.card V) :
    reversible univ (fun i => (G.degree i:ℝ)) (walkStep G) ∧
    reversible (layer V r) (occupiedDegree G) (exclusionStep G) ∧
    ∃ γ δ : ℝ, 0 < γ ∧ 0 < δ ∧ gaps G r γ δ ∧
      (∀ a : ℝ, Controls (vertexCost G) (vertexEnergy G) a ↔ a ≤ γ) ∧
      (∀ a : ℝ, Controls (exclusionCost G r) (exclusionEnergy G r) a ↔ a ≤ δ) := by
  have hnt : 1 < Fintype.card V := by omega
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hnt
  have hd (i : V) : 1 ≤ (G.degree i:ℝ) := by
    exact_mod_cast hG.preconnected.degree_pos_of_nontrivial i
  have h₁ := vertex_proposals G hd
  have h₂ := edge_proposals G r hr hd
  have hn' : (univ : Finset V).Nontrivial := one_lt_card_iff_nontrivial.mp
    (by rwa [card_univ])
  obtain ⟨γ,hγ,v,p⟩ := sorted _ _ _ _ _ hn' h₁ _ (vertex_form G)
  obtain ⟨δ,_,e,q⟩ := sorted _ _ _ _ _ (layer_nontrivial r hr hn) h₂ _ (edge_form G r)
  have hp : 0 < γ := hγ.lt_of_ne fun h => strict_walk G hG hd (h ▸ v)
  refine ⟨law _ _ _ _ _ h₁,law _ _ _ _ _ h₂,γ,δ,hp,?_,⟨v,e⟩,p,q⟩
  have hw := wideComparison G r 1 γ hr hn (by norm_num) hd hp ((p γ).mpr le_rfl)
  have hn₀ : 0 < Fintype.card V := by omega
  have ht := (q _).mp hw
  exact lt_of_lt_of_le (lt_max_of_lt_left (by positivity)) ht

/-- Simultaneous failure in terms of algebraic second eigenvalues.
See `cor:spectral-failure`. -/
theorem spectralFailure (c : ℝ) (hc : 0 < c) :
    ∃ M : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], M ≤ Fintype.card V →
      ∀ (h : V) (r : ℕ), 2 ≤ r → r ≤ Fintype.card V →
        let G := attachment {h}
        G.Connected ∧ ∃ γ δ : ℝ, 0 < γ ∧ 0 < δ ∧ gaps G r γ δ ∧ r*δ < c*γ := by
  obtain ⟨M,hM⟩ := graphFailure c hc
  refine ⟨M,?_⟩
  intro V _ _ hm h r hr hn
  obtain ⟨hg,hw,he⟩ := hM V hm h r hr hn
  obtain ⟨_,_,γ,δ,hγ,hδ,hgap,p,q⟩ :=
    chains (attachment {h}) r hg (by omega) (by rw [Fintype.card_option]; omega)
  refine ⟨hg,γ,δ,hγ,hδ,hgap,?_⟩
  have hw' := (p _).mp hw
  have he' := lt_of_not_ge (fun e => he ((q _).mpr e))
  have hr₀ : (0:ℝ) < r := by exact_mod_cast show 0 < r by omega
  have hd := (lt_div_iff₀ (by positivity : (0:ℝ) < 3*r)).mp he'
  linarith only [hd,mul_le_mul_of_nonneg_left hw' hc.le]

/-- The same family of factors compares gaps and transfers admissible constants.
See `cor:spectral-factor`. -/
theorem spectralFactor (n s r : ℕ) (c : ℝ) (hr : 0 < r) (hn : r < n) :
    validFactor n s r c ↔
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), Fintype.card V = n →
      G.Connected → (∀ i, s ≤ G.degree i) → ∀ γ δ : ℝ, gaps G r γ δ → c*γ ≤ r*δ := by
  have hr₀ : (0:ℝ) < r := by exact_mod_cast hr
  constructor
  · intro h V _ _ G hv hg hd γ δ hz
    obtain ⟨_,_,a,b,ha,_,hgap,p,q⟩ := chains G r hg hr (by rwa [hv])
    have h₁ : a = γ := sub_right_inj.mp (IsGreatest.unique hgap.1 hz.1)
    have h₂ : b = δ := sub_right_inj.mp (IsGreatest.unique hgap.2 hz.2)
    subst a b
    have t := (q _).mp (h V G hv hg hd γ ha ((p γ).mpr le_rfl))
    rwa [mul_comm (r:ℝ),← div_le_iff₀ hr₀]
  intro h V _ _ G hv hg hd γ hγ hw
  obtain ⟨_,_,a,b,_,hb,hgap,p,q⟩ := chains G r hg hr (by rwa [hv])
  apply (q _).mpr
  rcases le_total c 0 with hc|hc
  · exact (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc hγ.le) hr₀.le).trans hb.le
  rw [div_le_iff₀ hr₀,mul_comm b]
  exact (mul_le_mul_of_nonneg_left ((p _).mp hw) hc).trans (h V G hv hg hd a b hgap)

end Pendant
