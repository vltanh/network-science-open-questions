module

public import CliqueSubdivisions.ShortWord
public import CliqueSubdivisions.BareCliqueRoute
public import CliqueSubdivisions.ForestFull

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace CliqueSubdivisions
namespace Bare


variable {n k B L J : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin k)}
  {S : EdgeSet n}

lemma any_order (H : SimpleGraph (Fin k)) (h : k ≤ B) (R : Router G B L)
    (hd : ∀ d, demand H d ≤ supply G d) : Contains H G L := by
  let σ := Tuple.sortDesc (deg H)
  let H' := H.comap σ
  have hx : deg H' = deg H ∘ σ := by
    funext i
    unfold deg nbr
    rw [← Fintype.card_subtype]
    change _ = (univ.filter (H.Adj (σ i))).card
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquiv σ fun _ => Iff.rfl)
  have ha : Antitone (deg H') := hx.symm ▸ Tuple.antitone_sortDesc _
  have ht (d) : demand H' d = demand H d := by
    unfold demand
    rw [hx,← Fintype.card_subtype,← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquiv σ fun _ => Iff.rfl)
  obtain ⟨R'⟩ := router_prefix R h
  obtain ⟨P⟩ := routed H' G L ha R' (fun d => (ht d).trans_le (hd d))
  have hm {i j} (he : H.Adj i j) : H'.Adj (σ.symm i) (σ.symm j) := by
    simpa only [H',SimpleGraph.comap_adj,Equiv.apply_symm_apply] using he
  refine ⟨⟨σ.symm.toEmbedding.trans P.root,fun i j he => P.path _ _ (hm he),?_,?_⟩⟩
  · exact fun i j he v hv u => P.clear _ _ (hm he) v hv (σ.symm u)
  intro i j u w he he' v hv hv'
  rcases P.separate _ _ _ _ (hm he) (hm he') v hv hv' with h|h
  · exact Or.inl ⟨σ.symm.injective h.1,σ.symm.injective h.2⟩
  exact Or.inr ⟨σ.symm.injective h.1,σ.symm.injective h.2⟩

lemma change_bound {x y : Fin n} (p : Route G x y L) (h : p.len ≤ J) :
    Nonempty (Route G x y J) :=
  ⟨⟨p.len,p.pos,h,p.atStep,p.start,p.finish,p.adj,p.inj⟩⟩

lemma separated (hf : ¬ close B J S) {d : ℕ} (hd : 3 ≤ d) (hs : supply (host S) d ≤ B)
    (h : ∀ i, 2 ≤ deg H i) (P : Model H (host S) L) {i j} (he : H.Adj i j)
    (hi : d ≤ deg H i) (hj : d ≤ deg H j) : J < (P.path i j he).len := by
  have hu := subset_core (P.used_thick h)
  by_contra! hp
  exact hf ⟨d,hd,hs,_,_,hu (P.root_used i),hu (P.root_used j),P.root.injective.ne he.ne,
    hi.trans ((P.root_degree i).trans (card_le_card (nbr_mono le_rfl hu _))),
    hj.trans ((P.root_degree j).trans (card_le_card (nbr_mono le_rfl hu _))),
    change_bound _ hp⟩

/-- The upper bound applies to the chosen routes. The separation condition applies
to every path between vertices in a sufficiently small upper degree tail. -/
def Service {n : ℕ} (z δ : ℝ) (S : EdgeSet n) : Prop :=
  let B := roots n z δ
  (∃ L : ℕ, (L:ℝ) ≤ (1+12*δ)*reach n z ∧ Nonempty (Router (host S) B L)) ∧
  ¬ close B ⌊(1-8*δ)*reach n z⌋₊ S

theorem conditional_service {z : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/16)
    (hz : ∀ᶠ n in atTop, 0 < z n) (hs : Tendsto z atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*z n^3) atTop atTop) :
    ∀ᶠ n in atTop, ∀ w : EdgeSet n → ℝ, Law w →
      prob w (fun S => Regular (z n) (δ/100) S ∧ ¬ Service (z n) δ S) ≤
        32 * (surplusScale n (z n))^(-δ/3) := by
  filter_upwards [Short.scales hδ hδ' hz hs hg, distance_scale hδ hδ' hz hs hg,
    distance_bound hδ hδ' hz hs hg,hz] with n h h₁ h₂ hp
  intro w hw
  obtain ⟨b,T,J,lam,τ,ρ,ht,hc⟩ := h
  let B := roots n (z n) δ
  let p := (surplusScale n (z n))^(-δ/3)
  have hpp : 0 ≤ p := by unfold p surplusScale; positivity
  have hu := short_router_bound B (2*T+J+1) n p hpp w hw.nonneg hw.total hw.card
    (Regular (z n) (δ/100)) (fun S hr => ⟨(h₁ S hr).1,(h₁ S hr).2.1⟩)
    (fun _ _ _ S hr hv => Short.word_bound hr hv (h₁ S hr).2.2.1 (h₁ S hr).2.2.2.1 hc)
  have hl := h₂ w hw.nonneg hw.total hw.card
  refine le_trans (prob_add hw.nonneg ?_) ((add_le_add hu hl).trans_eq ?_)
  · rintro S ⟨hr,hn⟩ hnr
    refine ⟨hr,by_contra fun hf => hn ⟨⟨2*T+J+1,by exact_mod_cast ht,?_⟩,hf⟩⟩
    exact by_contra fun hx => hnr ⟨hr,hx⟩
  unfold p
  ring

/-- Simultaneous length and degree comparison in either random graph model.
See `ext:test`. -/
theorem degree_comparison (z : ℕ → ℝ) (w : ∀ n, EdgeSet n → ℝ)
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/16)
    (hz : ∀ᶠ n in atTop, 0 < z n) (hs : Tendsto z atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*z n^3) atTop atTop)
    (hw : ∀ᶠ n in atTop, AtParameter n (z n) (w n)) :
    Tendsto (fun n => prob (w n) (fun S =>
      (∀ k : ℕ, k ≤ roots n (z n) δ → ∀ H : SimpleGraph (Fin k), (∀ i, 2 ≤ deg H i) →
        (occurs H S ↔ ∀ d, demand H d ≤ supply (host S) d) ∧
        (occurs H S → ∃ L : ℕ, (L:ℝ) ≤ (1+12*δ)*reach n (z n) ∧ Contains H (host S) L)) ∧
      ¬ close (roots n (z n) δ) ⌊(1-8*δ)*reach n (z n)⌋₊ S)) atTop (𝓝 1) := by
  have h₀ := typical z w (δ/100) (by positivity) hz hs hg hw (profiles z w hz hs hg hw)
  have h₁ : Tendsto (fun n => (surplusScale n (z n))^(-δ/3)) atTop (𝓝 0) := by
    rw [neg_div]
    exact (tendsto_rpow_neg_atTop (by positivity)).comp hg
  have h₂ := (h₀.add (h₁.const_mul 32)).const_sub 1
  rw [mul_zero,add_zero,sub_zero] at h₂
  have ha := band_eventually hz hs hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₂ tendsto_const_nhds ?_ ?_
  · filter_upwards [conditional_service hδ hδ' hz hs hg,hw,ha] with n h hw hb
    have hp := hw.law hb
    apply sub_le_comm.mp
    rw [← prob_not hp.total]
    refine le_trans (prob_add hp.nonneg ?_) (add_le_add le_rfl (h _ hp))
    intro S hn hreg
    refine ⟨not_not.mp hreg,?_⟩
    rintro ⟨⟨L,hL,⟨R⟩⟩,hf⟩
    apply hn
    refine ⟨?_,hf⟩
    intro k hk H hH
    have he (h : occurs H S) (d : ℕ) : demand H d ≤ supply (host S) d := by
      obtain ⟨M,h⟩ := h
      exact necessary H _ M hH h d
    exact ⟨⟨he,fun hd => ⟨L,any_order H hk R hd⟩⟩,fun h => ⟨L,hL,any_order H hk R (he h)⟩⟩
  filter_upwards [hw,ha] with n h hb
  exact prob_one (h.law hb).nonneg (h.law hb).total _

end Bare
end CliqueSubdivisions
