module

public import LastCycles.EarlyError

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {A V : Type} [Fintype A] [Fintype V]
  {d n k M i t : ℕ} {x h S : ℝ}
  {E H : Finset (A × A)} {q : A → ℕ} {f : A ↪ V} {G J : Graph V}
  {a b : A} {u v : V} {e : A × A} {R : Profile A}
variable {m η c C : ℝ}

open Filter Topology

variable {W B : ℝ → ℝ}

abbrev Placement (A : Type) := Σ n : ℕ, A ↪ Fin n

def large (A : Type) : Filter (Placement A) := comap Sigma.fst atTop

omit [Fintype A] in
lemma large_iff {p : Placement A → Prop} :
    (∀ᶠ a in large A, p a) ↔ ∀ᶠ n : ℕ in atTop, ∀ f : A ↪ Fin n, p ⟨n,f⟩ := by
  rw [large,eventually_comap]
  exact eventually_congr (.of_forall fun n => ⟨fun h f => h ⟨n,f⟩ rfl,
    fun h ⟨m,f⟩ e => by dsimp at e; subst m; exact h f⟩)

omit [Fintype A] in
lemma large_estimate {p : Placement A → ℝ} {z : ℝ}
    (h : Tendsto p (large A) (𝓝 z)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ f : A ↪ Fin n, |p ⟨n,f⟩-z| ≤ ε := by
  intro ε hε
  have hh := Metric.tendsto_nhds.mp h ε hε
  exact large_iff.mp (hh.mono fun a h => show |p a-z| ≤ ε from by rw [Real.dist_eq] at h; exact h.le)

def weightedPrefix (d k : ℕ) (S : ℝ) (E : Finset (A × A)) (q : A → ℕ)
    (W B : ℝ → ℝ) (a : Placement A) :=
  travel d S (fun J => W S * reward d E q a.2 J) (exposureBill d E q a.2 W B)
    (duration d k a.1) emptyGraph 0

lemma weighted_limit (hh : Horizon d k S) (he : oriented E)
    (q : A → ℕ) (hr : flow d R) (hw : Continuous W)
    (hb : Continuous B) (hw' : ∀ x, HasDerivAt W ((#(charged q):ℝ) * W x - B x) x) :
    Tendsto (weightedPrefix d k S E q W B) (large A) (𝓝 (W 0 * R E q 0)) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=S)).exists_bound_of_continuousOn hw.continuousOn
  have hc (z) (h : 0 ≤ z) (h' : z ≤ S) : |W z| ≤ C := by
    rw [← Real.norm_eq_abs]; exact hC z ⟨h,h'⟩
  have hC' : 0 ≤ C := (abs_nonneg _).trans (hc 0 le_rfl hh.pos)
  let D := testError d (window d k) (sizeR A) (#E) S C
  let B' := allowance (fundGrowth d (window d k) (#E)) D S 0
  have hm := zero_le_one.trans (window_one hh.degree hh.scale)
  have hD : 1 ≤ D := testError_one d hm (Nat.cast_nonneg _) (Nat.cast_nonneg _) _ hC'
  have hb' : 0 < B' := zero_lt_one.trans_le
    (allowance_large (fundGrowth_nonneg _ hm _) hD (by linarith [hh.pos]))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := ε/2/B'
  have hη : 0 < η := by unfold η; positivity
  have hη' : B'*η = ε/2 := by unfold η; field_simp
  obtain ⟨δ,hδ⟩ := modulus_exists hw hb S hw' hη
  have ht := (hh.early_vanishes (#E) (2*C)).eventually
    (gt_mem_nhds (show 0 < ε/2 by positivity))
  have hs := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop
    (window d k/δ)
  apply large_iff.mpr
  filter_upwards [eventually_ge_atTop k,(base_grows hh.scale).eventually_ge_atTop (100*d^2),
    ht,hs] with n hn hm h₁ h₂
  intro f
  have hn' : 0 < sizeR (Fin n) := by
    rw [sizeR,Fintype.card_fin]
    exact_mod_cast (hh.scale.trans hn)
  have h₃ : window d k ≤ δ*sizeR (Fin n) := by
    rw [sizeR,Fintype.card_fin,mul_comm]
    exact (div_le_iff₀ hδ.positive).mp h₂
  have hx := weighted_travel (hh.stage hn hm) hm hh.scale
    (by rw [Fintype.card_fin]; exact scale_horizon hh.scale n) h₃ he q f hh.pos
    le_rfl (add_nonneg hh.pos hδ.positive.le) hη hδ hc
  rw [account,fund_empty _ _ _ _ hn',reward_empty,sub_zero,
    show sizeR (Fin n) = n by simp [sizeR]] at hx
  have hz := hx.trans_lt (show B' * η +
      2*C * n^(#E) * track d early (duration d k n) (emptyGraph : Graph (Fin n)) S < ε
        by linarith)
  rw [Real.dist_eq,(hr E q).1]
  split_ifs at hz ⊢ <;> exact hz

end LastCycles
