module

public import CliqueSubdivisions.BareReady
public import CliqueSubdivisions.Branch

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions
namespace Bare

variable {n B k L : ℕ} {z : ℝ}

/-- The router restricted to the first k roots. -/
lemma router_prefix {G : SimpleGraph (Fin n)} (R : Router G B L) (hk : k ≤ B) :
    Nonempty (Router G k L) := by
  let e : Fin k ↪ Fin B := Fin.castLEEmb hk
  let keep (x : Fin B × ℕ) : Option (Fin k × ℕ) :=
    if h : x.1.val < k then some (⟨x.1.val, h⟩, x.2) else none
  have fix (i : Fin k) (a : ℕ) : keep (e i, a) = some (i, a) := by simp [keep, e]
  refine ⟨⟨e.trans R.root, fun i => R.cap (e i), fun i d => R.enough (e i) d,
    fun v => (R.label v).bind keep, ?_, ?_⟩⟩
  · intro i
    simp [R.free]
  intro i j h a b ha hb
  obtain ⟨p,hp⟩ := R.link (e i) (e j) (e.injective.ne h) a b ha hb
  refine ⟨p, fun x hx => ?_⟩
  rcases hp x hx with hl|hl <;> simp [hl, fix]

lemma routed_cliques {S : EdgeSet n} (hr : ∃ L, Nonempty (Router (host S) B L))
    (hm : ¬ hubs B 1 S) :
    ∀ d : ℕ, 3 ≤ d → (occurs (⊤ : SimpleGraph (Fin (d+1))) S ↔ hubs d (d+1) S) := by
  rintro d hd
  constructor
  · rintro ⟨L,h⟩
    exact clique_necessary (by omega) h
  intro hs
  have hk : d+1 ≤ B := by
    by_contra h
    have he := supply_antitone (host S) (show B ≤ d by omega)
    exact hm (le_trans (show 1 ≤ d+1 by omega) (hs.trans he))
  obtain ⟨L,⟨R⟩⟩ := hr
  obtain ⟨R'⟩ := router_prefix R hk
  exact ⟨L, (clique_test _ _ _ (by omega) R').mpr hs⟩

lemma cap_router_le (hB : 4 ≤ B) (w : EdgeSet n → ℝ) (hw : Law w) :
    prob w (fun S => ¬ ∃ L, Nonempty (Router (host S) B L)) ≤
      prob w (fun S => ¬ ready B (work B) S) + 256 / ((B:ℝ)+1)^2 := by
  have hk : 65536*(B+1)^4 ≤ work B :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  have hr := router_bound B (work B) n hB hk w hw.nonneg hw.total hw.card
  have he : 16777216 * ((B:ℝ)+1)^6 / (work B:ℝ) = 256 / ((B:ℝ)+1)^2 := by
    rw [work]
    push_cast
    field_simp
    ring
  rw [he] at hr
  exact le_trans (prob_add hw.nonneg (fun _ h h' => ⟨not_not.mp h', h⟩)) (add_le_add le_rfl hr)

private lemma degree_excess {S : EdgeSet n} (hz : 0 < z) (hc : 4 ≤ cap n z)
    (h : hubs (cap n z) 1 S) : (n:ℝ)*z^3 < coreMoment 256 S := by
  let b := cap n z
  have hb : (4:ℝ) ≤ b := by exact_mod_cast hc
  have hm : (b:ℝ)^256 ≤ coreMoment 256 S := by exact_mod_cast moment_hub 256 S hc h
  refine lt_of_lt_of_le (cap_bounds n hz).2 (le_trans ?_ hm)
  change ((b:ℝ)+1)^128 ≤ (b:ℝ)^256
  rw [show (256:ℕ) = 2*128 by decide, pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith only [hb]) _

lemma cap_degree_prob (z : ℕ → ℝ) (w : ∀ n, EdgeSet n → ℝ)
    (hz : ∀ᶠ n in atTop, 0 < z n) (hs : Tendsto z atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*z n^3) atTop atTop)
    (hw : ∀ᶠ n in atTop, AtParameter n (z n) (w n)) :
    Tendsto (fun n => prob (w n) (hubs (cap n (z n)) 1)) atTop (𝓝 0) := by
  have hm := (hs.const_mul (2*1 * 4^256)).add ((full_histogram z w hz hs hw).const_mul 2)
  rw [mul_zero, mul_zero, add_zero] at hm
  have hb := band_eventually hz hs hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm ?_ ?_
  · filter_upwards [hw, hb] with n h b
    exact prob_nonneg (h.law b).nonneg _
  filter_upwards [hw, hb, (cap_grows hg).eventually (eventually_ge_atTop 4),
    hs.eventually_le_const (by positivity : (0:ℝ) < 1/(2*2^256))] with n h b hc hu
  refine le_trans ?_ (core_moment_tail 256 (q:=1) zero_lt_one b.count b.pos hu (w n))
  apply prob_mono (h.law b).nonneg
  intro S hS
  rw [div_one]
  exact degree_excess b.pos hc hS

end Bare
end CliqueSubdivisions
