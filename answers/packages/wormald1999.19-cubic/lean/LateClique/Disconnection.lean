module

public import LateClique.RegularDisconnection

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {d k n m j i : ℕ} {η : ℝ}
    {S T : Finset (Fin n)} {G : Graph (Fin n)}
variable {C K B x : ℝ}
open Filter Topology
variable {l : Filter ℕ} {L : ℝ}

lemma minimum_even (d : ℕ) (hn : 2 ≤ n) : Even (d*(n-minimumSize n d)) := by
  rw [minimumSize]
  split
  · assumption
  rename_i h
  rw [Nat.even_mul] at *
  right
  rw [Nat.even_iff] at *
  push Not at h
  obtain ⟨_,hh⟩ := h
  rw [Nat.odd_iff] at hh
  omega

def ordersAt (d k : ℕ) := (atTop : Filter ℕ) ⊓ 𝓟 {n | minimumSize n d = k}

lemma orders_eq (d k : ℕ) : ∀ᶠ n in ordersAt d k, minimumSize n d = k :=
  eventually_inf_principal.mpr (.of_forall fun _ h => h)

lemma minimum_split {f : ℕ → ℝ} (d : ℕ) (h : ∀ k, 1 ≤ k → k ≤ 2 →
    Tendsto f (ordersAt d k) (𝓝 L)) :
    Tendsto f atTop (𝓝 L) := by
  apply tendsto_iff_forall_eventually_mem.mpr
  intro s hs
  have h₁ := eventually_inf_principal.mp
    ((tendsto_iff_forall_eventually_mem.mp (h 1 le_rfl (by omega))) s hs)
  have h₂ := eventually_inf_principal.mp
    ((tendsto_iff_forall_eventually_mem.mp (h 2 (by omega) le_rfl)) s hs)
  filter_upwards [h₁,h₂] with n h₁ h₂
  have hm := minimum_pos n d
  have hn := minimum_le n d
  by_cases he : minimumSize n d = 1
  · exact h₁ he
  exact h₂ (show minimumSize n d = 2 by omega)

lemma smallConstant_pos (d k : ℕ) : 0 < smallConstant d k := by
  unfold smallConstant
  exact div_pos (mul_pos (by positivity) (prod_pos (fun _ _ => by positivity))) (by positivity)

lemma raw_orders (hd : 3 ≤ d) (hk : 1 ≤ k) (hu : k ≤ 2) :
    Tendsto (fun n => raw n d * (Real.log n)^(minimumSize n d * (d-1)) /
      smallConstant d (minimumSize n d)) (ordersAt d k) (𝓝 1) ∧
    Tendsto (fun n => rareShape n d) (ordersAt d k) (𝓝 1) := by
  have hl : ordersAt d k ≤ atTop := inf_le_left
  have he : ∀ᶠ n in ordersAt d k, Even (d*(n-k)) := by
    filter_upwards [orders_eq d k,(eventually_ge_atTop (2:ℕ)).filter_mono hl]
      with n hn h₂
    rw [← hn]
    exact minimum_even _ h₂
  have hp : ∀ᶠ n in ordersAt d k, sourceEvent (n:=n) d k (fun _ => True) := by
    filter_upwards [orders_eq d k] with n hn
    rw [← hn]
    exact raw_source n (by omega)
  have ht := isolated_count_limit hl he (tinyLaw hk hd (by omega))
  obtain ⟨h₁,h₂⟩ := event_limit hl hd hk (smallConstant_pos d k)
    (fun _ _ => True) hp ht
  have h₃ := h₁.div_const (smallConstant d k)
  rw [div_self (smallConstant_pos _ _).ne'] at h₃
  constructor
  · refine h₃.congr' ?_
    filter_upwards [orders_eq d k] with n hn
    simp [conditionedEvent,raw,hn]
  refine h₂.congr' ?_
  filter_upwards [orders_eq d k] with n hn
  simp [conditionedEvent,conditionedShape,rareShape,raw,hn]

/-- Disconnection probabilities and the typical disconnection in each parity class and under regularity.
See `main:disconnection`. -/
theorem disconnectionLaw (d : ℕ) (hd : 3 ≤ d) :
    ∃ L : ℝ, Filter.Tendsto (fun j : ℕ =>
      (j:ℝ)^(d+1) * tailProb (fullSet (d+1)) (fullSet (d+1)) j)
        Filter.atTop (nhds L) ∧
      ((d-1).factorial:ℝ)^(d+1) < regularConstant d L ∧
      Filter.Tendsto (fun n => conditional n d * (Real.log n)^(d^2-1))
        (evenOrders d) (nhds (regularConstant d L)) ∧
      Filter.Tendsto (fun n => rareRegularShape n d) (evenOrders d) (nhds 1) ∧
      Filter.Tendsto (fun n => raw n d * (Real.log n)^(minimumSize n d * (d-1)) /
        smallConstant d (minimumSize n d)) Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun n => rareShape n d) Filter.atTop (nhds 1) := by
  obtain ⟨L,h₁,h₂,h₃,h₄⟩ := regular_disconnection d hd
  exact ⟨L,h₁,h₂,h₃,h₄,
    minimum_split d (fun _ hk hu => (raw_orders hd hk hu).1),
    minimum_split d (fun _ hk hu => (raw_orders hd hk hu).2)⟩

end LateClique
