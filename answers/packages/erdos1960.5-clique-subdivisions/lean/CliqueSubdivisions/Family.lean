module

public import CliqueSubdivisions.Profile
public import CliqueSubdivisions.Hit

/-! Joint first steps for a set of demands, with variable target size. -/

@[expose] public section

namespace CliqueSubdivisions

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {n k : ℕ}

private theorem restrictRouter {G : SimpleGraph (Fin n)} {R L : ℕ}
    (A : Router G R L) (h : k ≤ R) : Nonempty (Router G k L) := by
  let e : Fin k ↪ Fin R := Fin.castLEEmb h
  let cut (ia : Fin R × ℕ) : Option (Fin k × ℕ) :=
    if hi : ia.1.val < k then some (⟨ia.1.val,hi⟩,ia.2) else none
  have cut_e (i : Fin k) (a : ℕ) : cut (e i,a) = some (i,a) := by
    simp [cut,e]
  refine ⟨⟨e.trans A.root,fun i => A.cap (e i),fun i d => A.enough (e i) d,
    fun v => (A.label v).bind cut,?_,?_⟩⟩
  · intro i
    simp [A.free]
  · intro i j hij a b ha hb
    obtain ⟨p,hp⟩ := A.link (e i) (e j) (e.injective.ne hij) a b ha hb
    refine ⟨p,?_⟩
    intro x hx
    rcases hp x hx with he|he <;> simp [he,cut_e]

private theorem all_targets {D R l L m b : ℕ} {π : Ordering n}
    (hf : arrives (hubs D b) π m) (hr : available D R l L (reveal π m)) :
    Separated D l (host (reveal π m)) ∧
    ∀ k ≤ R, ∀ H : SimpleGraph (Fin k), (∀ i, 2 ≤ deg H i) → Antitone (deg H) →
      (∀ i, deg H i ≤ D) → demand H D = b → arrives (occurs H) π m ∧
        Contains H (host (reveal π m)) L := by
  obtain ⟨⟨A⟩,hs,hsep⟩ := hr
  refine ⟨hsep,?_⟩
  intro k hk H hH ha hd he
  subst b
  obtain ⟨A'⟩ := restrictRouter A hk
  have hl : ∀ d < D, demand H d ≤ supply (host (reveal π m)) d := by
    intro d h
    have hk' : demand H d ≤ k := by
      simpa only [demand,card_univ,Fintype.card_fin] using!
        card_filter_le univ (fun i => d ≤ deg H i)
    exact hk'.trans (hk.trans (hs.trans (supply_antitone _ (by omega))))
  refine ⟨first_target (fun i => host (reveal π i)) H L m D hH ha A' hd hl hf,
    routed _ _ _ ha A' ?_⟩
  intro d
  rcases lt_trichotomy d D with h|rfl|h
  · exact hl _ h
  · exact hf.1
  · have hz : demand H d = 0 := by
      unfold demand
      simp [show ∀ i, ¬ d ≤ deg H i from fun i => (hd i).trans_lt h |>.not_ge]
    rw [hz]
    exact Nat.zero_le _

theorem family_window (D R : ℕ) (I : Finset ℕ) (l L : ℕ → ℕ)
    (W : Finset (Fin (n.choose 2))) (good : Fin (n.choose 2) → EdgeSet n → Prop)
    (U δ : ℝ) (hn : 0 < n) (h : stepEstimates D R I l L W good U δ) :
    prob uniformOrder (covered D I W good) ≤
      prob uniformOrder (familyHit (n := n) D R I l L) +
      I.card * (W.card : ℝ) * (U * Real.sqrt δ / ((n:ℝ)/2)) := by
  let bad (m : Fin (n.choose 2)) (S : EdgeSet n) :=
    ¬ available D R (l (m.val+1)) (L (m.val+1)) S
  let E (x : ℕ × Fin (n.choose 2)) (π : Ordering n) :=
    atStep (hubs D x.1) π x.2 ∧ good x.2 (through π x.2) ∧ bad x.2 (through π x.2)
  have hu := prob_union (A := covered D I W good) (B := familyHit D R I l L)
    uniform_nonneg (I ×ˢ W) E (by
      rintro π ⟨hc,hg⟩ hf
      by_contra hnone
      apply hf
      intro b hb
      obtain ⟨m,hm,hfirst⟩ := hc b hb
      refine ⟨m.val+1,hfirst,all_targets (R := R) hfirst ?_⟩
      rw [reveal_step]
      exact by_contra fun hbad => hnone
        ⟨(b,m),mem_product.mpr ⟨hb,hm⟩,arrives_step hfirst,hg m hm,hbad⟩)
  refine hu.trans (add_le_add_right ?_ _)
  let C := U * Real.sqrt δ / ((n:ℝ)/2)
  calc
    _ ≤ ∑ _x ∈ I ×ˢ W, C := by
      apply sum_le_sum
      rintro ⟨b,m⟩ hbm
      obtain ⟨hb,hm⟩ := mem_product.mp hbm
      obtain ⟨ht,hbad,hp⟩ := h.2 m hm
      have hc : (n:ℝ) ≤ 2 * ((m.val : ℝ)+1) := by exact_mod_cast ht
      have hx := step_estimate _ _ (bad m) m h.1 (hp b hb) hbad
      refine (step_bound _ _ _ (hubs_mono D b) m).trans (hx.trans ?_)
      exact div_le_div_of_nonneg_left (mul_nonneg h.1 (Real.sqrt_nonneg _))
        (by positivity) (by linarith)
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul]

theorem family_limit (D : ℕ) (R : ℕ → ℕ) (I : ℕ → Finset ℕ) (l L : ℕ → ℕ → ℕ)
    (hp : UniformProfiles D R I l L) :
    Tendsto (fun n => prob uniformOrder (familyHit (n := n) D (R n) (I n) (l n) (L n)))
      atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro z hz
    let ε := (1-z)/3
    have hε : 0 < ε := by unfold ε; linarith
    obtain ⟨W,good,U,δ,hstep,ht⟩ := hp ε hε
    filter_upwards [hstep,ht.eventually_lt_const hε,eventually_gt_atTop 0] with n hs ht' hn
    have hw := hs.1.trans (family_window D (R n) (I n) (l n) (L n) (W n)
      (good n) (U n) (δ n) hn hs.2)
    have : z < 1 - 2*ε := by unfold ε; linarith
    linarith
  · intro z hz
    exact Eventually.of_forall fun _ => (prob_one uniform_nonneg (uniform_sum _) _).trans_lt hz

private theorem above_first {P : EdgeSet n → Prop} {π : Ordering n} {j : ℕ}
    (hm : Monotone P) (hf : arrives P π j) (m : ℕ) :
    P (reveal π m) ↔ j ≤ m :=
  ⟨fun h => le_of_not_gt fun hlt => hf.2 _ hlt h,fun h => hm (reveal_mono π h) hf.1⟩

theorem growing_limit (D : ℕ) (R : ℕ → ℕ) (I : ℕ → Finset ℕ) (l L : ℕ → ℕ → ℕ)
    (hp : UniformProfiles D R I l L) (v : ℕ → ℕ) (H : ∀ n, SimpleGraph (Fin (v n)))
    (hH : ∀ᶠ n in atTop, v n ≤ R n ∧ (∀ i, 2 ≤ deg (H n) i) ∧ Antitone (deg (H n)) ∧
      (∀ i, deg (H n) i ≤ D) ∧ demand (H n) D ∈ I n)
    (m : ℕ → ℕ) (z : ℝ)
    (hc : Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      hubs D (demand (H n) D) (reveal π (m n)))) atTop (𝓝 z)) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      occurs (H n) (reveal π (m n)))) atTop (𝓝 z) := by
  let F (n : ℕ) := familyHit (n := n) D (R n) (I n) (l n) (L n)
  let A (n : ℕ) (π : Ordering n) := hubs D (demand (H n) D) (reveal π (m n))
  let B (n : ℕ) (π : Ordering n) := occurs (H n) (reveal π (m n))
  have h0 : Tendsto (fun n => prob uniformOrder (fun π => ¬ F n π)) atTop (𝓝 0) := by
    simpa only [prob_not (uniform_sum _),F,sub_self] using (family_limit D R I l L hp).const_sub 1
  have he : ∀ᶠ n in atTop, ∀ π, F n π → (A n π ↔ B n π) := by
    filter_upwards [hH] with n hn
    intro π hπ
    obtain ⟨j,hf,_,hall⟩ := hπ _ hn.2.2.2.2
    obtain ⟨hg,_⟩ := hall _ hn.1 (H n) hn.2.1 hn.2.2.1 hn.2.2.2.1 rfl
    exact (above_first (hubs_mono _ _) hf _).trans (above_first (occurs_mono _) hg _).symm
  have lower := hc.sub h0
  have upper := hc.add h0
  rw [sub_zero] at lower
  rw [add_zero] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
  · filter_upwards [he] with n h
    exact sub_le_iff_le_add.mpr (prob_add uniform_nonneg fun π ha hb hf => hb ((h π hf).mp ha))
  · filter_upwards [he] with n h
    exact prob_add uniform_nonneg fun π hb ha hf => ha ((h π hf).mpr hb)

end

end CliqueSubdivisions
