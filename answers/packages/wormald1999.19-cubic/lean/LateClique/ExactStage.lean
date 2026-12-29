module

public import LateClique.Cutoff

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

open Filter Topology

variable {V : Type} [Fintype V] {d b i M t : ℕ} {G : Graph V} {x y : ℝ}


/-- Even remaining deficit. -/
structure ExactStage (d i : ℕ) (G : Graph V) : Prop where
  valid : Valid d univ G
  index : deficit d univ G = 2*i

lemma ExactStage.next (h : ExactStage d (i+1) G) {v w : V}
    (hp : (v,w) ∈ options d univ G) : ExactStage d i (link G v w) := by
  refine ⟨h.valid.link hp,?_⟩
  have := h.index
  have := deficit_link h.valid.simple hp
  omega

lemma ExactStage.stage (s : ExactStage d i G) (hd : 1 ≤ d) (hi : 100*d^2 ≤ i) :
    Stage d i G := ⟨hd,hi,s.valid,by rw [s.index]; omega⟩

lemma start_exact (V : Type) [Fintype V] (he : Even (d * Fintype.card V))
    (ht : t+M = d * Fintype.card V / 2) :
    ExactStage d (M+t) (emptyGraph : Graph V) := by
  refine ⟨empty_valid _ _,?_⟩
  rw [deficit_empty,card_univ,Nat.add_comm M t,ht,Nat.two_mul_div_two_of_even he]

lemma ready_link (h : ready d G) {v w : V} (hp : (v,w) ∈ options d univ G) :
    ready d (link G v w) := by
  refine ⟨h.1.next,?_⟩
  intro a ha b hb he
  have hm : active d univ (link G v w) ⊆ active d univ G := active_le (fun _ _ => Or.inl)
  have hv := single_endpoint h.1 hp
  exact he.elim (h.2 a (hm ha) b (hm hb)) (fun hh =>
    hh.elim (fun he => hv (he.1 ▸ ha)) (fun he => hv (he.2 ▸ hb)))

lemma ready_options (s : ExactStage d (i+1) G) (h : ready d G) :
    (options d univ G).Nonempty := by
  have h2 : 1 < #(active d univ G) := by rw [active_singles h.1,s.index]; omega
  obtain ⟨v,hv,w,hw,hne⟩ := one_lt_card.mp h2
  exact ⟨(v,w),mem_options.mpr ⟨mem_active.mp hv,mem_active.mp hw,hne,h.2 v hv w hw⟩⟩

lemma ready_finish (s : ExactStage d i G) (h : ready d G) :
    run d (indicator (regular d)) i G = 1 := by
  induction i generalizing G with
  | zero =>
    have hp : prepared d univ G := ⟨s.valid,by rw [s.index]⟩
    simp [run,indicator,prepared_regular hp]
  | succ i ih =>
    have hn := ready_options s h
    rw [run,ite_eq_left hn]
    have he (p : V × V) (hp : p ∈ options d univ G) :
        run d (indicator (regular d)) i (link G p.1 p.2) = 1 :=
      ih (s.next hp) (ready_link h hp)
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul,mul_one,div_self]
    exact_mod_cast (card_pos.mpr hn).ne'

lemma track_exact_compare (s : ExactStage d (M+t) G) (hd : 1 ≤ d) (hm : 100*d^2 ≤ M)
    {f g : Graph V → ℝ → ℝ} (x : ℝ)
    (h : ∀ G, ExactStage d M G → ∀ y, f G y ≤ g G y) :
    track d f t G x ≤ track d g t G x := by
  induction t generalizing G x with
  | zero => exact h G s x
  | succ t ih =>
    have hs := s.stage hd (hm.trans (Nat.le_add_right _ _))
    rw [track,track,ite_eq_left hs.live,ite_eq_left hs.live]
    exact div_le_div_of_nonneg_right (sum_le_sum fun p hp => ih (s.next hp) _) hs.card_pos.le

lemma finish_bound (n : ℕ) (hd : 1 ≤ d) (hm : 100*d^2 ≤ M)
    (hi : M ≤ d*n/2) (he : Even (d*n)) :
    1 - run d (indicator (fun G => ¬ ready d G)) (d*n/2-M)
        (emptyGraph : Graph (Fin n)) ≤ finish n d := by
  have hs := start_exact (Fin n) (d:=d) (by simpa using he)
    (M:=M) (t:=d*n/2-M) (by rw [Fintype.card_fin]; omega)
  have h (G : Graph (Fin n)) (s : ExactStage d M G) (_ : ℝ) :
      1 ≤ run d (indicator (regular d)) M G + indicator (fun G => ¬ ready d G) G := by
    by_cases h : ready d G
    · rw [ready_finish s h]
      simp [indicator,h]
    rw [show indicator (fun G => ¬ ready d G) G = 1 by simp [indicator,h]]
    exact le_add_of_nonneg_left (prob_bounds _ _ _ _).1
  have hh := track_exact_compare hs hd hm 0 h
  rw [track_const,track_plus,track_run,track_run,← run_add,Nat.sub_add_cancel hi] at hh
  rw [finish,process,Fintype.card_fin]
  exact sub_le_iff_le_add.mpr hh

/-- A regular finish has probability tending to one for even total capacity. See `cor:saturation`. -/
theorem finishLaw (d : ℕ) (hd : 2 ≤ d) :
    Filter.Tendsto (fun n => finish n d) (evenOrders d) (nhds 1) := by
  have hh := ((cutoff_ready hd).mono_left (evenOrders_le d)).const_sub 1
  rw [sub_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds ?_ ?_
  · have hd' : 1 ≤ d := by omega
    filter_upwards [(cutoff_window.fit hd').filter_mono (evenOrders_le d),evenOrders_even d]
      with n hs he using finish_bound n hd' hs.1 hs.2 he
  exact .of_forall fun n => (prob_bounds _ _ _ _).2

end LateClique
