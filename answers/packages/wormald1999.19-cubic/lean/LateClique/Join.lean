module

public import LateClique.Reservation

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique


variable {n d k : ℕ} {S : Finset (Fin n)} {G F : Graph (Fin n)}

/-- Disjoint union when the graph on S and the graph on its complement are ready. -/
def joinOn (G F : Graph (Fin n)) : Graph (Fin n) := fun x y => G x y ∨ F x y

lemma join_regular (hG : prepared d Sᶜ G) (hF : prepared d S F) :
    regular d (joinOn G F) := by
  intro v
  by_cases hv : v ∈ S
  · have he : neighbors (joinOn G F) v = neighbors F v := by
      ext w
      have h : ¬ G v w := fun h => (mem_compl.mp (hG.1.inside _ _ h)) hv
      simp [joinOn,h]
    exact (congrArg Finset.card he).trans ((prepared_iff hF.1).mp hF v hv)
  · have he : neighbors (joinOn G F) v = neighbors G v := by
      ext w
      have h : ¬ F v w := fun h => hv (hF.1.inside _ _ h)
      simp [joinOn,h]
    exact (congrArg Finset.card he).trans ((prepared_iff hG.1).mp hG v (mem_compl.mpr hv))

lemma join_prepared (hG : prepared d Sᶜ G) (hF : prepared d S F) :
    prepared d univ (joinOn G F) := by
  have hs : Simple (joinOn G F) := by
    constructor
    · intro x he
      exact he.elim (hG.1.simple.1 x) (hF.1.simple.1 x)
    · intro x y he
      exact he.imp (hG.1.simple.2 x y) (hF.1.simple.2 x y)
  have hr := join_regular hG hF
  have hv : Valid d univ (joinOn G F) := ⟨hs,fun x _ _ => mem_univ x,fun x => (hr x).le⟩
  exact (prepared_iff hv).mpr (fun x _ => hr x)

lemma join_separated (hG : prepared d Sᶜ G) (hF : prepared d S F) :
    separated (joinOn G F) S := by
  intro x hx y hy he
  exact he.elim (fun h => mem_compl.mp (hG.1.inside x y h) hx) (fun h => hy (hF.1.right h))

lemma active_reserved (hd : 1 ≤ d) (hG : prepared d Sᶜ G) : active d univ G = S := by
  have ha : active d univ G = (Sᶜ)ᶜ := by
    convert! prepared_active hG hd using 1
    congr!
  simpa using ha

lemma finish_reserved (hd : 1 ≤ d) (hs : #S = k) (hk : Even (d*k))
    (hG : prepared d Sᶜ G) (hF : prepared d S F)
    (E : Graph (Fin n) → Prop) (he : E (joinOn G F)) :
    pathCost (k+1) (d*k/2) ≤ run d (indicator E) (d*k/2) G := by
  have hr : deficit d univ G = deficit d Sᶜ G + d * #(Sᶜ)ᶜ := by
    convert! hG.1.deficit_univ using 1
    congr!
  rw [hG.2,compl_compl,hs,zero_add] at hr
  apply follow_target E (hG.1.widen (subset_univ _)) (join_prepared hG hF)
    (fun _ _ => Or.inl) he (Nat.succ_pos k)
  · rw [active_reserved hd hG, hs]
    omega
  · rw [hr,Nat.mul_div_cancel' hk.two_dvd]

lemma outside_horizon (hn : Even (d*n)) (hs : #S = k) (hk : Even (d*k)) :
    Even (d * #Sᶜ) ∧ d * #Sᶜ / 2 = d * n / 2 - d * k / 2 ∧ d * k / 2 ≤ d * n / 2 := by
  have h := congrArg (fun t => d*t) (card_compl_add_card S)
  rw [Fintype.card_fin,hs,mul_add] at h
  rw [even_iff_two_dvd] at hn hk ⊢
  omega

lemma event_lower (E : Graph (Fin n) → Prop) (hd : 1 ≤ d)
    (hn : Even (d*n)) (hk : Even (d*k)) (T : Finset (Finset (Fin n)))
    (ht : T.Nonempty) (hcard : ∀ S ∈ T, #S = k)
    (h : ∀ S ∈ T, ∀ G, prepared d Sᶜ G → ∃ F, prepared d S F ∧ E (joinOn G F)) :
    pathCost (k+1) (d*k/2) *
      (∑ S ∈ T, run d (indicator (prepared d Sᶜ)) (d * #Sᶜ / 2) emptyGraph) ≤ process d E := by
  let f (S : Finset (Fin n)) := indicator (prepared d Sᶜ)
  let v := d*n/2 - d*k/2
  obtain ⟨S,hs⟩ := ht
  have hstep := (outside_horizon hn (hcard S hs) hk).2.2
  have hsum :
      (∑ S ∈ T, run d (indicator (prepared d Sᶜ)) (d * #Sᶜ / 2) emptyGraph) =
        run d (fun J => ∑ S ∈ T, f S J) v emptyGraph := by
    rw [run_sum]
    exact sum_congr rfl fun S hs => by rw [(outside_horizon hn (hcard S hs) hk).2.1]
  rw [hsum,← run_scale,process,Fintype.card_fin]
  conv_rhs => rw [← Nat.sub_add_cancel hstep, run_add]
  apply run_mono
  intro G
  by_cases ha : ∃ S ∈ T, prepared d Sᶜ G
  · obtain ⟨S,hs,hG⟩ := ha
    obtain ⟨F,hF,he⟩ := h S hs G hG
    rw [sum_eq_single_of_mem S hs, show f S G = 1 by simp [f,indicator,hG],mul_one]
    · exact finish_reserved hd (hcard S hs) hk hG hF E he
    · intro W _ hw
      have hw' : ¬ prepared d Wᶜ G := fun H =>
        hw ((active_reserved hd H).symm.trans (active_reserved hd hG))
      simp [f,indicator,hw']
  · push Not at ha
    have he (S : Finset (Fin n)) (hs : S ∈ T) : f S G = 0 := by simp [f,indicator,ha S hs]
    rw [sum_eq_zero he,mul_zero]
    exact (prob_bounds _ _ _ _).1

/-- Reservation events at a common horizon add over distinct prescribed sets. -/
theorem family_lower (d k : ℕ) (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, Even (d*n) → Even (d*k) →
      ∀ T : Finset (Finset (Fin n)), T.Nonempty → (∀ S ∈ T, #S = k) →
      ∀ E : Graph (Fin n) → Prop,
      (∀ S ∈ T, ∀ G, prepared d Sᶜ G → ∃ F, prepared d S F ∧ E (joinOn G F)) →
      c * #T ≤ process d E * ((n:ℝ) * (log n)^(d-1))^k := by
  obtain ⟨b,hb,N,hN⟩ := reservation d k hd
  have hcost := pathCost_pos (Nat.succ_pos k) (d*k/2)
  refine ⟨pathCost (k+1) (d*k/2) * b,by positivity,max N ⌈exp 1⌉₊,?_⟩
  intro n hn he hk T ht hcard E h
  obtain ⟨hn',hn''⟩ := max_le_iff.mp hn
  have hlog : 0 ≤ log n := zero_le_one.trans (log_one hn'')
  have hl := event_lower E hd he hk T ht hcard h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hl (by positivity))
  rw [mul_assoc, mul_assoc, sum_mul]
  apply mul_le_mul_of_nonneg_left _ hcost.le
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro S hs
  exact hN n hn' Sᶜ (by rw [compl_compl,hcard S hs]) (outside_horizon he (hcard S hs) hk).1

/-- Lower bound for a prescribed regular subgraph and regular finish. See `cor:fixed`. -/
theorem fixedFinish (d k : ℕ) (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, Even (d*n) → ∀ S : Finset (Fin n), #S = k →
      Even (d*k) → ∀ F : Graph (Fin n), prepared d S F →
      c ≤ process d (fun G => regular d G ∧ ∀ x y, F x y → G x y) *
        ((n:ℝ) * (Real.log n)^(d-1))^k := by
  obtain ⟨c,hc,N,hN⟩ := family_lower d k hd
  refine ⟨c,hc,N,?_⟩
  intro n hn he S hs hk F hF
  have h := hN n hn he hk {S} (singleton_nonempty _)
    (by simpa using hs) (fun G => regular d G ∧ ∀ x y, F x y → G x y)
  simp only [mem_singleton,card_singleton,Nat.cast_one,mul_one] at h
  exact h (by
    rintro T rfl G hG
    exact ⟨F,hF,join_regular hG hF, fun _ _ => Or.inr⟩)

end LateClique
