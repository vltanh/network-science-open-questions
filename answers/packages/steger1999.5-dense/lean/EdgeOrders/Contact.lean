module

public import EdgeOrders.Neighborhood

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

variable {V : Type} [LinearOrder V] {G B S T : Finset (V × V)}

/-- A site meets at most a quadratic number of other sites in positive terms. -/
theorem interactionSize (G : Finset (V × V)) (d : ℕ) (hr : regular G d) (e : V × V) :
    (interaction G e).card ≤ 2*d*(d+1) := by
  have hcard (v : V) := (closed_card G v).trans_eq (congrArg (· + 1) (hr v))
  refine (card_biUnion_le).trans ?_
  calc
    _ = (closed G e.1 ∪ closed G e.2).card * d := by
      change (∑ v ∈ _, degree G v) = _
      simp [show ∀ v, degree G v = d from hr]
    _ ≤ (d+1+(d+1))*d :=
      Nat.mul_le_mul_right _ ((card_union_le _ _).trans (Nat.add_le_add (hcard _) (hcard _)))
    _ = _ := by ring

theorem forbidden_symm (B : Finset (V × V)) (u v : V) :
    forbidden B u v = forbidden B v u := by
  unfold forbidden
  simp only [eq_comm (a := u) (b := v)]
  ring

theorem contact_symm (B : Finset (V × V)) (e f : V × V) :
    contact B e f = contact B f e := by
  unfold contact
  rw [forbidden_symm B e.1 f.1, forbidden_symm B e.1 f.2,
    forbidden_symm B e.2 f.1, forbidden_symm B e.2 f.2]
  ring

theorem forbidden_nonneg (B : Finset (V × V)) (u v : V) : 0 ≤ forbidden B u v := by
  unfold forbidden
  split_ifs <;> norm_num

theorem contact_nonneg (B : Finset (V × V)) (e f : V × V) : 0 ≤ contact B e f :=
  add_nonneg (add_nonneg (forbidden_nonneg _ _ _) (forbidden_nonneg _ _ _))
    (add_nonneg (forbidden_nonneg _ _ _) (forbidden_nonneg _ _ _))

theorem forbidden_le (hb : simple B) (u v : V) : forbidden B u v ≤ 1 := by
  by_cases h : u = v
  · subst v
    have hn : (u,u) ∉ B := fun hh => (lt_irrefl u) (hb _ hh)
    simp [forbidden, hn]
  by_cases h' : (u,v) ∈ B
  · have hn : (v,u) ∉ B := fun hh => (hb _ h').asymm (hb _ hh)
    simp [forbidden, h, h', hn]
  simp only [forbidden, ite_eq_right h, ite_eq_right h', add_zero, zero_add]
  split <;> norm_num

theorem forbidden_zero (h : B ⊆ G) {u v : V} (hn : v ∉ closed G u) :
    forbidden B u v = 0 := by
  have he : u ≠ v := by rintro rfl; exact hn (mem_insert_self _ _)
  have h₁ : (u,v) ∉ B := fun hh => hn (closed_left (h hh))
  have h₂ : (v,u) ∉ B := fun hh => hn (closed_right (h hh))
  simp [forbidden,he,h₁,h₂]

theorem contact_self (hg : simple G) {e : V × V} (he : e ∈ S) (hs : S ⊆ G) :
    contact (G \ S) e e = 2 := by
  have h := hg _ (hs he)
  have h₁ : (e.1,e.1) ∉ G := fun hh => (lt_irrefl e.1) (hg _ hh)
  have h₂ : (e.2,e.2) ∉ G := fun hh => (lt_irrefl e.2) (hg _ hh)
  have h₃ : (e.2,e.1) ∉ G := fun hh => h.asymm (hg _ hh)
  norm_num [contact, forbidden, h.ne, h.ne', h₁,h₂,h₃,he]

theorem contact_le (hg : simple G) (hb : B ⊆ G) (e : V × V) {f : V × V} (hf : f ∈ G) :
    contact B e f ≤ if f ∈ interaction G e then 4 else 0 := by
  split
  · have h := forbidden_le (hg.sub hb)
    unfold contact
    linarith [h e.1 f.1, h e.1 f.2, h e.2 f.1, h e.2 f.2]
  rename_i hn
  have h (x : V) (hx : x = f.1 ∨ x = f.2) : x ∉ closed G e.1 ∪ closed G e.2 :=
    fun hh => hn (mem_biUnion.mpr ⟨x, hh, mem_filter.mpr ⟨hf, hx.imp Eq.symm Eq.symm⟩⟩)
  have h₁ := notMem_union.mp (h f.1 (.inl rfl))
  have h₂ := notMem_union.mp (h f.2 (.inr rfl))
  simp [contact, forbidden_zero hb h₁.1, forbidden_zero hb h₁.2,
    forbidden_zero hb h₂.1, forbidden_zero hb h₂.2]

theorem contact_row (hg : simple G) (hb : B ⊆ G) (hs : S ⊆ G) (e : V × V) :
    ∑ f ∈ S, contact B e f ≤ 4 * ((interaction G e ∩ S).card : ℝ) := by
  refine (sum_le_sum (s := S) (fun f hf => contact_le hg hb e (hs hf))).trans ?_
  rw [← sum_filter, show S.filter (· ∈ interaction G e) = interaction G e ∩ S by
    ext; simp [and_comm], sum_const, nsmul_eq_mul, mul_comm]

variable [Fintype V]

theorem endpoint_sum (hs : simple S) (f : V → ℝ) :
    ∑ i ∈ S, (f i.1 + f i.2) = ∑ v, (degree S v : ℝ) * f v := by
  simpa only [sum_const, nsmul_eq_mul, degree] using
    (incidence_sum hs (fun v _ => f v)).symm

private theorem row_sum (B : Finset (V × V)) (hs : simple S) (i : V × V) :
    (∑ j ∈ S, contact B i j) =
      (∑ u, (degree S u : ℝ) * forbidden B i.1 u) +
      (∑ u, (degree S u : ℝ) * forbidden B i.2 u) := by
  unfold contact
  rw [sum_add_distrib, endpoint_sum hs (forbidden B i.1), endpoint_sum hs (forbidden B i.2)]

private theorem forbidden_sum (B S : Finset (V × V)) :
    (∑ v, (degree S v : ℝ) * ∑ u, (degree S u : ℝ) * forbidden B v u) =
    ∑ v, (degree S v : ℝ)^2 + 2 * ∑ g ∈ B, ways S g := by
  let f := fun i : V × V => if i ∈ B then ways S i else 0
  have h₁ : (∑ v, ∑ u, f (v,u)) = ∑ g ∈ B, ways S g := by
    rw [← Fintype.sum_prod_type]
    simp [f]
  have h₂ : (∑ v, ∑ u, f (u,v)) = ∑ g ∈ B, ways S g := by rw [sum_comm]; exact h₁
  have h (v u : V) :
      (degree S v : ℝ) * ((degree S u : ℝ) * forbidden B v u) =
      (if v = u then (degree S v : ℝ)^2 else 0) + f (v,u) + f (u,v) := by
    unfold forbidden f ways
    by_cases he : v = u
    · subst u
      simp only [ite_true]
      split_ifs <;> ring
    · rw [ite_eq_right he, ite_eq_right he]
      split_ifs <;> ring
  simp_rw [mul_sum, h, sum_add_distrib]
  rw [h₁,h₂]
  simp [two_mul, add_assoc, sum_add_distrib]

/-- The forbidden endpoint sum counts both orientations and each diagonal point. -/
theorem contactCount (B S : Finset (V × V)) (hs : simple S) :
    (∑ e ∈ S, ∑ f ∈ S, contact B e f) =
    2 * ((∑ v, (degree S v : ℝ) * ((degree S v : ℝ)-1) / 2) + ∑ g ∈ B, ways S g) +
      2 * S.card := by
  simp_rw [row_sum B hs]
  rw [endpoint_sum hs (fun v => ∑ u, (degree S u : ℝ) * forbidden B v u),
    forbidden_sum]
  have h : 2 * (∑ v, (degree S v : ℝ) * ((degree S v : ℝ)-1) / 2) =
      (∑ v, (degree S v : ℝ)^2) - 2 * S.card := by
    rw [mul_sum, ← degree_sum_real hs, ← sum_sub_distrib]
    refine sum_congr rfl (fun v _ => ?_)
    ring
  linarith

/-- A large forbidden count forces a high degree in the live interaction graph. -/
theorem interactionStar (G S : Finset (V × V)) (hg : simple G) (hs : S ⊆ G) :
    blocked G S ≤ 2 * ∑ e ∈ S, ((interaction G e ∩ S.erase e).card : ℝ) := by
  have h : (∑ e ∈ S, ∑ f ∈ S, contact (G \ S) e f) ≤
      ∑ e ∈ S, (4 * ((interaction G e ∩ S.erase e).card : ℝ) + 2) := by
    refine sum_le_sum (fun e he => ?_)
    rw [← sum_erase_add _ _ he, contact_self hg he hs]
    exact add_le_add_left (contact_row hg sdiff_subset ((erase_subset e S).trans hs) e) _
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, contactCount _ _ (hg.sub hs)] at h
  unfold blocked
  linarith

omit [Fintype V] in
private theorem square_diff (B S T : Finset (V × V)) :
    (∑ e ∈ S, ∑ f ∈ S, contact B e f) ≤
      (∑ e ∈ T, ∑ f ∈ T, contact B e f) +
        2 * ∑ e ∈ S \ T, ∑ f ∈ S, contact B e f := by
  have h₁ : (∑ e ∈ S ∩ T, ∑ f ∈ S ∩ T, contact B e f) ≤
      ∑ e ∈ T, ∑ f ∈ T, contact B e f := by
    calc
      _ ≤ ∑ e ∈ S ∩ T, ∑ f ∈ T, contact B e f :=
        sum_le_sum (fun e _ => sum_le_sum_of_subset_of_nonneg inter_subset_right
          (fun f _ _ => contact_nonneg _ _ _))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right
        (fun e _ _ => sum_nonneg fun _ _ => contact_nonneg _ _ _)
  have h₂ : (∑ e ∈ S ∩ T, ∑ f ∈ S \ T, contact B e f) ≤
      ∑ e ∈ S \ T, ∑ f ∈ S, contact B e f := by
    rw [sum_comm]
    refine sum_le_sum (fun e _ => ?_)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (show S ∩ T ⊆ S from inter_subset_left) (f := contact B e)
      (fun _ _ _ => contact_nonneg _ _ _))
    exact le_of_eq (sum_congr rfl (fun f _ => contact_symm B f e))
  have he : (∑ e ∈ S ∩ T, ∑ f ∈ S, contact B e f) =
      (∑ e ∈ S ∩ T, ∑ f ∈ S ∩ T, contact B e f) +
        ∑ e ∈ S ∩ T, ∑ f ∈ S \ T, contact B e f := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun e _ => (sum_inter_add_sum_sdiff S T _).symm)
  rw [← sum_inter_add_sum_sdiff S T (fun e => ∑ f ∈ S, contact B e f), he]
  linarith

omit [Fintype V] in
private theorem newBlockers (G S T : Finset (V × V)) :
    (∑ e ∈ G \ S, ways S e) ≤ (∑ e ∈ G \ T, ways S e) + ∑ e ∈ T \ S, ways S e := by
  rw [← sum_inter_add_sum_sdiff (G \ S) (G \ T)]
  refine add_le_add (sum_le_sum_of_subset_of_nonneg inter_subset_right
    (fun _ _ _ => ways_nonneg _ _)) ?_
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ways_nonneg _ _)
  intro e he
  obtain ⟨he,hn⟩ := mem_sdiff.mp he
  obtain ⟨hg,hs⟩ := mem_sdiff.mp he
  exact mem_sdiff.mpr ⟨by_contra fun h => hn (mem_sdiff.mpr ⟨hg,h⟩), hs⟩

/-- An increase of the forbidden count is paid for by new live sites and new blockers. -/
theorem interactionCost (G S T : Finset (V × V)) (hg : simple G) (hs : S ⊆ G)
    (ht : T ⊆ G) (hc : S.card = T.card) :
    blocked G S - blocked G T ≤
      4 * ∑ e ∈ S \ T, ((interaction G e ∩ S).card : ℝ) +
        ∑ e ∈ T \ S, ways S e := by
  have h := square_diff (G \ T) S T
  have hp := sum_le_sum (s := S \ T) (fun e _ => contact_row hg (B := G \ T) sdiff_subset hs e)
  rw [← mul_sum] at hp
  rw [contactCount _ _ (hg.sub hs), contactCount _ _ (hg.sub ht), hc] at h
  unfold blocked
  linarith [newBlockers G S T]

/-- Total and per-edge bounds on blocker charges. -/
theorem chargeBudget (G S : Finset (V × V)) (d : ℕ) (hr : regular G d) (hs : S ⊆ G) :
    (∑ e ∈ G \ S, ways S e) ≤ blocked G S ∧ ∀ e, ways S e ≤ (d : ℝ)^2 := by
  constructor
  · unfold blocked
    apply le_add_of_nonneg_left
    refine sum_nonneg (fun v _ => ?_)
    rcases Nat.eq_zero_or_pos (degree S v) with h | h
    · simp [h]
    · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (sub_nonneg.mpr (Nat.one_le_cast.mpr h))) (by norm_num)
  · intro e
    have h (v : V) : (degree S v:ℝ) ≤ d := Nat.cast_le.mpr ((degree_mono hs v).trans_eq (hr v))
    rw [ways, sq]
    exact mul_le_mul (h e.1) (h e.2) (by positivity) (by positivity)

end EdgeOrders
