module

public import FiberBound.GrowthStep

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound.Growth

open MeasureTheory Filter

variable {G V : Type} [Group G] {R : V → V → Prop} {e : G ≃ V} {S : Finset G}

/-- Propagate the assignment along a word representing g. -/
def reaches (R : V → V → Prop) (e : G ≃ V) (g : G) : Prop :=
  ∀ A : State e, ∃ B : State e, A.value R ≤ B.value R ∧
    ∀ z x, B.late z (e x) → A.late z (e x) ∧ A.late z (e (x*g))

variable [Countable V]

lemma reaches_mul (he : cayley R e S) {g s : G} (hs : s ∈ S) (hg : reaches R e g) :
    reaches R e (g*s) := by
  intro A
  obtain ⟨B,hB,h⟩ := hg (A.step he s)
  refine ⟨B,(A.step_le he s hs).trans hB,fun z x hx => ?_⟩
  obtain ⟨ha,hb⟩ := h z x hx
  exact ⟨ha.1,by simpa [nextVertex,mul_assoc] using hb.2⟩

lemma reaches_all (he : cayley R e S) (g : G) : reaches R e g := by
  have hg : g ∈ Subgroup.closure (S : Set G) := by rw [he.2.2.1]; trivial
  refine Subgroup.closure_induction_right (p := fun x _ => reaches R e x) ?_ ?_ ?_ hg
  · exact fun A => ⟨A,le_rfl,fun _ _ h => ⟨h,by simpa using h⟩⟩
  · exact fun _ _ _ hs ih => reaches_mul he hs ih
  · exact fun _ _ _ hs ih => reaches_mul he (he.2.1 _ hs) ih

lemma reaches_finite (he : cayley R e S) (A : State e) (E : Finset G) :
    ∃ B : State e, A.value R ≤ B.value R ∧
      ∀ z x, B.late z (e x) → A.late z (e x) ∧ ∀ g ∈ E, A.late z (e (x*g)) := by
  induction E using Finset.induction_on with
  | empty => exact ⟨A,le_rfl,fun _ _ h => ⟨h,by simp⟩⟩
  | @insert g E _ ih =>
    obtain ⟨B,hB,h⟩ := ih
    obtain ⟨C,hC,h'⟩ := reaches_all he g B
    refine ⟨C,hB.trans hC,fun z x hx => ?_⟩
    obtain ⟨h₁,h₂⟩ := h' z x hx
    refine ⟨(h z x h₁).1,fun y hy => ?_⟩
    rcases mem_insert.mp hy with rfl|hy
    · exact (h _ _ h₂).1
    · exact (h _ _ h₁).2 y hy

lemma fill_estimate [Infinite V] (he : cayley R e S) (A : State e) (k : G)
    (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hq : ∀ z g, A.late z (e g) → 1-r ≤ z.1 (g*k))
    (b : ℝ) (hb : IsLUB (bondScores R e S) b) (n : ℕ) :
    A.value R ≤ b + 2*r^n := by
  let : Infinite G := e.infinite_iff.mpr inferInstance
  obtain ⟨E,hE⟩ := Infinite.exists_subset_card_eq G n
  obtain ⟨B,hB,h⟩ := reaches_finite he A E
  have hsub : {z | B.late z (e 1)} ⊆
      quiet (E.map (Equiv.mulRight k).toEmbedding) r ×ˢ (Set.univ : Set (G → ℝ)) := by
    intro z hz
    refine ⟨mem_quiet.mpr fun i hi => ?_,Set.mem_univ _⟩
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hi
    exact hq z x (by simpa using (h z 1 hz).2 x hx)
  have hmass := measureReal_mono (μ := prob G) hsub
  rw [prob,measureReal_prod_prod,quiet_prob _ _ hr hr',probReal_univ,mul_one,card_map,hE] at hmass
  have hscore : B.score R ≤ b := hb.1 ((completion _ _ _ he).1 (B.score_mem R))
  exact hB.trans (add_le_add hscore (mul_le_mul_of_nonneg_left hmass (by norm_num)))

/-- The remaining density can be made arbitrarily small by finitely many steps. -/
lemma fill [Infinite V] (he : cayley R e S) (A : State e) {K : Finset V} (hk : K.Nonempty)
    (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1)
    (hq : ∀ z v, A.late z v → z.1 ∈ quiet (centers e K v) r)
    (b : ℝ) (hb : IsLUB (bondScores R e S) b) :
    A.value R ≤ b := by
  obtain ⟨v,hv⟩ := hk
  have h (z : Draw G) (g : G) (hz : A.late z (e g)) : 1-r ≤ z.1 (g*(e.symm v)⁻¹) :=
    mem_quiet.mp (hq _ _ hz) _ (by simp [hv,mul_assoc])
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').const_mul (2:ℝ)
  have hu := ge_of_tendsto (ht.const_add b)
    (Eventually.of_forall (fill_estimate he A _ r hr hr'.le h b hb))
  simpa using hu

end FiberBound.Growth
