module

public import FiberBound.GrowthBonus
public import FiberBound.GrowthFill

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Growth

open Real Filter

variable {G V : Type} [Group G] {R : V → V → Prop} {e : G ≃ V} {S : Finset G}
variable {K F : Finset V} {a b : ℝ}

lemma closure_bound {f : ℝ → ℝ} {D : Set ℝ} (hc : ContinuousAt f a)
    (ha : a ∈ closure D) (h : ∀ t ∈ D, f t ≤ b) : f a ≤ b := by
  have : (nhdsWithin a D).NeBot := mem_closure_iff_nhdsWithin_neBot.mp ha
  exact le_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds)
    ((eventually_mem_set.mpr self_mem_nhdsWithin).mono h)

variable [Countable V] [Infinite V]

lemma finite_bound (he : cayley R e S) (hs : S.Nonempty) (hb : IsLUB (bondScores R e S) b)
    (hF : F.Nonempty) (hk : K.Nonempty) (u : ℝ) (hu : 0 < u) :
    curve S.card (meanCell (induced R) K) u + bonus R e F u ≤ b := by
  let r := exp (-u/K.card)
  have hn : 0 < (K.card:ℝ) := by exact_mod_cast card_pos.mpr hk
  have hr : r < 1 := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hu) hn)
  refine (add_le_add (initial_bound e hk he hs u hu.le) le_rfl).trans
    ((bonus_gain he hF hk u hu.le).trans ?_)
  exact fill he ((initial e hk r).patch he hF) hk r (exp_pos _).le hr (fun _ _ h => h.1) b hb

/-- A test set F yields a quantitative gain uniform in the first translating set. -/
lemma curve_bonus (he : cayley R e S) (hs : S.Nonempty) (ha : IsLUB (finiteScores R) a)
    (hb : IsLUB (bondScores R e S) b) (hF : F.Nonempty) (u : ℝ) (hu : 0 ≤ u) :
    curve S.card a u + bonus R e F u ≤ b := by
  have hd : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  have hn : 0 < 2*(S.card:ℝ)-a := by linarith [ha.2 he.score_le]
  obtain ⟨t,ht,_⟩ := he.positive_score hs
  refine closure_bound (f := fun x => curve S.card x u + bonus R e F u)
    ?_ (ha.mem_closure ⟨t,ht⟩) ?_
  · unfold curve
    fun_prop (disch := positivity)
  rintro _ ⟨K,hk,rfl⟩
  have h : u ∈ closure (Set.Ioi (0:ℝ)) := by rw [closure_Ioi]; exact hu
  refine closure_bound (f := fun v => curve S.card (meanCell (induced R) K) v + bonus R e F v)
    ?_ h (fun v hv => finite_bound he hs hb hF hk v hv)
  unfold curve bonus
  fun_prop

end Growth

open Growth

/-- Equation (4) `thm:partialPriority`.
Truncated priority assignments and growth into the unassigned vertices. -/
theorem partialPriority {G V : Type} [Group G] [Countable V] [Infinite V]
    (R : V → V → Prop) (e : G ≃ V) (S : Finset G) (he : cayley R e S) (hs : S.Nonempty)
    (a b : ℝ) (ha : IsLUB (finiteScores R) a) (hb : IsLUB (bondScores R e S) b)
    (u : ℝ) (hu : 0 ≤ u) :
    let L := S.card*a/(2*S.card-a)*(1 - Real.exp (-(2-a/S.card)*u)) + 2*Real.exp (-u)
    L ≤ b ∧ (2 < a → L < b) := by
  change curve S.card a u ≤ b ∧ (2 < a → curve S.card a u < b)
  constructor
  · exact (le_add_of_nonneg_right (bonus_nonneg R e {e 1} u)).trans
      (curve_bonus he hs ha hb (singleton_nonempty _) u hu)
  · intro h
    obtain ⟨_,⟨F,hF,rfl⟩,h',_⟩ := ha.exists_between h
    exact (lt_add_of_pos_right _ (bonus_pos e hF h' u)).trans_le
      (curve_bonus he hs ha hb hF u hu)

/-- Theorem D `thm:optimizedBound`.
The optimized lower bound and its equality criterion. -/
theorem optimizedBound {G V : Type} [Group G] [Countable V] [Infinite V]
    (R : V → V → Prop) (e : G ≃ V) (S : Finset G) (he : cayley R e S) (hs : S.Nonempty)
    (a b : ℝ) (ha : IsLUB (finiteScores R) a) (hb : IsLUB (bondScores R e S) b)
    (had : a < S.card) :
    let β := 1-a/S.card
    let L := S.card*a/(2*S.card-a) + 2*β/(1+β)*Real.exp (-Real.log (a/2) / β)
    2 ≤ b ∧ L ≤ b ∧ (L = b ↔ a = 2) := by
  intro β L
  have hba : b ≤ a := by
    apply hb.2
    intro c hc
    obtain ⟨d,hd,hcd⟩ := (completion R e S he).2 c hc
    exact hcd.trans (he.law_le ha.1 hd)
  have hb₂ : 2 ≤ b := by simpa using (partialPriority R e S he hs a b ha hb 0 le_rfl).1
  have ha₂ := hb₂.trans hba
  let u := Real.log (a/2) / β
  have hu : 0 ≤ u := (curve_maximum ha₂ had).1
  have hL : curve S.card a u = L := curve_optimum ha₂ had
  have h : curve S.card a u ≤ b ∧ (2 < a → curve S.card a u < b) :=
    partialPriority R e S he hs a b ha hb u hu
  refine ⟨hb₂,hL.symm.trans_le h.1,?_,?_⟩
  · exact fun heq => le_antisymm (le_of_not_gt fun ha' => (h.2 ha').ne (hL.trans heq)) ha₂
  · intro ha'
    have hu₀ : u = 0 := by simp [u,ha']
    rw [← hL,hu₀]
    simp only [curve,mul_zero,Real.exp_zero,sub_self,neg_zero,mul_one,zero_add]
    exact le_antisymm hb₂ (hba.trans_eq ha')

/-- Equation (13) `thm:bonusBound`.
The improvement from packing translates of an arbitrary finite witness. -/
theorem bonusBound {G V : Type} [Group G] [Countable V] [Infinite V]
    (R : V → V → Prop) (e : G ≃ V) (S : Finset G) (he : cayley R e S) (hs : S.Nonempty)
    (a b : ℝ) (ha : IsLUB (finiteScores R) a) (hb : IsLUB (bondScores R e S) b)
    (F : Finset V) (hF : F.Nonempty) (u : ℝ) (hu : 0 ≤ u) :
    let r := (∑ v ∈ F, induced R F v) / F.card
    let C := F.biUnion fun v =>
      F.map (e.symm.trans ((Equiv.inv G).trans (Equiv.mulLeft (e.symm v)))).toEmbedding
    S.card*a/(2*S.card-a)*(1 - Real.exp (-(2-a/S.card)*u)) + 2*Real.exp (-u) +
      max 0 (r-2)*(F.card*(Real.exp (-u*F.card)*(1/C.card))) ≤ b := by
  exact Growth.curve_bonus he hs ha hb hF u hu

end FiberBound
