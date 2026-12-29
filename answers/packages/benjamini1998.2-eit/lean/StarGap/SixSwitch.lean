module

public import StarGap.Marked

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StarGap

variable {V B : Type} {U : B → Finset V} {A Z : V → Prop} {r t : ℝ}

theorem pair_witness (U : B → Finset V) (A Z : V → Prop) (x : B) (X : B → Finset V)
    (F) (hF : F ∈ (U x).powerset) (hn : ¬ reconnect A Z X x ∅)
    (hp : reconnect A Z X x F) :
    ∃ e ∈ goodPairs (U x) (reconnect A Z X x), e ⊆ F := by
  obtain ⟨w,hw,z,hz,ha⟩ := anchors hn hp
  exact ⟨{w,z},mem_filter.mp (anchored_pair ha (mem_powerset.mp hF) hw hz)⟩

theorem sixAverage [Fintype B] (hr : 1/5-stepGap ≤ r) (hrt : t-r = 2*stepGap)
    (ht : 1/5 ≤ t) (ht' : t ≤ 51/100)
    (hs : severalSquares U A Z) (x : B) (hu : #(U x) = 6)
    (W W' : B → Finset V → ℝ) (h : Comparable U W r (patchRatio t))
    (he : ∀ y, y ≠ x → W' y = W y)
    (h0 : W x = atom (U x) r) (h1 : W' x = tilted (U x) t (fun _ => 1/250)) :
    expectation U W' (fun X => hit (crosses A Z X)) ≤
      expectation U W (fun X => hit (crosses A Z X)) := by
  have hh (w : B → Finset V → ℝ) (h' : ∀ y, y ≠ x → w y = W y) :
      expectation U w (fun X => hit (crosses A Z X)) =
      expectation U W (fun X => eventMass (U x).powerset (w x) (reconnect A Z X x)) :=
    resample x (h.normal x) h' _
  have hm : 0 ≤ expectation U W (fun X => pairCount (U x) (reconnect A Z X x)) := by
    refine sum_nonneg fun X hX => mul_nonneg (likelihood_nonneg h.nonneg X hX) ?_
    dsimp only [pairCount]
    split_ifs <;> positivity
  have hp := sixArithmetic r t hr hrt ht ht' _ _ hm (h.marked hs x)
  rw [hh _ he, hh W (fun _ _ => rfl), h0, h1, ← sub_nonpos]
  refine le_trans ?_ hp
  simp only [expectation,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_le_sum fun X hX => ?_
  have hi := pair_witness U A Z x X
  have hmon := reconnect_inc A Z X x
  have hlt : t < 1 := by linarith
  have hrt' : r ≤ t := by unfold stepGap at hrt; linarith
  have hprod := likelihood_nonneg h.nonneg X hX
  have hinc := pairIncrease _ _ hmon hi r t h.pos hrt' hlt
  have hdelta := sixDelta _ _ hu hmon hi t (1/250) (by linarith) hlt (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left hinc hprod, mul_le_mul_of_nonneg_left hdelta hprod]

def switchWeight (U : B → Finset V) (r t : ℝ) (L : Finset B) (x : B) : Finset V → ℝ :=
  if x ∈ L then tilted (U x) t (fun _ => 1/250) else atom (U x) r

theorem switchComparable (hr : 0 < r) (hrt : r ≤ t) (ht : t ≤ 51/100)
    (hu : ∀ x, #(U x) = 6) (L : Finset B) :
    Comparable U (switchWeight U r t L) r (patchRatio t) := by
  obtain ⟨h1,h2,h3,_⟩ := ratioBounds t
  refine ⟨hr,by linarith,h1,h2,?_,?_⟩
  · intro x
    unfold switchWeight
    split_ifs
    · exact tilted_normal _ _ _
    · exact atom_normal _ _
  intro x
  by_cases hx : x ∈ L
  · refine ⟨t,upperRatio t,hrt,by linarith,by linarith,fun S hS => ?_⟩
    rw [switchWeight,ite_eq_left hx]
    exact (six_ratio _ (hu x) _ (hr.trans_le hrt) ht _ hS).2
  · refine ⟨r,1,le_rfl,by linarith,by norm_num,fun S hS => ?_⟩
    rw [switchWeight,ite_eq_right hx,mul_one,one_mul]
    exact ⟨mul_le_of_le_one_left (atom_nonneg _ _ hr.le (by linarith)) h2,le_rfl⟩

theorem sixGlobal [Fintype B] (hr : 1/5-stepGap ≤ r) (hrt : t-r = 2*stepGap)
    (ht : 1/5 ≤ t) (ht' : t ≤ 51/100)
    (hu : ∀ x, #(U x) = 6) (hs : severalSquares U A Z) :
    expectation U (fun x => tilted (U x) t (fun _ => 1/250)) (fun X => hit (crosses A Z X)) ≤
      connectProb U A Z r := by
  have hr0 : 0 < r := by unfold stepGap at hr; linarith
  have hrt' : r ≤ t := by unfold stepGap at hrt; linarith
  have bound (L : Finset B) :
      expectation U (switchWeight U r t L) (fun X => hit (crosses A Z X)) ≤
        connectProb U A Z r := by
    induction L using Finset.induction_on with
    | empty =>
      have he : switchWeight U r t ∅ = fun x => atom (U x) r := by
        funext x
        simp [switchWeight]
      rw [he,connectProb]
    | @insert x L hx ih =>
      refine le_trans (sixAverage hr hrt ht ht' hs x (hu x) _ _
        (switchComparable hr0 hrt' ht' hu L) ?_ ?_ ?_) ih
      · intro y hy
        simp [switchWeight,hy]
      · simp [switchWeight,hx]
      · simp [switchWeight]
  have he : switchWeight U r t univ = fun x => tilted (U x) t (fun _ => 1/250) := by
    funext x
    simp [switchWeight]
  rw [← he]
  exact bound univ

/-- Numerical switch on six-port systems with at least three eligible squares. See `sec:three`. -/
theorem sixSwitch (p : ℝ) (hp : 1/5 ≤ p) (hp' : p ≤ 1/2) :
    sixBound (p-stepGap) (p+stepGap) := by
  intro V B I C _ _ U A Z hu hs P extra a hP ha
  let r := p-stepGap
  let t := p+stepGap
  have hr : 1/5-stepGap ≤ r := by unfold r; linarith
  have hrt : t-r = 2*stepGap := by unfold t r; ring
  have ht0 : 0 < t := by unfold t stepGap; linarith
  have ht : 1/5 ≤ t := by unfold t stepGap; linarith
  have ht' : t ≤ 51/100 := by unfold t stepGap; linarith
  have hw (x : B) (S : Finset V) (hS : S ∈ (U x).powerset) :
      0 ≤ tilted (U x) t (fun _ => 1/250) S := by
    obtain ⟨h1,_,h3,_⟩ := ratioBounds t
    refine le_trans ?_ (six_ratio _ (hu x) _ ht0 ht' S hS).2.1
    exact mul_nonneg (mul_nonneg h1.le (by linarith)) (atom_nonneg _ _ ht0.le (by linarith))
  have hlow := product_energy U A Z (fun _ _ => 1/250) t ht0 (by linarith) hw
    (fun x S hS => (six_ratio _ (hu x) _ ht0 ht' S hS).1)
    (fun x => by rw [hu]; norm_num) P extra a hP ha
  have hnonneg : 0 ≤ energy a t (contacts P extra) := by
    by_contra! h
    have hh := eventMass_nonneg (states U) _ (crosses A Z) (likelihood_nonneg hw)
    exact (not_lt_of_ge hlow) ((mul_nonpos_of_nonneg_of_nonpos hh h.le).trans_lt zero_lt_one)
  exact hlow.trans (mul_le_mul_of_nonneg_right (sixGlobal hr hrt ht ht' hu hs) hnonneg)

end StarGap
