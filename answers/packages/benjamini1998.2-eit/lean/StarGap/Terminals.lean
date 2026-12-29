module

public import StarGap.Square
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StarGap

variable {V B I C : Type}

theorem terminal_witness {A Z : V → Prop} {X : B → Finset V} (hX : crosses A Z X) :
    ∃ u, A u ∧ ∃ v, Z v ∧ ∀ R T : V → Prop, R u → T v → crosses R T X := by
  obtain ⟨v, hv, hr⟩ := (crosses_iff A Z X).mp hX
  have h0 : crosses A (· = v) X := meet_cross hr (reach_base rfl)
  obtain ⟨u, hu, hv'⟩ := (crosses_iff _ _ _).mp (crosses_comm.mp h0)
  refine ⟨u, hu, v, hv, fun R T hr' ht' => meet_cross (reach_base hr') ?_⟩
  intro W hW hT
  exact hv' W hW (fun z hz => by subst z; exact hT _ ht')

theorem one_port (R : Finset V) (r : ℝ) {u : V} (hu : u ∈ R) :
    (∑ S ∈ R.powerset, atom R r S * hit (u ∈ S)) = r := by
  simpa only [singleton_subset_iff, card_singleton, pow_one] using
    atomCylinder R {u} r (singleton_subset_iff.mpr hu)

theorem terminal_local (X : B → Finset V)
    (R : Finset V) (Z : Finset C) (f : C → V) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    r^2 * hit (crosses (· ∈ R) (· ∈ Z.image f) X) ≤
      ∑ S ∈ R.powerset, atom R r S *
        ∑ F ∈ Z.powerset, atom Z r F * hit (crosses (· ∈ S) (· ∈ F.image f) X) := by
  by_cases hc : crosses (· ∈ R) (· ∈ Z.image f) X
  · obtain ⟨u,hu,v,hv,hh⟩ := terminal_witness hc
    obtain ⟨e,he,hv'⟩ := mem_image.mp hv
    subst v
    rw [hit_true hc, mul_one]
    calc
      _ = (∑ S ∈ R.powerset, atom R r S * hit (u ∈ S)) *
          ∑ F ∈ Z.powerset, atom Z r F * hit (e ∈ F) := by
        rw [one_port R r hu, one_port Z r he, pow_two]
      _ ≤ _ := by
        rw [sum_mul]
        refine sum_le_sum fun S _ => ?_
        rw [mul_assoc, mul_sum]
        refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (atom_nonneg R S hr hr')
        intro F _
        rw [mul_left_comm]
        refine mul_le_mul_of_nonneg_left ?_ (atom_nonneg Z F hr hr')
        by_cases h : u ∈ S
        · rw [hit_true h, one_mul]
          exact hit_mono (fun he' => hh _ _ h (mem_image_of_mem f he'))
        · rw [hit_false h, zero_mul]
          exact hit_nonneg _
  · rw [hit_false hc, mul_zero]
    exact sum_nonneg fun S _ => mul_nonneg (atom_nonneg R S hr hr')
      (sum_nonneg fun F _ => mul_nonneg (atom_nonneg Z F hr hr') (hit_nonneg _))

/-- Endpoint sampling costs at most the two factors associated with a witness. See `eq:abelian`. -/
theorem restoreTerminals {V B C : Type} [Fintype B] (U : B → Finset V)
    (R : Finset V) (Z : Finset C) (f : C → V) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    r^2 * connectProb U (· ∈ R) (· ∈ Z.image f) r ≤ terminalProb U R Z f r := by
  simp only [terminalProb, connectProb, expectation, mul_sum]
  refine sum_le_sum fun X hX => ?_
  rw [mul_left_comm]
  have hnn (x) (S) (_ : S ∈ (U x).powerset) : 0 ≤ atom (U x) r S :=
    atom_nonneg _ _ hr hr'
  have hh := mul_le_mul_of_nonneg_left (terminal_local X R Z f r hr hr')
    (likelihood_nonneg hnn X hX)
  simpa only [mul_sum] using hh

theorem connect_nonneg [Fintype B] (U : B → Finset V)
    (A Z : V → Prop) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    0 ≤ connectProb U A Z r :=
  eventMass_nonneg _ _ _ (likelihood_nonneg fun _ _ _ => atom_nonneg _ _ hr hr')

variable {G : Type} [AddCommGroup G]

theorem degree_region (N Λ : Finset G) (x : Λ) : #(region N Λ x) = #N :=
  card_image_of_injective _ (add_right_injective x.val)

theorem square_candidate (N Λ : Finset G) (hsym : ∀ d ∈ N, -d ∈ N)
    (x : Λ) (a b c : G) (ha : a ∈ N) (hc : c ∈ N) (h0 : c ∉ ({a,b,-a} : Finset G)) :
    let y := x.val + c
    y ∈ region N Λ x ∧ y ≠ x.val + a ∧ y ≠ x.val + b ∧
    (y ∈ N ∨ y ∈ (exits N Λ).image Prod.fst ∨
      ∃ u, u ≠ x ∧ x.val + a ∈ region N Λ u ∧ y ∈ region N Λ u) := by
  simp only [mem_insert, mem_singleton, not_or] at h0
  let y := x.val + c
  let u := x.val + a + c
  have hy : y ∈ region N Λ x := mem_image_of_mem (x.val + ·) hc
  have hyw : y ≠ x.val + a := fun h => h0.1 (add_right_inj x.val |>.mp h)
  have hyz : y ≠ x.val + b := fun h => h0.2.1 (add_right_inj x.val |>.mp h)
  refine ⟨hy, hyw, hyz, ?_⟩
  have hux : u ≠ x.val := by
    intro hu
    have h : c + a = 0 := by
      apply (add_right_inj x.val).mp
      rw [add_zero, add_comm c a, ← add_assoc]
      exact hu
    exact h0.2.2 (add_eq_zero_iff_eq_neg.mp h)
  have hwu : u + -c = x.val + a := by simp [u]
  have hyu : u + -a = y := by
    simp [u, y, add_right_comm x.val a c]
  by_cases hu0 : u = 0
  · left
    change y ∈ N
    rw [← hyu, hu0, zero_add]
    exact hsym a ha
  by_cases hmem : u ∈ Λ
  · right; right
    exact ⟨⟨u,hmem⟩, fun h => hux (congrArg Subtype.val h),
      mem_image.mpr ⟨-c, hsym _ hc, hwu⟩, mem_image.mpr ⟨-a, hsym _ ha, hyu⟩⟩
  · right; left
    have hout : y - -a = u := sub_eq_iff_eq_add.mpr hyu.symm
    refine mem_image.mpr ⟨(y,-a), mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
    · exact mem_product.mpr ⟨mem_union_right _ (mem_biUnion.mpr ⟨x.val, x.property, hy⟩),
        hsym _ ha⟩
    · simpa only [hout] using And.intro hu0 hmem

theorem square_region (N Λ : Finset G)
    (hN : 4 ≤ #N) (hsym : ∀ d ∈ N, -d ∈ N) :
    squareCondition (region N Λ) (· ∈ N) (· ∈ (exits N Λ).image Prod.fst) := by
  intro x w hw z hz _
  obtain ⟨a, ha, hew⟩ := mem_image.mp hw
  obtain ⟨b, hb, hez⟩ := mem_image.mp hz
  subst w z
  have hsmall : #({a,b,-a} : Finset G) < #N := by
    have hpair := card_insert_le b ({-a} : Finset G)
    rw [card_singleton] at hpair
    have htriple := card_insert_le a ({b,-a} : Finset G)
    omega
  obtain ⟨c, hc, h0⟩ := exists_mem_notMem_of_card_lt_card hsmall
  exact ⟨_, square_candidate N Λ hsym x a b c ha hc h0⟩

theorem endpoint_estimate (N Λ : Finset G) (r E : ℝ) (hr : 0 < r) (hr' : r ≤ 1)
    (hl : 1 ≤ connectProb (region N Λ) (· ∈ N) (· ∈ (exits N Λ).image Prod.fst) r * E) :
    r^2 ≤ regionProb N Λ r * E := by
  have he : 0 ≤ E := by
    by_contra! h
    have hh := connect_nonneg (region N Λ) (· ∈ N)
      (· ∈ (exits N Λ).image Prod.fst) hr.le hr'
    exact (not_lt_of_ge hl) ((mul_nonpos_of_nonneg_of_nonpos hh h.le).trans_lt zero_lt_one)
  calc
    _ ≤ r^2 * (connectProb (region N Λ) (· ∈ N) (· ∈ (exits N Λ).image Prod.fst) r *
        E) := le_mul_of_one_le_right (sq_nonneg _) hl
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (restoreTerminals _ _ _ _ _ hr.le hr') he

/-- Signed connection estimate on arbitrary finite regions of an abelian double cover.
See `eq:abelian`. -/
theorem cayleyGap {G : Type} [AddCommGroup G] (N : Finset G)
    (hN : 4 ≤ #N) (hsym : ∀ d ∈ N, -d ∈ N) (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    ∃ r t : ℝ, 0 < r ∧ r < p ∧ p < t ∧ t < 1 ∧
      ∀ (Λ : Finset G), 0 ∉ Λ →
      ∀ {I C : Type} [Fintype I] (P : I → Λ → Finset G) (extra : I → Finset C) (a : I → ℝ),
      (∀ i, regionTrace N Λ (P i)) → ∑ i, a i = 1 →
      r^2 ≤ regionProb N Λ r * energy a t (contacts P extra) := by
  obtain ⟨r,t,hr,hrp,hpt,ht,hbound⟩ := squareGap #N p (by omega) hp hp'
  refine ⟨r,t,hr,hrp,hpt,ht,?_⟩
  intro Λ _ I C _ P extra a hP ha
  have hdeg (x : Λ) : 3 ≤ #(region N Λ x) ∧ #(region N Λ x) ≤ #N := by
    rw [degree_region]
    omega
  have hl := hbound (region N Λ) _ _ hdeg (square_region N Λ hN hsym) P extra a hP ha
  exact endpoint_estimate N Λ r _ hr (hrp.trans hp').le hl

theorem finite_geometric (n : ℕ) {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) :
    ∑ k ∈ range n, u^k ≤ 1 / (1-u) := by
  rw [le_div_iff₀ (sub_pos.mpr hu'), geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hu _)

theorem tail_energy [Fintype I] (a : I → ℝ) (count : I → I → ℕ)
    {θ K t : ℝ} (ha : ∀ i, 0 ≤ a i) (hθ : 0 < θ) (ht : θ < t) (hk : 0 < K)
    (hc : tailControl a count θ K) : energy a t count ≤ K * (1 / (1-θ/t)) := by
  let n := (∑ i, ∑ j, count i j) + 1
  have hm (i j) : count i j ∈ range n := by
    have hj := single_le_sum (s := univ) (f := count i) (fun _ _ => Nat.zero_le _)
      (mem_univ j)
    have hi := single_le_sum (s := univ) (f := fun x => ∑ k, count x k)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact mem_range.mpr (Nat.lt_succ_of_le (hj.trans hi))
  have htp := hθ.trans ht
  calc
    _ ≤ ∑ i, ∑ j, ∑ k ∈ range n, (a i * a j * hit (k ≤ count i j)) * (t⁻¹)^k := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      refine le_trans ?_ (single_le_sum (f := fun k =>
        a i * a j * hit (k ≤ count i j) * (t⁻¹)^k)
        (fun k _ => mul_nonneg (mul_nonneg (mul_nonneg (ha i) (ha j)) (hit_nonneg _))
          (by positivity)) (hm i j))
      rw [hit_true le_rfl, mul_one]
    _ = ∑ k ∈ range n, (∑ i, ∑ j, a i * a j * hit (k ≤ count i j)) * (t⁻¹)^k := by
      simp only [sum_mul]
      rw [sum_comm (s := range n)]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ k ∈ range n, (K * θ^k) * (t⁻¹)^k :=
      sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hc k) (by positivity)
    _ = K * (∑ k ∈ range n, (θ/t)^k) := by
      simp only [div_eq_mul_inv, mul_pow, mul_sum, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (finite_geometric _ (by positivity) ((div_lt_one htp).mpr ht)) hk.le

theorem region_tail (N : Finset G) {r t : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hsub : ∀ ε : ℝ, 0 < ε → ∃ Λ : Finset G, 0 ∉ Λ ∧ regionProb N Λ r < ε)
    (hbound : ∀ (Λ : Finset G), 0 ∉ Λ →
      ∀ {I C : Type} [Fintype I] (P : I → Λ → Finset G) (extra : I → Finset C) (a : I → ℝ),
      (∀ i, regionTrace N Λ (P i)) → ∑ i, a i = 1 →
      r^2 ≤ regionProb N Λ r * energy a t (contacts P extra)) :
      ∀ θ K : ℝ, 0 < θ → θ < t → 0 < K →
      ∃ Λ : Finset G, 0 ∉ Λ ∧
        ∀ {I C : Type} [Fintype I] (P : I → Λ → Finset G) (extra : I → Finset C)
        (a : I → ℝ), (∀ i, regionTrace N Λ (P i)) → (∀ i, 0 ≤ a i) → ∑ i, a i = 1 →
        ¬ tailControl a (contacts P extra) θ K := by
  intro θ K hθ hθt hK
  let M := K * (1 / (1-θ/t))
  have hm : 0 < M := by
    have hden := sub_pos.mpr ((div_lt_one (hθ.trans hθt)).mpr hθt)
    unfold M
    positivity
  obtain ⟨Λ,hΛ,hprob⟩ := hsub (r^2/M) (by positivity)
  refine ⟨Λ,hΛ,?_⟩
  intro I C _ P extra a hP ha ha' hc
  have hl := hbound Λ hΛ P extra a hP ha'
  have hnn := mul_nonneg (sq_nonneg r)
    (connect_nonneg (region N Λ) (· ∈ N) (· ∈ (exits N Λ).image Prod.fst) hr.le hr')
  have hu : 0 ≤ regionProb N Λ r :=
    hnn.trans (restoreTerminals _ _ _ _ _ hr.le hr')
  exact (not_lt_of_ge (hl.trans (mul_le_mul_of_nonneg_left
    (tail_energy a (contacts P extra) ha hθ hθt hK hc) hu))) ((lt_div_iff₀ hm).mp hprob)


/-- For any rate below t and common multiplier, a finite region obstructs every law.
No consistency between the laws on different regions is required. See `eq:abelian`. -/
theorem cayleyTailGap {G : Type} [AddCommGroup G] (N : Finset G)
    (hN : 4 ≤ #N) (hsym : ∀ d ∈ N, -d ∈ N) (p : ℝ) (hp : 0 < p) (hp' : p < 1)
    (hsub : ∀ r : ℝ, 0 < r → r < p → ∀ ε : ℝ, 0 < ε →
      ∃ Λ : Finset G, 0 ∉ Λ ∧ regionProb N Λ r < ε) :
    ∃ t : ℝ, p < t ∧ t < 1 ∧
      ∀ θ K : ℝ, 0 < θ → θ < t → 0 < K →
      ∃ Λ : Finset G, 0 ∉ Λ ∧
        ∀ {I C : Type} [Fintype I] (P : I → Λ → Finset G) (extra : I → Finset C)
        (a : I → ℝ), (∀ i, regionTrace N Λ (P i)) → (∀ i, 0 ≤ a i) → ∑ i, a i = 1 →
        ¬ tailControl a (contacts P extra) θ K := by
  obtain ⟨r,t,hr,hrp,hpt,ht,hbound⟩ := cayleyGap N hN hsym p hp hp'
  exact ⟨t,hpt,ht,region_tail N hr (hrp.trans hp').le (hsub r hr hrp) hbound⟩

end StarGap
