module

public import EdgeOrders.PairSwitch

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

namespace Pairing

variable {V : Type} [LinearOrder V] [ft : Fintype V] {j : V → ℕ} {q : ℕ}

theorem destinations (π : Layout j q) (x : Slot q) (D : ℕ) (M : ℝ)
    (hd : ∀ v, j v ≤ D) (hb : M + 2*D*(D+1:ℝ) ≤ 2*q) :
    M ≤ ((univ.filter (allows π x)).card : ℝ) := by
  have hr (u : V) : (univ.filter (fun y => touch π u (label π y))).card ≤ D*(D+1) := by
    calc
      _ = ∑ v ∈ univ.filter (touch π u), j v := by
        rw [card_filter, sum_slot π (fun v => if touch π u v then 1 else 0), sum_filter]
        simp
      _ ≤ ∑ _ ∈ univ.filter (touch π u), D := sum_le_sum fun v _ => hd v
      _ ≤ _ := by
        simp only [sum_const, smul_eq_mul, mul_comm]
        have := (touch_card π u).trans (Nat.add_le_add_right (hd u) 1)
        exact Nat.mul_le_mul_left D this
  let a (y : Slot q) := touch π (label π (mate x)) (label π y)
  let b (y : Slot q) := touch π (label π x) (label π (mate y))
  have ha : (univ.filter a).card ≤ D*(D+1) := hr _
  have he : (univ.filter b).card ≤ D*(D+1) := by
    rw [card_filter, sum_mate (fun y => if touch π (label π x) (label π y) then 1 else 0),
      ← card_filter]
    exact hr _
  have hall : univ ⊆ univ.filter (allows π x) ∪ (univ.filter a ∪ univ.filter b) := by
    intro y hy
    by_cases hu : a y ∨ b y
    · exact mem_union_right _ (by simpa using hu)
    exact mem_union_left _ (mem_filter.mpr ⟨hy,not_or.mp hu⟩)
  have hg := (card_le_card hall).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add ha he)) _))
  rw [card_univ, card_slot] at hg
  have h' : 2*(q:ℝ) ≤ ((univ.filter (allows π x)).card:ℝ) + (D*(D+1:ℝ) + D*(D+1:ℝ)) :=
    by exact_mod_cast hg
  linarith

theorem reverse_count (π : Layout j q) :
    (∑ x, ∑ y, if touch π (label π (mate x)) (label π y) then (1:ℝ) else 0) ≤
      ∑ v, ((j v:ℝ)^2 + (j v:ℝ)^3) := by
  let f (u v : V) := if touch π u v then (j u:ℝ) * j v else 0
  let g (u v : V) := if touch π u v then (j u:ℝ)^2 else 0
  have h0 : (∑ x, ∑ y, if touch π (label π (mate x)) (label π y) then (1:ℝ) else 0) =
      ∑ u, ∑ v, f u v := by
    rw [sum_mate (fun x => ∑ y, if touch π (label π x) (label π y) then (1:ℝ) else 0),
      sum_slot π (fun u => ∑ y, if touch π u (label π y) then (1:ℝ) else 0)]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_slot π (fun v => if touch π u v then (1:ℝ) else 0), nsmul_eq_mul, mul_sum]
    simp [f]
  have h1 (u v : V) : 2*f u v ≤ g u v + g v u := by
    unfold f g
    rw [touch_symm π v u]
    split
    · nlinarith [sq_nonneg ((j u:ℝ)-j v)]
    norm_num
  have h2 (u : V) : ∑ v, g u v ≤ (j u:ℝ)^2 + (j u:ℝ)^3 := by
    unfold g
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have ht : ((univ.filter (touch π u)).card:ℝ) ≤ j u + 1 := by exact_mod_cast touch_card π u
    exact (mul_le_mul_of_nonneg_right ht (sq_nonneg (j u:ℝ))).trans_eq (by ring)
  have h := sum_le_sum (s := univ) fun u _ => sum_le_sum (s := univ) fun v _ => h1 u v
  simp only [← mul_sum, sum_add_distrib] at h
  rw [sum_comm (f := fun u v => g v u)] at h
  rw [h0]
  linarith only [h, sum_le_sum (s := univ) fun u _ => h2 u]

/-- Count allowable destinations on the source side, then discard the destination
restriction on the image side. -/
theorem switch_estimate (D : ℕ) (M : ℝ)
    (hd : ∀ v, j v ≤ D) (hb : M + 2*D*(D+1:ℝ) ≤ 2*q)
    (f : Layout j q → Slot q → ℝ) (g : Layout j q → Slot q → Slot q → ℝ)
    (hf : ∀ π x, 0 ≤ f π x) (hg : ∀ π x y, 0 ≤ g π x y)
    (hs : ∀ π x y, allows π x y → f π x ≤ g (switch π x y) x y) :
    M * (∑ π, ∑ x, f π x) ≤ ∑ π, ∑ x, ∑ y, g π x y := by
  have h (π : Layout j q) (x : Slot q) :
      M * f π x ≤ ∑ y, g (switch π x y) x y := by
    calc
      _ ≤ ((univ.filter (allows π x)).card:ℝ) * f π x :=
        mul_le_mul_of_nonneg_right (destinations π x D M hd hb) (hf π x)
      _ = ∑ _ ∈ univ.filter (allows π x), f π x := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ y ∈ univ.filter (allows π x), g (switch π x y) x y :=
        sum_le_sum fun y hy => hs π x y (mem_filter.mp hy).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => hg _ _ _)
  simp only [mul_sum]
  refine (sum_le_sum fun π _ => sum_le_sum fun x _ => h π x).trans_eq ?_
  rw [sum_comm, sum_comm (f := fun π x => ∑ y, g π x y)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm, sum_comm (f := fun π y => g π x y)]
  refine sum_congr rfl fun y _ => ?_
  have hi : Function.Involutive (fun π : Layout j q => switch π x y) :=
    fun π => switch_twice π x y
  exact Fintype.sum_bijective _ hi.bijective _ (fun π => g π x y) (fun _ => rfl)

def full (j : V → ℕ) (q : ℕ) : Finset (Layout j q) :=
  univ.filter fun π => (support π).card = q

/-- Total interaction of paired points on layouts with no defect. -/
theorem pair_weight (D : ℕ) (M : ℝ) (hj : ∑ v, j v = 2*q)
    (hd : ∀ v, j v ≤ D) (hm : 0 < M) (hb : M + 2*D*(D+1:ℝ) ≤ 2*q) :
    (∑ π ∈ full j q, ∑ e ∈ support π, ways (support π) e) ≤
      (full j q).card * ((∑ v, (j v:ℝ)^2)^2/(2*M)) := by
  let w (π : Layout j q) (x : Slot q) := (j (label π x):ℝ)
  let f (π : Layout j q) (x : Slot q) :=
    if (support π).card = q then w π x * w π (mate x) else 0
  let g (π : Layout j q) (x y : Slot q) :=
    if (support π).card = q then w π y * w π (mate x) else 0
  have hf (π x) : 0 ≤ f π x := by unfold f w; split <;> positivity
  have hg (π x y) : 0 ≤ g π x y := by unfold g w; split <;> positivity
  have h := switch_estimate D M hd hb f g hf hg (by
    intro π x y h
    unfold f
    split
    · rename_i he
      simp [g, keeps_full h he, w, mate_label h]
    exact hg _ _ _)
  let U := ∑ v, (j v:ℝ)^2
  have hw (π : Layout j q) : ∑ x, w π x = U := by
    unfold w U
    rw [sum_slot π (fun v => (j v:ℝ))]
    simp [sq]
  have hr : ∑ π, ∑ x, ∑ y, g π x y = (full j q).card * U^2 := by
    rw [← nsmul_eq_mul, ← sum_const, full, sum_filter]
    refine sum_congr rfl fun π _ => ?_
    by_cases he : (support π).card = q
    · simp only [g,he,ite_true,← sum_mul,hw,← mul_sum,sum_mate, sq]
    simp [g,he]
  have hl : 2 * (∑ π ∈ full j q, ∑ e ∈ support π, ways (support π) e) ≤ ∑ π, ∑ x, f π x := by
    rw [mul_sum, full, sum_filter]
    refine sum_le_sum fun π _ => ?_
    split
    · rename_i he
      simpa only [f, he, ite_true,w] using support_weight π he hj
    exact sum_nonneg fun _ _ => hf _ _
  rw [hr] at h
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left hl hm.le).trans h)

end Pairing

end EdgeOrders
