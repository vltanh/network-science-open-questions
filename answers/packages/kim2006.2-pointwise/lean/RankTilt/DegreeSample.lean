module

public import RankTilt.Series

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

namespace DegreeSample

private theorem second (z : ℝ) :
    HasSum (fun n : ℕ => (n:ℝ)^2 * coefficient 0 z n) (z * series 0 z) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [sum_range_one,Nat.cast_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,zero_mul,sub_zero]
  refine ((coeffSum 0 z).mul_left z).congr_fun fun i => ?_
  rw [coeff_next, Nat.cast_succ]
  field_simp

private theorem third (z : ℝ) :
    HasSum (fun n : ℕ => (n:ℝ)^3 * coefficient 0 z n)
      (z * (z * series 1 z + series 0 z)) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [sum_range_one,Nat.cast_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,zero_mul,sub_zero]
  refine (((coeff_moment 0 z).add (coeffSum 0 z)).mul_left z).congr_fun fun i => ?_
  rw [coeff_next, Nat.cast_succ]
  field_simp

private theorem fourth (z : ℝ) :
    HasSum (fun n : ℕ => (n:ℝ)^4 * coefficient 0 z n)
      (z * (z * series 0 z + 2*(z * series 1 z) + series 0 z)) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [sum_range_one,Nat.cast_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,zero_mul,sub_zero]
  refine ((((second z).add ((coeff_moment 0 z).mul_left 2)).add
    (coeffSum 0 z)).mul_left z).congr_fun fun i => ?_
  rw [coeff_next, Nat.cast_succ]
  field_simp
  ring

/-- A positive upper bound for the per-coordinate cost in the potential. -/
def budget (z : ℝ) := 1 + |3*z*(degreeMean z+1) - degreeMean z^2|

theorem budget_pos (z : ℝ) : 0 < budget z := by unfold budget; positivity

private theorem potential (z B x y c : ℝ) (hz : 0 < z) :
    HasSum (fun i : ℕ => coefficient 0 z i *
      (B - ((x+i-degreeMean z)^2 + (y+(i:ℝ)^2-z)^2 + (c+(i:ℝ)^3))))
      (series 0 z * (B - (3*z*(degreeMean z+1) - degreeMean z^2) - (x^2+y^2+c))) := by
  let b := degreeMean z
  have he : z * series 1 z = b * series 0 z :=
    (div_mul_cancel₀ _ (series_pos 0 hz.le).ne').symm
  have h := (((((coeffSum 0 z).mul_left (B-((x-b)^2+(y-z)^2+c))).sub
    ((coeff_moment 0 z).mul_left (2*(x-b)))).sub
      ((second z).mul_left (1+2*(y-z)))).sub (third z)).sub (fourth z)
  rw [he] at h
  convert h using 1
  · funext i
    unfold b
    ring
  unfold b
  ring

/-- Truncating the potential discards only nonpositive terms. -/
theorem truncated (z B x y c : ℝ) (hz : 0 < z) (hc : 0 ≤ c) :
    series 0 z * (B - budget z - (x^2+y^2+c)) ≤
      ∑ i ∈ range (⌈B⌉₊+1), coefficient 0 z i *
        (B - ((x+i-degreeMean z)^2 + (y+(i:ℝ)^2-z)^2 + (c+(i:ℝ)^3))) := by
  have h := (hasSum_nat_add_iff' (⌈B⌉₊+1)).mpr (potential z B x y c hz)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (series_pos 0 hz.le).le)
    (sub_nonpos.mp (h.nonpos ?_))
  · unfold budget
    linarith [le_abs_self (3*z*(degreeMean z+1) - degreeMean z^2)]
  intro i
  let n := i+(⌈B⌉₊+1)
  have hn : B ≤ (n:ℝ) := (Nat.le_ceil B).trans (Nat.cast_le.mpr (by unfold n; omega))
  have hp : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr (by unfold n; omega)
  have hh : (n:ℝ) ≤ (n:ℝ)^3 := by
    nlinarith [mul_nonneg (show 0 ≤ (n:ℝ) by positivity) (sq_nonneg ((n:ℝ)-1))]
  refine mul_nonpos_of_nonneg_of_nonpos (coeff_nonneg 0 hz.le n) ?_
  change B - ((x+n-degreeMean z)^2+(y+(n:ℝ)^2-z)^2+(c+(n:ℝ)^3)) ≤ 0
  linarith only [hh,hn,hc,sq_nonneg (x+n-degreeMean z),sq_nonneg (y+(n:ℝ)^2-z)]

variable {V : Type} [Fintype V] [LinearOrder V] {j : V → ℕ} {v : V} {z : ℝ}

theorem update_sum {A : Type} [AddCommMonoid A] (f : ℕ → A) (hf : f 0 = 0)
    (h : j v = 0) (i : ℕ) :
    ∑ u, f (Function.update j v i u) = (∑ u, f (j u)) + f i := by
  rw [← sum_erase_add _ _ (mem_univ v), ← sum_erase_add univ (fun u => f (j u)) (mem_univ v)]
  rw [Function.update_self,h,hf,add_zero]
  exact congrArg (· + f i) (sum_congr rfl fun u hu =>
    by rw [Function.update_of_ne (mem_erase.mp hu).1])

theorem update_total (h : j v = 0) (i : ℕ) :
    ∑ u, Function.update j v i u = (∑ u, j u) + i := update_sum id rfl h i

theorem update_mass (z : ℝ) (h : j v = 0) (i : ℕ) :
    degreeMass z (Function.update j v i) = degreeMass z j * coefficient 0 z i := by
  let f (a : ℕ) := (a.factorial:ℝ)
  have h₁ : ∏ u, f (Function.update j v i u) = (∏ u, f (j u))*f i := by
    rw [← prod_erase_mul _ _ (mem_univ v),← prod_erase_mul univ (fun u => f (j u)) (mem_univ v)]
    rw [Function.update_self,h,show f 0 = 1 by simp [f],mul_one]
    exact congrArg (· * f i) (prod_congr rfl fun u hu =>
      by rw [Function.update_of_ne (mem_erase.mp hu).1])
  unfold f at h₁
  rw [degreeMass,degreeMass,h₁,update_total h i,pow_add,coefficient,add_zero,mul_pow,
    div_mul_div_comm,sq (i.factorial:ℝ)]

theorem update_energy (z : ℝ) (d : ℕ) (h : j v = 0) (i : ℕ) :
    degreeEnergy z (d+1) (Function.update j v i) =
      (((∑ u, j u):ℝ) - d*degreeMean z+i-degreeMean z)^2 +
        ((∑ u, (j u:ℝ)^2) - d*z + (i:ℝ)^2-z)^2 + ((∑ u, (j u:ℝ)^3)+(i:ℝ)^3) := by
  rw [degreeEnergy,update_sum (fun n => (n:ℝ)) (by simp) h i,
    update_sum (fun n => (n:ℝ)^2) (by simp) h i,
    update_sum (fun n => (n:ℝ)^3) (by simp) h i]
  push_cast
  ring

omit [Fintype V] in
theorem update_injective {j k : V → ℕ} {i u : ℕ}
    (hj : j v = 0) (hk : k v = 0) (he : Function.update j v i = Function.update k v u) :
    j = k ∧ i = u := by
  constructor
  · funext w
    by_cases hw : w = v
    · simp [hw,hj,hk]
    simpa [Function.update_of_ne hw] using congrFun he w
  simpa using congrFun he v

omit [LinearOrder V] in
theorem mass_nonneg (hz : 0 < z) (j : V → ℕ) : 0 ≤ degreeMass z j := by
  unfold degreeMass
  positivity

private theorem append_bound (hz : 0 < z) (d : ℕ) (B : ℝ) (h : j v = 0) :
    series 0 z * (degreeMass z j * (B-budget z-degreeEnergy z d j)) ≤
      ∑ i ∈ range (⌈B⌉₊+1), degreeMass z (Function.update j v i) *
        (B - degreeEnergy z (d+1) (Function.update j v i)) := by
  have h₁ := truncated z B (((∑ u, j u):ℝ)-d*degreeMean z)
    ((∑ u, (j u:ℝ)^2)-d*z) (∑ u, (j u:ℝ)^3) hz (sum_nonneg fun _ _ => by positivity)
  simp only [update_mass z h, update_energy z d h, mul_assoc,← mul_sum]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h₁ (mass_nonneg hz j)

/-- A finite collection suffices for the lower first-moment estimate even though
the activity series has infinite support. -/
theorem tensor (hz : 0 < z) (S : Finset V) (B : ℝ) :
    ∃ J : Finset (V → ℕ), (∀ j ∈ J, ∀ v, v ∉ S → j v = 0) ∧
      series 0 z ^ S.card * (B-S.card*budget z) ≤
        ∑ j ∈ J, degreeMass z j * (B-degreeEnergy z S.card j) := by
  induction S using Finset.induction_on generalizing B with
  | empty =>
    refine ⟨{fun _ => 0},?_⟩
    simp [degreeMass,degreeEnergy]
  | @insert v S hv ih =>
    obtain ⟨J,hJ,hb⟩ := ih (B-budget z)
    let R := range (⌈B⌉₊+1)
    let f (a : (V → ℕ) × ℕ) := Function.update a.1 v a.2
    have h₀ (j) (hj : j ∈ J) : j v = 0 := hJ j hj v hv
    have hf : Set.InjOn f ↑(J ×ˢ R) := by
      intro a ha b hb he
      obtain ⟨h₁,h₂⟩ := update_injective (h₀ _ (mem_product.mp ha).1)
        (h₀ _ (mem_product.mp hb).1) he
      exact Prod.ext h₁ h₂
    refine ⟨(J ×ˢ R).image f,?_,?_⟩
    · intro j hj u hu
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
      simp only [mem_insert,not_or] at hu
      exact (Function.update_of_ne hu.1 _ _).trans (hJ _ (mem_product.mp ha).1 u hu.2)
    rw [card_insert_of_notMem hv,sum_image hf,sum_product, Nat.cast_succ,pow_succ]
    have h := mul_le_mul_of_nonneg_left hb (series_pos 0 hz.le).le
    rw [mul_sum] at h
    refine (le_of_eq ?_).trans (h.trans (sum_le_sum fun j hj =>
      append_bound hz S.card B (h₀ j hj)))
    ring

theorem select (hz : 0 < z) (S : Finset V) :
    ∃ J : Finset (V → ℕ), (∀ j ∈ J, (∀ v, v ∉ S → j v = 0) ∧
      degreeEnergy z S.card j ≤ 2*(S.card+1:ℝ)*budget z) ∧
      series 0 z ^ S.card ≤ 2 * ∑ j ∈ J, degreeMass z j := by
  let B := 2*(S.card+1:ℝ)*budget z
  have hbudget := budget_pos z
  have hB : 0 < B := by unfold B; positivity
  have hs := series_pos 0 hz.le
  obtain ⟨J,hJ,hb⟩ := tensor hz S B
  let A := J.filter (fun j => degreeEnergy z S.card j ≤ B)
  refine ⟨A, fun j hj => ⟨hJ j (mem_filter.mp hj).1, (mem_filter.mp hj).2⟩,?_⟩
  apply le_of_mul_le_mul_right _ hB
  calc
    _ ≤ 2*(series 0 z ^ S.card * (B-S.card*budget z)) := by
      have : 0 ≤ series 0 z ^ S.card * budget z := by positivity
      unfold B
      linarith
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left hb (by norm_num)).trans ?_
      unfold A
      rw [mul_assoc, sum_filter, sum_mul]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (by norm_num)
      split
      · have h₀ : 0 ≤ degreeEnergy z S.card j := by
          unfold degreeEnergy
          exact add_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)
        exact mul_le_mul_of_nonneg_left (sub_le_self _ h₀) (mass_nonneg hz j)
      rename_i he
      rw [zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (mass_nonneg hz j)
        (sub_nonpos.mpr (not_le.mp he).le)

def fixParity (v : V) (j : V → ℕ) := Function.update j v ((∑ u,j u)%2)

theorem even_fix (h : j v = 0) : Even (∑ u,fixParity v j u) := by
  unfold fixParity
  rw [update_total h, Nat.even_iff]
  omega

theorem mass_fix (hz : 0 < z) (h : j v = 0) :
    min 1 z * degreeMass z j ≤ degreeMass z (fixParity v j) := by
  unfold fixParity
  rw [update_mass z h, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg hz j)
  rcases Nat.mod_two_eq_zero_or_one (∑ u,j u) with he|he
  · simp [coefficient,he]
  simp [coefficient,he]

theorem energy_fix {d : ℕ} (h : j v = 0)
    (he : degreeEnergy z d j ≤ 2*(d+1:ℝ)*budget z) :
    degreeEnergy z (d+1) (fixParity v j) ≤
      (4*budget z + 4*degreeMean z^2 + 4*z^2 + 9)*(d+1:ℝ) := by
  let i : ℝ := ((∑ u,j u)%2:ℕ)
  have hi : i = 0 ∨ i = 1 := by unfold i; exact_mod_cast Nat.mod_two_eq_zero_or_one (∑ u,j u)
  have h₁ (a b : ℝ) : (a+i-b)^2 ≤ 2*a^2 + 4*b^2 + 4 := by
    have h₂ : (a+i-b)^2 ≤ 2*a^2+2*(i-b)^2 := by nlinarith [sq_nonneg (a-(i-b))]
    rcases hi with hi|hi <;> rw [hi] at h₂ ⊢ <;> nlinarith [sq_nonneg (b+1)]
  have h₃ : i^2=i := by rcases hi with hi|hi <;> rw [hi] <;> norm_num
  have h₄ : i^3 ≤ 1 := by rcases hi with hi|hi <;> rw [hi] <;> norm_num
  let x := ((∑ u, j u):ℝ)-d*degreeMean z
  let y := (∑ u, (j u:ℝ)^2)-d*z
  let w := ∑ u, (j u:ℝ)^3
  have hw : 0 ≤ w := sum_nonneg fun _ _ => by positivity
  unfold fixParity
  rw [update_energy z d h]
  change (x+i-degreeMean z)^2 + (y+i^2-z)^2 + (w+i^3) ≤ _
  change x^2 + y^2 + w ≤ _ at he
  rw [h₃]
  have h₅ : 0 ≤ (4*degreeMean z^2 + 4*z^2 + 9)*d := by positivity
  linarith only [h₁ x (degreeMean z),h₁ y z,h₄,he,h₅,hw]

end DegreeSample

open DegreeSample

/-- Positive mass of even profiles with simultaneous square-root errors and a bounded third moment. -/
theorem typicalProfiles (z : ℝ) (hz : 0 < z) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (V : Type) [Fintype V] [LinearOrder V] (D : Finset V) (d : ℕ),
        D.card = d → 1 ≤ d →
        ∃ T : Finset (V → ℕ),
          (∀ j ∈ T, (∀ v, v ∉ D → j v = 0) ∧ Even (∑ v,j v) ∧ degreeEnergy z d j ≤ C*d) ∧
          c*(series 0 z)^d ≤ ∑ j ∈ T, degreeMass z j := by
  let c := min 1 z / (2*series 0 z)
  let C := 4*budget z + 4*degreeMean z^2 + 4*z^2 + 9
  have hk := budget_pos z
  have hs := series_pos 0 hz.le
  have hu : 0 < min 1 z := lt_min (by norm_num) hz
  refine ⟨C,c,by unfold C; positivity,div_pos hu (by positivity),?_⟩
  intro V _ _ D d hc hd
  obtain ⟨v,hv⟩ := card_pos.mp (hc.symm ▸ hd)
  let S := D.erase v
  have he : d = S.card+1 := by
    unfold S
    rw [card_erase_of_mem hv,hc]
    omega
  obtain ⟨J,hJ,hb⟩ := select hz S
  have h₀ (j) (hj : j ∈ J) : j v = 0 := (hJ _ hj).1 v (notMem_erase _ _)
  have hinj : Set.InjOn (fixParity v) (↑J) := by
    intro i hi j hj h
    exact (update_injective (h₀ i hi) (h₀ j hj) h).1
  rw [he]
  refine ⟨J.image (fixParity v),?_,?_⟩
  · intro j hj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
    refine ⟨?_,even_fix (h₀ a ha),?_⟩
    · intro w hw
      have hw' : w ≠ v := fun e => hw (e ▸ hv)
      exact (Function.update_of_ne hw' _ _).trans
        ((hJ a ha).1 _ (fun h => hw (mem_of_mem_erase h)))
    rw [Nat.cast_succ]
    exact energy_fix (h₀ a ha) (hJ a ha).2
  rw [sum_image hinj]
  calc
    _ = min 1 z / 2 * series 0 z ^ S.card := by unfold c; rw [pow_succ]; field_simp
    _ ≤ min 1 z / 2 * (2 * ∑ j ∈ J, degreeMass z j) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = ∑ j ∈ J, min 1 z * degreeMass z j := by rw [← mul_sum]; ring
    _ ≤ _ := sum_le_sum fun j hj => mass_fix hz (h₀ j hj)

end RankTilt
