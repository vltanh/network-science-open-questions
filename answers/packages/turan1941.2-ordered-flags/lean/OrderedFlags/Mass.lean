module

public import OrderedFlags.Variance

@[expose] public section

namespace OrderedFlags

open Finset
open Module
open scoped Classical
noncomputable section

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

def checks (S : Set (Flag F V)) (y : V) : Set V :=
  {z | ∃ e ∈ S, e.val.2 y = 1 ∧ e.val.1 = z}

def space (S : Set (Flag F V)) (y : V) := Submodule.span F (checks S y)

def height (S : Set (Flag F V)) (y : V) : ℕ := finrank F (space S y)

def Eligible (S : Set (Flag F V)) (e : Flag F V) := ∀ p ∈ S, ¬Arc p e

def Agrees (S : Set (Flag F V)) (y : V) (a : Dual F V) :=
  ∀ b ∈ checks S y, a b = 1

def Live (S : Set (Flag F V)) (y : V) := ∃ a, Agrees S y a

def Slice (S : Set (Flag F V)) (y b : V) :=
  b ∈ space S y ∧ ∃ a, Agrees S y a ∧ a b = 1

def weight (S : Set (Flag F V)) (D j : ℕ) (y : V) : ℕ :=
  if height S y ≤ j ∧ Live S y then 2 ^ (D - height S y) else 0

variable {S : Set (Flag F V)} {e : Flag F V} {y : V} {q D j : ℕ}

lemma checks_eligible (h : Eligible S e) :
    ∀ b ∈ checks S e.val.1, e.val.2 b = 1 := by
  rintro b ⟨p,hp,hb,rfl⟩
  exact Classical.byContradiction (fun hn => h p hp ⟨hb, hn⟩)

lemma checks_mono : checks S y ⊆ checks (insert e S) y := by
  rintro _ ⟨p,hp,h, rfl⟩
  exact ⟨p,Set.mem_insert_of_mem _ hp,h,rfl⟩

lemma space_mono : space S y ≤ space (insert e S) y :=
  Submodule.span_mono checks_mono

lemma agrees_mono {a : Dual F V} (h : Agrees (insert e S) y a) : Agrees S y a :=
  fun b hb => h b (checks_mono hb)

lemma wt_super {r : ℕ} (h : Eligible S e) (h1 : height S e.val.1 ≤ j) :
    1 ≤ weight S r j e.val.1 := by
  rw [weight,ite_eq_left ⟨h1,e.val.2,checks_eligible h⟩]
  exact Nat.two_pow_pos _

lemma weight_le : weight S D j y ≤ 2 ^ D := by
  unfold weight
  split
  · exact Nat.pow_le_pow_right (by decide) (by omega)
  · exact Nat.zero_le _

variable [FiniteDimensional F V]

lemma height_le (hD : finrank F V = D) (S : Set (Flag F V)) (y : V) :
    height S y ≤ D := (space S y).finrank_le.trans_eq hD

lemma height_mono : height S y ≤ height (insert e S) y :=
  Submodule.finrank_mono space_mono

lemma height_lt (h : e.val.2 y = 1) (hx : e.val.1 ∉ space S y) :
    height S y < height (insert e S) y := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge space_mono (fun hle => hx (hle (Submodule.subset_span ?_)))
  exact ⟨e,Set.mem_insert _ _,h,rfl⟩

lemma wt_mono : weight (insert e S) D j y ≤ weight S D j y := by
  have := height_mono (S := S) (y := y) (e := e)
  unfold weight
  split
  · rename_i hh
    obtain ⟨a,ha⟩ := hh.2
    rw [ite_eq_left ⟨this.trans hh.1,a,agrees_mono ha⟩]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · exact Nat.zero_le _

lemma wt_drop (hD : finrank F V = D) (h : e.val.2 y = 1) (hx : ¬Slice S y e.val.1) :
    2 * weight (insert e S) D j y ≤ weight S D j y := by
  unfold weight
  split
  · rename_i hh
    obtain ⟨a,ha⟩ := hh.2
    have hl := height_lt h (S := S) (fun he =>
      hx ⟨he,a,agrees_mono ha,ha _ ⟨e,Set.mem_insert _ _,h,rfl⟩⟩)
    have := height_le hD (insert e S) y
    rw [ite_eq_left ⟨hl.le.trans hh.1,a,agrees_mono ha⟩,← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · simp

variable [Fintype V]

def mass (S : Set (Flag F V)) (D j : ℕ) := ∑ y, weight S D j y

def used (S : Set (Flag F V)) (D j : ℕ) (b : V) : ℕ :=
  ∑ y, if Slice S y b then weight S D j y else 0

def popular (S : Set (Flag F V)) (q D j : ℕ) :=
  univ.filter (fun b => mass S D j ≤ 4 * q * used S D j b)

omit [FiniteDimensional F V] in
lemma mass_pos : 0 < mass S D j := by
  refine lt_of_lt_of_le ?_ (single_le_sum (f := weight S D j)
    (fun _ _ => Nat.zero_le _) (mem_univ (0 : V)))
  have hz : checks S 0 = ∅ := by ext; simp [checks]
  unfold weight height space
  have hl : Live S 0 := ⟨0,by simp [Agrees,hz]⟩
  rw [hz,Submodule.span_empty,finrank_bot,ite_eq_left ⟨Nat.zero_le _,hl⟩]
  positivity

lemma mass_mono : mass (insert e S) D j ≤ mass S D j :=
  sum_le_sum fun _ _ => wt_mono

lemma progress (hD : finrank F V = D) (e : Flag F V) :
    2 * mass (insert e S) D j + hit (weight S D j) e.val.2 ≤
      2 * mass S D j + used S D j e.val.1 := by
  unfold mass hit used
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro z _
  have := wt_mono (S := S) (j := j) (D := D) (y := z) (e := e)
  split_ifs with h hx
  · omega
  · have := wt_drop (j := j) hD h hx
    omega
  all_goals omega

variable [Fintype F]

omit [FiniteDimensional F V] in
lemma slice_le (hq : Fintype.card F = q) :
    q * #(univ.filter (Slice S y)) ≤ q ^ height S y := by
  let B := univ.filter (Slice S y)
  rcases B.eq_empty_or_nonempty with h|⟨w,hw⟩
  · change q * #B ≤ _
    simp [h]
  obtain ⟨hw',a,ha,haw⟩ := (mem_filter.mp hw).2
  have hx (b : ↥B) : a b.val = 1 := by
    obtain ⟨hb,c,hc,hcb⟩ := (mem_filter.mp b.property).2
    have hle : space S y ≤ LinearMap.ker (a - c) := by
      apply Submodule.span_le.mpr
      intro z hz
      rw [SetLike.mem_coe,LinearMap.mem_ker,LinearMap.sub_apply,
        ha _ hz,hc _ hz,sub_self]
    have := LinearMap.mem_ker.mp (hle hb)
    rw [LinearMap.sub_apply,sub_eq_zero,hcb] at this
    exact this
  let f (p : F × ↥B) : ↥(space S y) :=
    ⟨p.1 • w + p.2.val, (space S y).add_mem ((space S y).smul_mem _ hw')
      (mem_filter.mp p.2.property).2.1⟩
  have hin : Function.Injective f := by
    rintro ⟨c,b⟩ ⟨c',b'⟩ h
    have he : c • w + b.val = c' • w + b'.val := congrArg Subtype.val h
    have he' := congrArg a he
    simp only [map_add,map_smul,haw,hx,smul_eq_mul,mul_one,add_left_inj] at he'
    subst c'
    exact Prod.ext rfl (Subtype.ext (add_left_cancel he))
  have hcard := Fintype.card_le_of_injective _ hin
  rw [Fintype.card_prod,Fintype.card_coe,Module.card_eq_pow_finrank (K := F) (V := ↥(space S y)),
    hq] at hcard
  exact hcard

omit [FiniteDimensional F V] in
lemma total_used (hq : Fintype.card F = q) :
    q * (∑ b, used S D j b) ≤ q ^ j * mass S D j := by
  unfold used mass
  rw [sum_comm,mul_sum,mul_sum]
  apply sum_le_sum
  intro y _
  rw [← sum_filter,sum_const,smul_eq_mul,← mul_assoc]
  by_cases hy : height S y ≤ j
  · exact Nat.mul_le_mul_right _ ((slice_le hq).trans
      (Nat.pow_le_pow_right (hq ▸ Fintype.card_pos) hy))
  · simp [weight,hy]

omit [FiniteDimensional F V] in
lemma popular_le (hq : Fintype.card F = q) :
    #(popular S q D j) ≤ 4 * q ^ j := by
  apply Nat.le_of_mul_le_mul_right _ (mass_pos (S := S) (j := j) (D := D))
  calc
    _ = ∑ _ ∈ popular S q D j, mass S D j := by simp
    _ ≤ ∑ b ∈ popular S q D j, 4 * q * used S D j b := by
      exact sum_le_sum (fun b hb => (mem_filter.mp hb).2)
    _ ≤ ∑ b, 4 * q * used S D j b := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ ≤ _ := by
      rw [← mul_sum,mul_assoc,mul_assoc]
      exact Nat.mul_le_mul_left _ (total_used hq)

def Passes (S : Set (Flag F V)) (q D j : ℕ) (e : Flag F V) : Prop :=
  e.val.2 ∉ poor q (weight S D j) ∧ e.val.1 ∉ popular S q D j

omit [Fintype F] in
lemma mass_drop (hD : finrank F V = D)
    (h : mass S D j < 2 * q * hit (weight S D j) e.val.2)
    (h' : 4 * q * used S D j e.val.1 < mass S D j) :
    (8 * q + 1) * mass (insert e S) D j ≤ 8 * q * mass S D j := by
  have hp := progress (j := j) (S := S) hD e
  have hle := mass_mono (S := S) (e := e) (j := j) (D := D)
  nlinarith only [h,h',hle,Nat.mul_le_mul_left (4*q) hp]

lemma pass_drop (hD : finrank F V = D) (h : Passes S q D j e) :
    (8 * q + 1) * mass (insert e S) D j ≤ 8 * q * mass S D j := by
  apply mass_drop hD
  · exact lt_of_not_ge (fun hh => h.1 (mem_filter.mpr ⟨mem_univ _,hh⟩))
  · exact lt_of_not_ge (fun hh => h.2 (mem_filter.mpr ⟨mem_univ _,hh⟩))

end
end OrderedFlags
