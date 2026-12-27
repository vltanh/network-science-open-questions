module

public import DimerLimit.Propagation
public import Mathlib.Tactic.NormNum

@[expose] public section

open Finset

namespace DimerLimit

variable {V : Type*} [DecidableEq V] {G M N : Edges V} {S : Finset V} {b : Finset V → ℝ}
    {u v z : V} {e : Finset V} {T K : ℝ}
variable {B : ℝ} {R : ℕ}

theorem no_heavy (g : Pairs G) (hb : ∀ e ∈ G, 0 ≤ b e)
    (hT : 1 ≤ T) (deg : ∀ v : V, (#(incident G v) : ℝ) + 1 ≤ T)
    (mon : ∀ u, 1 ≤ T * vacancy G b u)
    (odd : ∀ S : Finset V, 2 ≤ #S → #S % 2 = 1 →
      T + 1 ≤ T * ((#S : ℝ) - 2 * (∑ e ∈ inside G S, marginal G b e)))
    (rad : 2 * T ≤ R) (hB : 1 ≤ B) (sub : M ⊆ G)
    (low : ∀ e ∈ G, e ∉ M → b e ≤ B)
    (high : ∀ e ∈ M, 16*T^5*(R:ℝ)^4*B ≤ b e) : M = ∅ := by
  have pt : 0 < T := by linarith
  have pb : 0 < B := by linarith
  have pr : 0 < (R : ℝ) := by linarith
  have r : 2 ≤ R := by
    have le : (2:ℝ) ≤ (R:ℝ) := by linarith
    exact_mod_cast le
  let W := 16*T^2*(R:ℝ)^3*(T*B)
  have pw : 0 < W := by unfold W; positivity
  by_contra n
  obtain ⟨e,he⟩ := ne_empty_iff_nonempty.mp n
  obtain ⟨S,size,sm,alt,reach⟩ := grow_set he (g _ (sub he)) r
  have small : (#S:ℝ) ≤ R := by exact_mod_cast sm
  have rare (u) (hu : u ∈ S) (v) (hv : v ∈ S) (ne : u ≠ v) :
      joint G b u v ≤ 1 / W := by
    have path := propagate g hb hT (by positivity) mon sub high (reach u hu v hv) ne
    have m : vacancy G b v ≤ 1 := prob_le_one hb _
    have l := (mul_le_of_le_one_right
      (show 0 ≤ (#S:ℝ)*T^2 by positivity) m).trans
        (mul_le_mul_of_nonneg_right small (sq_nonneg T))
    rw [le_div_iff₀ pw]
    apply le_of_mul_le_mul_left _ (show 0 < (R:ℝ)*T^2 by positivity)
    unfold W
    linarith only [path,l]
  have ext := one_le_mul_of_one_le_of_one_le hT hB
  rcases alt with eq|closed
  · have l : T * (#S : ℝ)^2 < W := by
      rw [eq]
      have j : 1 < 16*T*(R:ℝ)*(T*B) :=
        one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le (by linarith) (by linarith)) ext
      calc
        _ < T * (R:ℝ)^2 * (16*T*(R:ℝ)*(T*B)) :=
          lt_mul_of_one_lt_right (by positivity) j
        _ = W := by unfold W; ring
    refine large_set_pair hb hT mon (by rw [eq]; exact rad) l ?_
    intro u hu v hv ne
    rw [mul_comm]
    exact (le_div_iff₀ pw).mp (rare u hu v hv ne)
  · refine Gap.no_gap g hb hT mon (odd S size) size small ext
      (show 0 ≤ 1/W by positivity) ?_ ?_ rare
    · exact (mul_one_div W W).le.trans (div_self pw.ne').le
    intro u hu
    calc
      _ ≤ ∑ _ ∈ Gap.crossing G S u, B := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨ig,ui,out⟩ := Gap.mem_crossing.mp hi
        exact low i ig (fun j => out (closed i j u ui hu))
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ pb.le
        have l : #(Gap.crossing G S u) ≤ #(incident G u) := card_le_card (filter_subset _ _)
        exact (Nat.cast_le.mpr l).trans (by linarith [deg u])

omit [DecidableEq V] in
theorem level_bound {L : Finset ℝ} {Q : ℝ} (q : 1 ≤ Q)
    (nogap : ∀ B : ℝ, 1 ≤ B → ∀ y ∈ L, B < y → ∃ z ∈ L, B < z ∧ z < Q * B)
    {m : ℕ} (size : #L ≤ m) : ∀ y ∈ L, y ≤ Q^m := by
  classical
  have aux (a : ℕ) (B : ℝ) (p : 1 ≤ B) (remaining : #{y ∈ L | B < y} ≤ a) :
      ∀ y ∈ L, y ≤ Q^a * B := by
    induction a generalizing B with
    | zero =>
      intro y hy
      have no : y ≤ B := by
        by_contra! fail
        exact (card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,fail⟩⟩).not_ge remaining
      simpa using no
    | succ a ih =>
      intro y hy
      have bq := le_mul_of_one_le_left (zero_le_one.trans p) q
      by_cases big : B < y
      · obtain ⟨z,hz,r,l⟩ := nogap B p y hy big
        have lt : L.filter (Q * B < ·) ⊂ L.filter (B < ·) := by
          refine ⟨fun x h => mem_filter.mpr ⟨(mem_filter.mp h).1,
            lt_of_le_of_lt bq (mem_filter.mp h).2⟩,?_⟩
          intro sub
          exact l.not_ge (mem_filter.mp (sub (mem_filter.mpr ⟨hz,r⟩))).2.le
        have drop := card_lt_card lt
        rw [pow_succ,mul_assoc]
        exact ih _ (p.trans bq) (by omega) _ hy
      exact (le_of_not_gt big).trans (le_mul_of_one_le_left (zero_le_one.trans p) (one_le_pow₀ q))
  simpa using aux m 1 le_rfl ((card_filter_le _ _).trans size)

/-- A finite inverse estimate for the matching model with few distinct
activities. The monomer, degree and odd-set margins use a common scale. -/
theorem dyadic_activities (g : Pairs G) (hb : ∀ e ∈ G, 0 ≤ b e)
    (a : ℕ) (deg : ∀ v : V, (#(incident G v) : ℝ) + 1 ≤ (2:ℝ)^a)
    (mon : ∀ u, 1 ≤ (2:ℝ)^a * vacancy G b u)
    (odd : ∀ S : Finset V, 2 ≤ #S → #S % 2 = 1 →
      (2:ℝ)^a + 1 ≤ (2:ℝ)^a * ((#S : ℝ) -
        2 * (∑ e ∈ inside G S, marginal G b e)))
    {m : ℕ} {L : Finset ℝ} (size : #L ≤ m)
    (levels : ∀ x : ℝ, x ∈ L ↔ ∃ e ∈ G, b e = x) :
    ∀ e ∈ G, b e ≤ (2:ℝ)^((9*a + 8)*m : ℕ) := by
  let T := (2 : ℝ)^a
  have p : 1 ≤ T := one_le_pow₀ (by norm_num)
  have two : (↑(2^(a+1) : ℕ) : ℝ) = 2*T := by
    norm_cast
    simp [T,pow_succ,mul_comm]
  let Q := 16*T^5*(↑(2^(a+1) : ℕ) : ℝ)^4
  have eq : Q = (2:ℝ)^(9*a + 8) := by
    unfold Q
    rw [two,pow_add,pow_mul',show T = (2:ℝ)^a from rfl]
    ring
  have unit : 1 ≤ Q := by rw [eq]; exact one_le_pow₀ (by norm_num)
  intro e he
  rw [pow_mul,← eq]
  refine level_bound unit ?_ size _ ((levels _).mpr ⟨e,he,rfl⟩)
  intro B hB y hy yB
  obtain ⟨f,hf,rfl⟩ := (levels _).mp hy
  by_contra! fail
  let H := G.filter (fun i => B < b i)
  have heavy (t : Finset V) (h : t ∈ H) : Q*B ≤ b t := by
    obtain ⟨ht,r⟩ := mem_filter.mp h
    exact fail _ ((levels _).mpr ⟨t,ht,rfl⟩) r
  have empty := no_heavy g hb p deg mon odd two.ge hB
    (filter_subset _ _) (fun _ h n => le_of_not_gt fun s => n (mem_filter.mpr ⟨h,s⟩)) heavy
  have yes : f ∈ H := mem_filter.mpr ⟨hf,yB⟩
  exact notMem_empty f (empty ▸ yes)

end DimerLimit
