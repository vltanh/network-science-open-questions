module

public import DimerLimit.Mode

@[expose] public section

open Finset

namespace DimerLimit

open Real

variable {V : Type*} {G M N : Edges V} {S e : Finset V}
    {x y z w b : Finset V → ℝ} {L : ℝ} {F H : Finset (Edges V)}
variable {a k : ℕ} {I : Type*} {c : Finset V → I} {B K r μ : ℝ}

variable [DecidableEq V] [Fintype I] {j : ℕ} {α : ℝ}

omit [DecidableEq V] in
theorem loss_support (G : Edges V) (b : Finset V → ℝ) (r μ α : ℝ) :
    loss G b r μ + (α-μ)*(weightSum G (profile (ensemble G) (tilt b μ)) - r)
      ≤ loss G b r α := by
  have s := dual_min G (tilt b μ) (tilt b α)
  rw [cost,cost,prod_tilt,prod_tilt] at s
  unfold loss grand
  linarith

theorem restrict_loss (g : Pairs G) (d : Degree G a) (o : OrbitClasses G c)
    (q : Movable G c K) (f : ConstantOn G c b) (h : Box G b B) (pb : 0 ≤ B)
    (target : majorized G c z) (rZ : weightSum G z = r)
    (m : L = (B + limitPrice a k (Fintype.card I)) * K) (pl : 0 ≤ L) (α : ℝ) :
    ∃ μ : ℝ, |μ| ≤ L ∧ loss G b r μ ≤ loss G b r α +
      (#G : ℝ) * errorTerm a k (Fintype.card I) := by
  let u (μ : ℝ) := weightSum G (profile (ensemble G) (tilt b μ)) - r
  let E := (#G : ℝ) * errorTerm a k (Fintype.card I)
  have ne : 0 ≤ E := mul_nonneg (by positivity) (error_pos _ _ _).le
  have move (μ : ℝ) : loss G b r μ ≤ loss G b r α + E + L * |u μ| + μ * u μ := by
    have s := moved_estimate g d o q h pb (Subset.refl _) (exists_match G)
      rfl (profile_constant o (f.tilt μ)) target rZ k α
    rw [m,mul_assoc]
    exact s
  have supp (μ : ℝ) : loss G b r μ + (α-μ)*u μ ≤ loss G b r α :=
    loss_support G b r μ α
  rcases lt_or_ge L α with above|below
  · refine ⟨L, (abs_of_nonneg pl).le, ?_⟩
    rcases le_total (u L) 0 with low|high
    · have s := move L
      rw [abs_of_nonpos low] at s
      change _ ≤ _ + E
      linarith
    · exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr above.le) high)).trans
        ((supp L).trans (le_add_of_nonneg_right ne))
  rcases lt_or_ge α (-L) with low|high
  · refine ⟨-L,by rw [abs_neg,abs_of_nonneg pl],?_⟩
    rcases le_total 0 (u (-L)) with pos|neg
    · have s := move (-L)
      rw [abs_of_nonneg pos] at s
      change _ ≤ _ + E
      linarith
    · exact (le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr low.le) neg)).trans ((supp _).trans (le_add_of_nonneg_right ne))
  exact ⟨α,abs_le.mpr ⟨high,below⟩,le_add_of_nonneg_right ne⟩

variable [Fintype V] [Nonempty V]

theorem finite_duality (g : Pairs G) (d : Degree G a) (o : OrbitClasses G c)
    (q : Movable G c K) (pk : 0 ≤ K) (f : ConstantOn G c b) (h : Box G b B)
    (pb : 0 ≤ B) (n : (sized G j).Nonempty) (k : ℕ) :
    ∃ μ : ℝ, |μ| ≤ (B + limitPrice a k (Fintype.card I))*K ∧
      perSite G b μ - (j / sizeOfGraph V)*μ ≤ entropy G b j +
        (2:ℝ)^a * errorTerm a k (Fintype.card I) + log (sizeOfGraph V+1) / sizeOfGraph V := by
  obtain ⟨α,t⟩ := centered_peak g n b
  have pl := mul_nonneg (add_nonneg pb (limit_pos a k (Fintype.card I)).le) pk
  obtain ⟨μ,w,y⟩ := restrict_loss g d o q f h pb (profile_majorized c sized_sub n b)
    (size_eq n b) rfl pl α
  refine ⟨μ,w,?_⟩
  rw [add_assoc,← sub_le_iff_le_add',norm_loss,← mul_div_cancel_right₀
    ((2:ℝ)^a * errorTerm a k (Fintype.card I)) (size_positive V).ne',← add_div]
  have e := mul_le_mul_of_nonneg_right (card_degree g d) (error_pos a k (Fintype.card I)).le
  apply div_le_div_of_nonneg_right _ (size_positive V).le
  linarith

theorem pressure_lip (g : Pairs G) (b : Finset V → ℝ) (μ α : ℝ) :
    perSite G b μ ≤ perSite G b α + |α-μ| := by
  let x := profile (ensemble G) (tilt b μ)
  have z : 0 ≤ weightSum G x := sum_nonneg (fun _ _ => profile_nonneg _ _ _)
  have u : weightSum G x ≤ sizeOfGraph V := by
    have n := exists_match G
    let y := tilt b μ
    rw [weightSum,show x = profile (ensemble G) y from rfl,size_average (Subset.refl _)]
    calc
      _ ≤ ∑ M ∈ ensemble G, law (ensemble G) y M * sizeOfGraph V :=
        sum_le_sum fun M hm => mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (match_size g hm)) (law_nonneg n y M)
      _ = _ := by rw [← sum_mul,law_sum n,one_mul]
  have y := loss_support G b 0 μ α
  rw [loss,loss] at y
  rw [perSite,perSite,← sub_le_iff_le_add',← sub_div,div_le_iff₀ (size_positive _)]
  have l := mul_le_mul (neg_le_abs (α-μ)) u z (abs_nonneg _)
  dsimp only [x] at l
  linarith

theorem canonical_low (g : Pairs G) (h : Box G b B) (pb : 0 ≤ B)
    (n : (sized G j).Nonempty) : -B ≤ entropy G b j := by
  obtain ⟨M,hm⟩ := n
  rw [entropy,le_div_iff₀ (size_positive _),canonical]
  have m := sized_sub hm
  have lo := mul_le_mul_of_nonpos_left
    (show (#M:ℝ) ≤ sizeOfGraph V from Nat.cast_le.mpr (match_size g m)) (neg_nonpos.mpr pb)
  have n : exp (-B * sizeOfGraph V) ≤ total (sized G j) b := by
    refine le_trans ?_ (single_le_sum (f := mass (activity b))
      (fun N hn => mass_nonneg (activity_nonneg G _) (mem_ensemble.mp (sized_sub hn)).1) hm)
    rw [mass_exp,exp_le_exp]
    refine lo.trans ?_
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun e he => (abs_le.mp (h e ((mem_ensemble.mp m).1 he))).1
  simpa only [log_exp] using log_le_log (exp_pos _) n

end DimerLimit
