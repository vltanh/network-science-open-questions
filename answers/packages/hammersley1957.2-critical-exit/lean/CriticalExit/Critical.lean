module

public import CriticalExit.Bound

@[expose] public section

open Finset
open scoped Classical
namespace CriticalExit


open Filter Topology
variable {V I : Type*} {a b p q w f : ℝ} {M n : ℕ}

lemma budget_exists (h : w < b) (k : ℕ) : ∃ a : ℝ, 1 < a ∧ w*a^k < b := by
  have c : Continuous (fun z : ℝ => w*z^k) := continuous_const.mul (continuous_id.pow k)
  have e : ∀ᶠ z : ℝ in 𝓝[>] (1 : ℝ), w*z^k < b :=
    c.continuousWithinAt.eventually (gt_mem_nhds (by simpa using h))
  exact (eventually_mem_nhdsWithin.and e).exists

namespace Medium
variable (G : Medium V I)

theorem room (hp : 0 < p) (hp1 : p < 1) (hf : G.response p n < 1) (x : V) :
    p < G.critical x := by
  obtain ⟨f,hpf,hf⟩ := EReal.exists_between_coe_real hf
  have h : f < 1 := by exact_mod_cast hf
  have hle (y : V) : #(G.layer y n)*p^(n+1) ≤ f := by
    have e := (le_iSup (fun u : V =>
      (exits G.edge (G.incident (G.ball u n)) p (G.ball u n) (G.layer u n) u : EReal)) y).trans hpf.le
    exact (G.layer_bound ⟨hp.le,hp1.le⟩ y n).trans (EReal.coe_le_coe_iff.mp e)
  have pos := pow_pos hp (n+1)
  have h0 : 0 ≤ f := (mul_nonneg (Nat.cast_nonneg _) pos.le).trans (hle x)
  obtain ⟨M,hM⟩ := exists_nat_gt (f/p^(n+1))
  have cap : ∀ y, #(G.layer y n) ≤ M := by
    intro y
    exact Nat.cast_le.mp (((le_div_iff₀ pos).mpr (hle y)).trans hM.le)
  obtain ⟨b,hb,hbf⟩ := budget_exists h M
  let d := (b-1)*b^M
  have hd : 0 ≤ d := mul_nonneg (sub_nonneg.mpr hb.le) (pow_nonneg (zero_le_one.trans hb.le) _)
  have hw : 1 ≤ 1+d*f := le_add_of_nonneg_right (mul_nonneg hd h0)
  have e : 1+d*f < b := by
    unfold d
    linarith [mul_lt_mul_of_pos_left hbf (sub_pos.mpr hb)]
  obtain ⟨a,ha,hwa⟩ := budget_exists e ((n+1)*M)
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hp1 (lt_mul_of_one_lt_left hp ha))
  exact hr.trans_le (G.response_bound hp hp1.le hpf.le cap hd (fun _ hk => power_line hb.le hk)
    ha.le hw hwa.le r hr.le (hr'.trans_le (min_le_left _ _)).le (hr'.trans_le (min_le_right _ _)) x)

theorem at_threshold (x : V) (hp : 0 < G.critical x)
    (infinite : ∀ n, (G.layer x n).Nonempty) (n : ℕ) :
    1 ≤ G.response (G.critical x) n := by
  by_contra! h
  rcases (G.critical_range x).2.eq_or_lt with e|e
  · rw [e] at h
    have t := G.layer_bound (p := 1) ⟨zero_le_one,le_rfl⟩ x n
    rw [one_pow,mul_one] at t
    have u := (le_iSup (fun y : V =>
      (exits G.edge (G.incident (G.ball y n)) 1 (G.ball y n) (G.layer y n) y : EReal)) x).trans_lt h
    have v : (1 : ℝ) ≤ #(G.layer x n) := by exact_mod_cast (card_pos.mpr (infinite n))
    exact u.not_ge (by exact_mod_cast v.trans t)
  · exact (G.room hp e h x).false

theorem zero_response (x : V) (n : ℕ) : G.response 0 n = 0 := by
  have h (y : V) :
      exits G.edge (G.incident (G.ball y n)) 0 (G.ball y n) (G.layer y n) y = 0 := by
    refine sum_eq_zero fun v hv => ?_
    have e := prob_compl (p := 0) (s := G.incident (G.ball y n))
      (fun o => Wet G.edge o (G.ball y n) y v)
    have hz : ¬ Wet G.edge ∅ (G.ball y n) y v := fun hw =>
      disjoint_left.mp (G.layer_sep y n) (wet_empty hw ▸ G.center y n) hv
    rw [prob_origin _ (fun o => ¬ Wet G.edge o (G.ball y n) y v) hz] at e
    linarith
  have : Nonempty V := ⟨x⟩
  simp [response,h]

theorem exit_test (x : V) (infinite : ∀ n, (G.layer x n).Nonempty) :
    liminf (G.response (G.critical x)) atTop = 1 ↔
      0 < G.cutPoint x ∧ ∀ t : ℝ, 1 < t → ∀ N : ℕ, ∃ n ≥ N, ∀ y, ∃ a,
        bill (G.ball y n) a y ≤ t ∧ ∀ C ⊆ G.ball y n,
        demand (G.K (G.cutPoint x) y n) (G.ball y n) (G.layer y n) C ≤
          price (G.K (G.cutPoint x) y n) (G.ball y n) a C := by
  rw [cut_point, limit_test]
  have hp := G.critical_range x
  have e : (∀ t : ℝ, 1 < t → ∀ N : ℕ, ∃ n ≥ N, G.response (G.critical x) n ≤ t) ↔
      ∀ t : ℝ, 1 < t → ∀ N : ℕ, ∃ n ≥ N, ∀ y, ∃ a, bill (G.ball y n) a y ≤ t ∧
        ∀ C ⊆ G.ball y n, demand (G.K (G.critical x) y n) (G.ball y n) (G.layer y n) C ≤
          price (G.K (G.critical x) y n) (G.ball y n) a C := by
    simp only [response, iSup_le_iff, EReal.coe_le_coe_iff, K,
      majorant _ _ hp (G.center _ _) (G.layer_sep _ _)]
  rw [and_comm,e]
  refine and_congr_left' ⟨?_,?_⟩
  · intro lower
    rcases hp.1.eq_or_lt with hz|hz
    · obtain ⟨N,hN⟩ := lower 0 zero_lt_one
      have hn := hN N le_rfl
      rw [← hz, G.zero_response x, EReal.coe_zero] at hn
      exact hn.false.elim
    exact hz
  · intro pos t ht
    exact ⟨0,fun n _ => lt_of_lt_of_le (by exact_mod_cast ht) (G.at_threshold x pos infinite n)⟩

end Medium
end CriticalExit
