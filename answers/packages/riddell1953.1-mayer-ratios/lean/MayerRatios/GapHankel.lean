module

public import MayerRatios.Defs

@[expose] public section

namespace MayerRatios.Jacobi

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

lemma symmetric_nonneg {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →ₗ[ℝ] E) (hT : ∀ x y : E, inner ℝ (T x) y = inner ℝ x (T y)) (v : E)
    {u : ℕ → ℝ} (h : ∀ n, u n = inner ℝ v ((T ^ n) v)) (m : ℕ) (c : Fin m → ℝ) :
    0 ≤ hankel u m c := by
  have he (i j : ℕ) : inner ℝ ((T^i) v) ((T^j) v) = u (i+j) := by
    induction i generalizing j with
    | zero => simp [h]
    | succ i ih =>
      rw [pow_succ',mul_apply_eq_comp,hT,← mul_apply_eq_comp,← pow_succ',ih,
        Nat.succ_add,Nat.add_succ]
  have hp := real_inner_self_nonneg (x := ∑ i : Fin m, c i • ((T^i.val) v))
  simp only [sum_inner] at hp
  simpa only [inner_sum,real_inner_smul_left,real_inner_smul_right,he,
    hankel,mul_assoc,mul_left_comm] using hp

lemma hankel_lift (u : ℕ → ℝ) {k m : ℕ} (hk : k ≤ m) (c : Fin k → ℝ) :
    ∃ a : Fin m → ℝ, hankel u m a = hankel u k c := by
  induction m, hk using Nat.le_induction with
  | base => exact ⟨c,rfl⟩
  | succ m _ ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨Fin.snoc a 0,?_⟩
    rw [← ha]
    simp [hankel,Fin.sum_univ_castSucc]

def good (u : ℕ → ℝ) (m : ℕ) := ∀ c : Fin m → ℝ, c ≠ 0 → 0 < hankel u m c

lemma good_nonneg {u : ℕ → ℝ} {m k : ℕ} (hu : good u m) (hk : k ≤ m)
    (c : Fin k → ℝ) : 0 ≤ hankel u k c := by
  obtain ⟨a,ha⟩ := hankel_lift u hk c
  rw [← ha]
  by_cases h : a = 0
  · simp [h,hankel]
  exact (hu a h).le

lemma hankel_scale (u : ℕ → ℝ) (m : ℕ) (c : Fin m → ℝ) (r : ℝ) :
    hankel u m (r • c) = r^2 * hankel u m c := by
  simp only [hankel,Pi.smul_apply,smul_eq_mul,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

lemma good_sphere (u : ℕ → ℝ) (m : ℕ) :
    good u m ↔ ∀ c ∈ Metric.sphere (0 : Fin m → ℝ) 1, 0 < hankel u m c := by
  refine ⟨fun h c hc => h c fun hh => by simp [hh] at hc, fun h c hc => ?_⟩
  have hp := h (NormedSpace.normalize c) (by simpa [Metric.mem_sphere] using NormedSpace.norm_normalize hc)
  rw [NormedSpace.normalize,hankel_scale] at hp
  exact pos_of_mul_pos_right hp (sq_nonneg _)

variable {X : Type} [TopologicalSpace X] {u : X → ℕ → ℝ}

lemma continuous_hankel (hu : ∀ n, Continuous fun b => u b n)
    {m : ℕ} {v : X → Fin m → ℝ} (hv : Continuous v) :
    Continuous fun b => hankel (u b) m (v b) := by
  unfold hankel
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (((continuous_apply i).comp hv).mul ((continuous_apply j).comp hv)).mul (hu _)

lemma open_good (hu : ∀ n, Continuous fun b => u b n) (m : ℕ) :
    IsOpen {x | good (u x) m} := by
  let S := Metric.sphere (0 : Fin m → ℝ) 1
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let D : Set (X × S) := {p | hankel (u p.1) m p.2.val ≤ 0}
  have hd : IsClosed D := isClosed_le
    (continuous_hankel (u := fun z : X × S => u z.1) (fun n => (hu n).comp continuous_fst)
      (continuous_subtypeVal.comp continuous_snd)) continuous_const
  have he : {x | good (u x) m} = (Prod.fst '' D)ᶜ := by
    ext x
    rw [Set.mem_ofPred_eq,good_sphere]
    constructor
    · rintro h ⟨⟨y,c⟩,hc,rfl⟩
      exact (h c c.property).not_ge hc
    intro h c hc
    by_contra! hh
    exact h ⟨(x,⟨c,hc⟩),hh,rfl⟩
  rw [he]
  exact (isClosedMap_fst_of_compactSpace _ hd).isOpen_compl

def allSquares (a : ℕ → ℝ) := ∀ k (c : Fin k → ℝ), 0 ≤ hankel a k c

lemma closed_all (hu : ∀ n, Continuous fun b => u b n) :
    IsClosed {x | allSquares (u x)} := by
  simp only [allSquares,Set.ofPred_forall]
  exact isClosed_iInter fun k => isClosed_iInter fun c => isClosed_le continuous_const
    (continuous_hankel hu (continuous_const (y := c)))

lemma delayed [PreconnectedSpace X] (hu : ∀ n, Continuous fun b => u b n)
    (hgood : ∃ x, allSquares (u x)) (hbad : ∃ x, ¬ allSquares (u x))
    (hs : ∀ x, allSquares (u x) → ∀ m, good (u x) m) (m : ℕ) :
    ∃ x, good (u x) m ∧ ∃ k > m, ∃ c : Fin k → ℝ, hankel (u x) k c < 0 := by
  have he : ∃ x, good (u x) m ∧ ¬ allSquares (u x) := by
    by_contra! hh
    have h : {x | allSquares (u x)} = {x | good (u x) m} :=
      Set.ext fun x => ⟨fun h => hs x h m, hh x⟩
    have hc : IsClopen {x | allSquares (u x)} := ⟨closed_all hu, by rw [h]; exact open_good hu m⟩
    obtain ⟨x,hx⟩ := hbad
    exact hx (show x ∈ {x | allSquares (u x)} by rw [hc.eq_univ hgood]; trivial)
  obtain ⟨x,hx,hn⟩ := he
  unfold allSquares at hn
  push Not at hn
  obtain ⟨k,c,hc⟩ := hn
  exact ⟨x,hx,k,lt_of_not_ge fun hk => hc.not_ge (good_nonneg hx hk c),c,hc⟩

end
end MayerRatios.Jacobi
