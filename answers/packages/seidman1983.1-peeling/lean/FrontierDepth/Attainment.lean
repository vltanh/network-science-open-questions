module

public import FrontierDepth.Comparison
public import FrontierDepth.Host

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FrontierDepth

variable {A V : Type} [Fintype A] [Fintype V] {H : SimpleGraph A} {G : SimpleGraph V}
  {s : A → ℕ} {k t : ℕ} {b : Bool} {f : A → V}

def attachment (H : SimpleGraph A) (s : A → ℕ) (k : ℕ) (b : Bool) (x : A) : ℕ :=
  if b then max (s x) (k - 1 - count H univ x) else s x

theorem attachment_bounds (w : weighted H s k = ∅) (b : Bool) (x : A) :
    s x ≤ attachment H s k b x ∧ attachment H s k b x ≤ k := by
  have := weighted_none w x
  unfold attachment
  split <;> omega

theorem attachment_step (H : SimpleGraph A) (s : A → ℕ) (k : ℕ) (b : Bool) (S : Finset A) :
    step H (attachment H s k b) k S = step H s k S := by
  ext x
  have le := count_mono H x (subset_univ S)
  rw [mem_step,mem_step]
  unfold attachment
  split <;> simp only [and_congr_right_iff]
  intro _
  omega

theorem attachment_target (H : SimpleGraph A) (s : A → ℕ) (k : ℕ) (b : Bool) :
    weighted H (attachment H s k b) k = weighted H s k := by
  ext x
  simp only [mem_weighted,pass_iff,attachment_step]

theorem attachment_start (H : SimpleGraph A) (s : A → ℕ) (k : ℕ) (b : Bool) :
    weighted H (attachment H s k b) (k - 1) = start H s k b := by
  cases b
  · rfl
  · have p : Pass H (attachment H s k true) (k - 1) univ := by
      intro x _
      simp only [attachment,ite_true]
      omega
    exact Subset.antisymm (subset_univ _) p.subset

abbrev witness (H : SimpleGraph A) (s : A → ℕ) (k : ℕ) (b : Bool) :=
  host H (attachment H s k b) k

theorem witness_core (w : weighted H s k = ∅) (b : Bool) :
    core (witness H s k b) k = layer k ∅ := by
  rw [witness,host_core H (fun x ↦ (attachment_bounds w b x).2) le_rfl,attachment_target,w]

theorem witness_round (w : weighted H s k = ∅) (b : Bool) (r : ℕ) :
    survivors (witness H s k b) 0 k false r = layer k (survivors H s k b r) := by
  have u := fun x ↦ (attachment_bounds w b x).2
  induction r with
  | zero =>
    change core (host H (attachment H s k b) k) (k - 1) = layer k (start H s k b)
    rw [host_core H u (by omega),attachment_start]
  | succ r ih =>
    change step (witness H s k b) 0 k (survivors (witness H s k b) 0 k false r) =
      layer k (step H s k (survivors H s k b r))
    rw [ih,witness,host_step H u le_rfl,attachment_step]

theorem witness_occurs (hs : ∀ x, 0 < s x) (w : weighted H s k = ∅) (b : Bool) :
    Occurs H s k b (witness H s k b) Sum.inr := by
  have support (x : A) :
      s x ≤ count (witness H s k b) (core (witness H s k b) k) (Sum.inr x) := by
    obtain ⟨m,u⟩ := attachment_bounds w b x
    rw [witness_core w b,witness,outside_count H ∅ x u]
    omega
  refine ⟨Sum.inr_injective,fun _ _ h ↦ h,?_,support,?_⟩
  · intro x
    apply mem_frontier.mpr
    exact ⟨by rw [witness_core w b,layer,inr_mem_disjSum]; simp,(hs x).trans_le (support x)⟩
  · intro hb x
    change Sum.inr x ∈ survivors (witness H s k b) 0 k false 0
    rw [witness_round w,layer,inr_mem_disjSum]
    change x ∈ start H s k b
    simp [start,hb]

/-- The weighted extinction time is attained by adjoining the pattern to a
    clique on k + 1 vertices. `thm:optimum` -/
theorem optimum (H : SimpleGraph A) (s : A → ℕ) (k : ℕ)
    (b : Bool) (hs : ∀ x, 0 < s x) (w : weighted H s k = ∅) :
    Sharp H s k b (duration H s k b) := by
  have h := witness_occurs hs w b
  refine ⟨fun _ _ u ↦ (comparison u).2.2,witness H s k b,h,?_,fun _ _ e ↦ e,
    fun _ _ ↦ Iff.rfl,?_⟩
  · intro i
    rw [witness_core w b,layer,inl_mem_disjSum]
    exact mem_univ _
  · apply le_antisymm _ (comparison h).2.2
    apply duration_le
    change survivors (witness H s k b) 0 k false (duration H s k b) =
      core (witness H s k b) k
    rw [witness_round w,stabilizes,w,witness_core w]

end FrontierDepth
