module

public import HakimiCircuits.Small

@[expose] public section

open Finset
open scoped Classical

namespace HakimiCircuits

/-- An unrestricted extremizer, up to assignments of equal or unequal list slots. -/
def Optimal (up : Bool) (A : Adj) (σ d : ℕ → ℕ) (V : Finset ℕ) (h D : ℕ) :=
  Realizes A σ d V h D ∧
    ∀ B τ, Realizes B τ d V h D →
      Improves up (circuits B (insert h V)) (circuits A (insert h V))

variable {A B : Adj} {V U : Finset ℕ} {s t v i j x y k m : ℕ}

variable {d σ τ : ℕ → ℕ} {D h : ℕ}

variable {P : Finset ℕ}

theorem threshold_iff (up : Bool) (hd : ListData d V h D s) (hp : Offers P V d s) :
    (∃ A σ, Realizes A σ d V h D ∧ Improves up k (circuits A (insert h V))) ↔
    (∃ A σ, Fits A σ d V s ∧ Limited P A V σ ∧ Improves up k (score A σ d V)) := by
  constructor
  · rintro ⟨A,σ,hr,hk⟩
    obtain ⟨τ,hf,hl,hu⟩ := restrict_score up hp (hr.fits hd)
    rw [hr.count hd] at hk
    exact ⟨A,τ,hf,hl,hk.trans hu⟩
  · rintro ⟨A,σ,hf,_,hk⟩
    exact ⟨_,_,hf.complete hd,by rw [attach_count hd];exact hk⟩

theorem optimal_iff (up : Bool) (hd : ListData d V h D s) (hp : Offers P V d s) :
    Optimal up A σ d V h D ↔
    Realizes A σ d V h D ∧
      ∀ B τ, Fits B τ d V s → Limited P B V τ →
        Improves up (score B τ d V) (score A σ d V) := by
  constructor
  · rintro ⟨hr,ho⟩
    refine ⟨hr,?_⟩
    intro B τ hf _
    have he := ho _ _ (hf.complete hd)
    rwa [attach_count hd,hr.count hd] at he
  · rintro ⟨hr,ho⟩
    refine ⟨hr,?_⟩
    intro B τ hf
    rw [hf.count hd,hr.count hd]
    obtain ⟨τ',hf',hl,hu⟩ := restrict_score up hp (hf.fits hd)
    exact hu.trans (ho _ _ hf' hl)

theorem pool_tie (up : Bool) (hd : ListData d V h D s)
    (hp : Offers P V d s) (ho : Optimal up A σ d V h D) :
    ∃ τ, Fits A τ d V s ∧ Limited P A V τ ∧
      score A τ d V = circuits A (insert h V) := by
  obtain ⟨τ,hf,hl,hu⟩ := restrict_score up hp (ho.1.fits hd)
  have he := (optimal_iff up hd hp).mp ho
  have hv := he.2 _ _ hf hl
  refine ⟨τ,hf,hl,?_⟩
  rw [he.1.count hd]
  cases up <;> simp [Improves] at hu hv <;> omega

end HakimiCircuits
