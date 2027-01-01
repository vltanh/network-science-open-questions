module

public import Broom.Prefix
public import Broom.RadiusStability

@[expose] public section
open Finset
noncomputable section

namespace Broom

lemma BroomPrefix.weightLower {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {o : V} {L : Finset V} {p : ℕ → V} {i : ℕ} {x : ℝ} {w : V → ℝ}
    (F : BroomPrefix G o L p i) (E : Peak G o x w) (hx : x ≤ 2501/1000) {j : ℕ}
    (hj : j ≤ i) : (399/1000)^j ≤ w (p j) := by
  induction j with
  | zero => rw [F.root,E.root,pow_zero]
  | succ j ih =>
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)).trans
      (E.stepBound hx (F.adj hj))

lemma prefixAlternative (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : ℕ) (δ : ℝ), k+6 ≤ N ∧ 0 < δ ∧ ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (_C : G.Connected)
      (o : V) (x : ℝ) (w : V → ℝ) (_E : Peak G o x w)
      (_hn : N ≤ Fintype.card V) (_hS : ∑ v, w v ≤ 4 + δ),
      |x - 5/2| < ε ∧
      ((RootBroom G o (Fintype.card V - 6) ∧
        ∃ L p, BroomPrefix G o L p (Fintype.card V - 6)) ∨
        ∃ L p i, k ≤ i ∧ FirstFork G o L p i) := by
  obtain ⟨N,δ,pos,H⟩ := radiusStability (min ε (1/1000)) (by positivity)
  let t := min δ (min (1/1000) ((399/1000)^k/16))
  refine ⟨max N (max 12 (k+6)),t,by omega,by unfold t; positivity,?_⟩
  intro V _ _ G _ C o x w E hn hS
  have bound : t ≤ δ ∧ t ≤ 1/1000 ∧ t ≤ (399/1000)^k/16 :=
    ⟨min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have R := graphRootData G C o x w E (by omega)
  obtain ⟨close,hx⟩ := lt_min_iff.mp (H _ _ _ _ R (by omega) (by linarith [bound.1]))
  obtain ⟨L,p,F⟩ := E.stem C hx (by linarith [bound.2.1]) (by omega)
  refine ⟨close,?_⟩
  rcases F.classify C with ⟨b,q,Q⟩|⟨q,j,Q⟩
  · exact Or.inl ⟨b,L,q,Q⟩
  refine Or.inr ⟨L,q,j,?_,Q⟩
  by_contra! h
  have low := Q.toBroomPrefix.weightLower E (by linarith [(abs_lt.mp hx).2]) (le_refl j)
  have small := pow_le_pow_of_le_one (show (0:ℝ) ≤ 399/1000 by norm_num) (by norm_num) h.le
  have gap := firstForkGap G o x w E L q j Q hx
  linarith only [small,low,gap,hS,bound.2.2]

/-- Near the threshold, a first branching vertex must recede arbitrarily far
from the root as the order increases. See `thm:stability`. -/
theorem forkStability (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (_C : G.Connected)
      (o : V) (x : ℝ) (w : V → ℝ) (_E : Peak G o x w)
      (_hn : N ≤ Fintype.card V) (_hS : ∑ v, w v ≤ 4 + δ),
      |x - 5/2| < ε ∧ (RootBroom G o (Fintype.card V - 6) ∨
        ∃ L p i, k ≤ i ∧ FirstFork G o L p i) := by
  obtain ⟨N,δ,_,pos,H⟩ := prefixAlternative k ε hε
  refine ⟨N,δ,pos,?_⟩
  intro V _ _ G _ C o x w E hn hS
  obtain ⟨hx,a⟩ := H G C o x w E hn hS
  exact ⟨hx,a.imp_left And.left⟩

/-- At large order a graph meets the limiting threshold exactly when it is
a broom rooted at the peak. See `thm:rigidity`. -/
theorem eventualBroom :
    ∃ N : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (_C : G.Connected)
      (o : V) (x : ℝ) (w : V → ℝ) (_E : Peak G o x w) (_hn : N ≤ Fintype.card V),
      (∑ v, w v ≤ 4 ↔ RootBroom G o (Fintype.card V - 6)) := by
  obtain ⟨N,δ,pos,H⟩ := forkStability 0 (1/1000) (by norm_num)
  refine ⟨max N 9,?_⟩
  intro V _ _ G _ C o x w E hn
  constructor
  · intro h
    obtain ⟨hx,s⟩ := H G C o x w E (by omega) (by linarith)
    rcases s with b|⟨L,p,i,_,F⟩
    · exact b
    have g := firstForkGap G o x w E L p i F hx
    linarith [E.pos (p i)]
  · intro b
    obtain ⟨μ,h,_,e,_⟩ := degreeSixRoot (Fintype.card V-6) (by omega)
    have m : 2 ≤ μ := by linarith
    rw [← (graphBroom G C o x w E (by omega) μ m e).2.mpr b]
    obtain ⟨s,t⟩ := degreeSixUpper _ (by omega) μ m e
    exact (s.trans t).le

end Broom
