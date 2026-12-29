module

public import LateClique.HistoryTests
public import LateClique.ScheduleTests
public import LateClique.SplitGraph

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

open Sum

variable {m k d t j : ℕ} {E U : EdgeSet k} {R : Finset (Fin m)}
  {G : Graph (Fin k ⊕ Fin m)} {I : Graph (Fin k)} {J : Graph (Fin m)}
  {x y : Fin k} {v w : Fin m} {g : Schedule k → EdgeHistory (Fin m) → ℝ}

lemma read_left (x y : Fin k) (z : EdgeHistory (Fin k ⊕ Fin m)) :
    readHistory ({inl x,inl y} :: z) =
      (stamp (readHistory z).2.length (x,y) (readHistory z).1,(readHistory z).2) := by
  have h : (univ.filter fun u : Fin k => (inl u : Fin k ⊕ Fin m) ∈ ({inl x,inl y} : Finset (Fin k ⊕ Fin m))) =
      {x,y} := by ext; simp
  rw [readHistory]
  dsimp only
  rw [h]
  simp [stamp]

lemma read_right (v w : Fin m) (z : EdgeHistory (Fin k ⊕ Fin m)) :
    readHistory ({inr v,inr w} :: z) =
      ((readHistory z).1,{v,w} :: (readHistory z).2) := by
  have h : (univ.filter fun u : Fin m => (inr u : Fin k ⊕ Fin m) ∈ ({inr v,inr w} : Finset (Fin k ⊕ Fin m))) =
      {v,w} := by ext; simp
  rw [readHistory]
  dsimp only
  rw [h]
  simp

def shiftTest (g : Schedule k → EdgeHistory (Fin m) → ℝ) (v w : Fin m)
    (σ : Schedule k) (z : EdgeHistory (Fin m)) := g σ ({v,w} :: z)

def insertTest (g : Schedule k → EdgeHistory (Fin m) → ℝ) (x y : Fin k)
    (σ : Schedule k) (z : EdgeHistory (Fin m)) := g (stamp z.length (x,y) σ) z

def markedRun (d : ℕ) (E : EdgeSet k) (t : ℕ) (G : Graph (Fin k ⊕ Fin m))
    (g : Schedule k → EdgeHistory (Fin m) → ℝ) : ℝ :=
  history d t G fun H z =>
    indicator (realizes d E) H * g (readHistory z).1 (readHistory z).2

def branch (d : ℕ) (E : EdgeSet k) (t : ℕ) (G : Graph (Fin k ⊕ Fin m))
    (g : Schedule k → EdgeHistory (Fin m) → ℝ) (a b : Fin k ⊕ Fin m) : ℝ :=
  history d t (link G a b) fun H z =>
    indicator (realizes d E) H * g (readHistory ({a,b} :: z)).1 (readHistory ({a,b} :: z)).2

lemma branch_symm (d : ℕ) (E : EdgeSet k) (t : ℕ) (G : Graph (Fin k ⊕ Fin m))
    (g : Schedule k → EdgeHistory (Fin m) → ℝ) (a b : Fin k ⊕ Fin m) :
    branch d E t G g a b = branch d E t G g b a := by
  unfold branch
  rw [link_comm,Finset.pair_comm]

lemma branch_left (d : ℕ) (E : EdgeSet k) (t : ℕ) (I : Graph (Fin k)) (J : Graph (Fin m))
    (g : Schedule k → EdgeHistory (Fin m) → ℝ) (x y : Fin k) :
    branch d E t (splitGraph I J) g (inl x) (inl y) =
      markedRun d E t (splitGraph (link I x y) J) (insertTest g x y) := by
  simp only [branch,read_left,split_link_left,markedRun,insertTest]

lemma branch_right (d : ℕ) (E : EdgeSet k) (t : ℕ) (I : Graph (Fin k)) (J : Graph (Fin m))
    (g : Schedule k → EdgeHistory (Fin m) → ℝ) (v w : Fin m) :
    branch d E t (splitGraph I J) g (inr v) (inr w) =
      markedRun d E t (splitGraph I (link J v w)) (shiftTest g v w) := by
  simp only [branch,read_right,split_link_right,markedRun,shiftTest]

lemma history_zero_of_run_zero {V : Type} [Fintype V] (d t : ℕ) (G : Graph V)
    (P : Graph V → Prop) (f : EdgeHistory V → ℝ)
    (h : run d (indicator P) t G = 0) :
    history d t G (fun H w => indicator P H * f w) = 0 := by
  induction t generalizing G f with
  | zero => rw [history,← show run d (indicator P) 0 G = indicator P G by rfl,h,zero_mul]
  | succ t ih =>
    rw [run] at h
    rw [history]
    split
    · rename_i hn
      rw [ite_eq_left hn] at h
      have hp : (0:ℝ) < #(options d univ G) := by exact_mod_cast card_pos.mpr hn
      have hz := (div_eq_zero_iff.mp h).resolve_right hp.ne'
      have hb := (sum_eq_zero_iff_of_nonneg (fun p _ => (prob_bounds d t P
        (link G p.1 p.2)).1)).mp hz
      rw [sum_eq_zero (fun p hp => ih _ _ (hb p hp)),zero_div]
    rename_i hn
    rw [ite_eq_right hn] at h
    exact ih G f h

lemma branch_zero {a b : Fin k ⊕ Fin m}
    (h : run d (indicator (realizes d E)) t (link G a b) = 0)
    (g : Schedule k → EdgeHistory (Fin m) → ℝ) : branch d E t G g a b = 0 :=
  history_zero_of_run_zero d t _ _ _ h

lemma branch_nonneg (d : ℕ) (E : EdgeSet k) (t : ℕ) (G : Graph (Fin k ⊕ Fin m))
    (hg : ∀ σ z, 0 ≤ g σ z) (a b : Fin k ⊕ Fin m) : 0 ≤ branch d E t G g a b := by
  apply history_nonneg
  intro H z
  unfold indicator
  split <;> simp [hg]

lemma marked_nonneg (d : ℕ) (E : EdgeSet k) (t : ℕ) (G : Graph (Fin k ⊕ Fin m))
    (hg : ∀ σ z, 0 ≤ g σ z) : 0 ≤ markedRun d E t G g := by
  apply history_nonneg
  intro H z
  unfold indicator
  split <;> simp [hg]

lemma marked_step (hn : (options d univ G).Nonempty) (E : EdgeSet k) (t : ℕ)
    (g : Schedule k → EdgeHistory (Fin m) → ℝ) :
    markedRun d E (t+1) G g =
      (∑ p ∈ options d univ G, branch d E t G g p.1 p.2) / #(options d univ G) := by
  rw [markedRun,history,ite_eq_left hn]
  unfold branch
  congr!

end LateClique
