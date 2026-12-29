module

public import LastCycles.Packs
public import LateClique.ClockLaw

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {V : Type} [Fintype V] {n d l r t i I y : ℕ} {G J : Graph V}
  {x h : ℝ} {v w : V}

abbrev Stamps (V : Type) (y : ℕ) := V → V → Fin (y+1)

def blank (V : Type) (y : ℕ) : Stamps V y := fun _ _ => Fin.last y

def interval (y : ℕ) (x : ℝ) : Fin (y+1) :=
  ⟨min y ⌊x⌋₊,Nat.lt_succ_of_le (min_le_left _ _)⟩

def write (T : Stamps V y) (x : ℝ) (v w : V) : Stamps V y :=
  fun a b => if a = v ∧ b = w ∨ a = w ∧ b = v then interval y x else T a b

structure Marked (G : Graph V) (T : Stamps V y) (x : ℝ) : Prop where
  past : ∀ v w, G v w → ((T v w).val:ℝ) ≤ x
  future : ∀ v w, ¬G v w → T v w = Fin.last y

def regularSpeed (d n i : ℕ) (x : ℝ) : Prop := n * poisson d x ≤ 40*(i:ℝ)

/-- A trace stops at a violation of the population bound. If exposure reaches y,
all remaining steps are taken with the same last label. -/
def traced (d I : ℕ) (b : Graph V → Stamps V y → ℝ) :
    ℕ → Graph V → Stamps V y → ℝ → ℝ
  | 0, G, T, x =>
    if y ≤ x then run d (fun J => b J T) I G else b G T
  | t+1, G, T, x =>
    if y ≤ x then run d (fun J => b J T) (I+(t+1)) G
    else if regularSpeed d (Fintype.card V) (I+(t+1)) x then
      (∑ p ∈ options d univ G,
        traced d I b t (link G p.1 p.2) (write T x p.1 p.2)
          (x+stepSize d G)) / #(options d univ G)
    else b G T

variable {T U : Stamps V y}

lemma interval_lt (h : 0 ≤ x) (hx : x < y) : (interval y x).val < y :=
  lt_of_le_of_lt (min_le_right _ _) ((Nat.floor_lt h).mpr hx)

lemma interval_le (y : ℕ) (hx : 0 ≤ x) : ((interval y x).val:ℝ) ≤ x :=
  le_trans (by exact_mod_cast (min_le_right y ⌊x⌋₊)) (Nat.floor_le hx)

lemma lt_interval (hx : x < y) (h : 0 ≤ x) : x < (interval y x).val + (1:ℝ) := by
  have ht := (Nat.floor_lt h).mpr hx
  simp only [interval,min_eq_right ht.le]
  exact Nat.lt_floor_add_one _

lemma marked_empty (V : Type) (y : ℕ) : Marked emptyGraph (blank V y) 0 :=
  ⟨fun _ _ h => h.elim,fun _ _ _ => rfl⟩

omit [Fintype V] in
lemma write_old (hg : Simple G) (h : ¬G v w) (T : Stamps V y) (x : ℝ)
    {a b : V} (e : G a b) : write T x v w a b = T a b := by
  rw [write,ite_eq_right]
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact h e
  exact h (hg.2 _ _ e)

lemma Marked.next (mt : Marked G T x) (hx : 0 ≤ x) (d : ℕ) (v w : V) :
    Marked (link G v w) (write T x v w) (x + stepSize d G) := by
  constructor
  · intro a b hp
    refine le_trans ?_ (le_add_of_nonneg_right (step_nonneg d G) : x ≤ _)
    rw [write]
    split
    · exact interval_le _ hx
    rename_i h
    exact mt.past a b (hp.resolve_right h)
  intro a b hp
  rw [write,ite_eq_right (fun h => hp (Or.inr h))]
  exact mt.future _ _ (fun h => hp (Or.inl h))

lemma traced_end (b : Graph V → Stamps V y → ℝ) (d I t : ℕ) (G : Graph V)
    (T : Stamps V y) (hx : y ≤ x) :
    traced d I b t G T x = run d (fun J => b J T) (I+t) G := by
  cases t <;> simp [traced,hx]

end LastCycles
