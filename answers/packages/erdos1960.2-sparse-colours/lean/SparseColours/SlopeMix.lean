module

public import SparseColours.Article

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ.Slope

open Filter Topology
open Real (sqrt exp)

variable {n m : ℕ} {θ : ℝ}

abbrev Side (n : ℕ) := Fin n
abbrev Whole (n : ℕ) := Fin (n+n)
abbrev Inside (n : ℕ) := Pair (Side n)
abbrev Between (n : ℕ) := Side n × Side n
abbrev Action (n : ℕ) := Inside n ⊕ Inside n ⊕ Between n

def halves (n : ℕ) : Side n ⊕ Side n ≃ Whole n := finSplit rfl

def join (uv : Between n) : Pair (Whole n) :=
  ⟨(left (halves n) uv.1,right (halves n) uv.2),mem_offDiag.mpr
    ⟨mem_univ _,mem_univ _,(halves n).injective.ne (by simp)⟩⟩

def edge : Action n → Pair (Whole n) :=
  Sum.elim (edgeMap (left (halves n))) (Sum.elim (edgeMap (right (halves n))) join)

structure State (n : ℕ) where
  x : Graph (Side n)
  y : Graph (Side n)
  z : Multiset (Between n)

def start (n : ℕ) : State n := ⟨0,0,0⟩

def put (w : State n) : Action n → State n :=
  Sum.elim (fun a => ⟨a ::ₘ w.x, w.y, w.z⟩)
    (Sum.elim (fun b => ⟨w.x, b ::ₘ w.y, w.z⟩) (fun c => ⟨w.x, w.y, c ::ₘ w.z⟩))

def whole (w : State n) : Graph (Whole n) :=
  merge (halves n) w.x w.y + w.z.map join

lemma whole_start (n : ℕ) : whole (start n) = 0 := by
  simp [whole,start,merge]

lemma whole_put (w : State n) (e : Action n) : whole (put w e) = edge e ::ₘ whole w := by
  rcases e with a|b|c <;>
    simp [whole,merge,put,edge,Multiset.cons_add,Multiset.add_cons]

lemma inside_nonempty (hn : 2 ≤ n) : Nonempty (Inside n) :=
  pair_nonempty (by simpa [Side])

lemma whole_nonempty (hn : 2 ≤ n) : Nonempty (Pair (Whole n)) :=
  pair_nonempty (by simp [Whole]; omega)

lemma between_nonempty (hn : 2 ≤ n) : Nonempty (Between n) :=
  ⟨⟨⟨0,by omega⟩,⟨0,by omega⟩⟩⟩

/-- One occurrence. With probability θ it joins opposite parts. Otherwise
it lies inside one of the two parts, chosen uniformly. -/
def step (θ : ℝ) (f : Action n → ℝ) : ℝ :=
  (1-θ)/2 * avg (fun a => f (.inl a)) + (1-θ)/2 * avg (fun b => f (.inr (.inl b))) +
    θ * avg (fun c => f (.inr (.inr c)))

lemma step_add (f g : Action n → ℝ) :
    step θ (fun a => f a + g a) = step θ f + step θ g := by
  simp only [step,avg_add]
  ring

lemma step_sub (f g : Action n → ℝ) :
    step θ (fun a => f a - g a) = step θ f - step θ g := by
  simp only [step,avg_sub]
  ring

lemma step_mul (r : ℝ) (f : Action n → ℝ) :
    step θ (fun a => r * f a) = r * step θ f := by
  simp only [step,mul_avg]
  ring

lemma step_const (hn : 2 ≤ n) (r : ℝ) : step θ (fun _ : Action n => r) = r := by
  have := inside_nonempty hn
  have := between_nonempty hn
  simp only [step,avg_const]
  ring

lemma step_avg {D : Type} [Fintype D] (f : Action n → D → ℝ) :
    step θ (fun a => avg (f a)) = avg (fun d => step θ fun a => f a d) := by
  simp only [step,avg_add,mul_avg]
  rw [avg_comm (fun a => f (.inl a)),avg_comm (fun b => f (.inr (.inl b))),
      avg_comm (fun c => f (.inr (.inr c)))]

lemma step_le (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) {f g : Action n → ℝ}
    (h : ∀ a, f a ≤ g a) : step θ f ≤ step θ g := by
  have h' : 0 ≤ (1-θ)/2 := by linarith
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (avg_le fun _ => h _) h')
    (mul_le_mul_of_nonneg_left (avg_le fun _ => h _) h'))
    (mul_le_mul_of_nonneg_left (avg_le fun _ => h _) hθ)

lemma step_mark {D : Type} (z : Multiset D) (f : Action n → D → ℝ) :
    step θ (fun a => (z.map (f a)).sum) = (z.map (fun d => step θ fun a => f a d)).sum := by
  induction z using Multiset.induction_on with
  | empty => simp [step]
  | cons d z ih => simp only [Multiset.map_cons,Multiset.sum_cons,step_add,ih]

/-- Expected value of a statistic after independent occurrences with
the indicated probability of joining opposite parts. -/
def mix (θ : ℝ) (F : State n → ℝ) : ℕ → State n → ℝ
  | 0, w => F w
  | j+1, w => step θ (fun e => mix θ F j (put w e))

lemma mix_add (F G : State n → ℝ) (m : ℕ) (w : State n) :
    mix θ (fun u => F u + G u) m w = mix θ F m w + mix θ G m w := by
  induction m generalizing w with
  | zero => rfl
  | succ m ih => simp only [mix,ih,step_add]

lemma mix_mul (a : ℝ) (F : State n → ℝ) (m : ℕ) (w : State n) :
    mix θ (fun u => a * F u) m w = a * mix θ F m w := by
  induction m generalizing w with
  | zero => rfl
  | succ m ih => simp only [mix,ih,step_mul]

lemma mix_le (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) {F G : State n → ℝ}
    (h : ∀ w, F w ≤ G w) (m : ℕ) (w : State n) : mix θ F m w ≤ mix θ G m w := by
  induction m generalizing w with
  | zero => exact h w
  | succ m ih => exact step_le hθ hθ' (fun _ => ih _)

end SparseColours.Occ.Slope
