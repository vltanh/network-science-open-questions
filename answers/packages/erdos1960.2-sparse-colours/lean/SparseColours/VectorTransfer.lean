module

public import SparseColours.VectorData

/-! Reading crossing times from an observed path and transporting bounded tests. -/

@[expose] public section

open Finset Filter
open scoped Classical
noncomputable section

namespace SparseColours.VectorLaw
open Occ

variable {n P Q R b j m L t : ℕ} [NeZero P]
variable {I A X Y : Type}

/-- Read the first failure in the interval. The value off the crossing event is immaterial. -/
def decode (t L : ℕ) (p : ℕ → I → Prop) : I → ℕ :=
  fun i => sInf {m : ℕ | t ≤ m ∧ m ≤ L ∧ p m i}

theorem decode_eq {p : ℕ → I → Prop} (ht : t ≤ L) (hg : interior t L p)
    (h : I → ℕ) (hf : ∀ i m, t ≤ m → m ≤ L → (p m i ↔ h i ≤ m)) :
    decode t L p = h := by
  funext i
  have ht' : t < h i := lt_of_not_ge fun e => (hg i).1 ((hf i t le_rfl ht).mpr e)
  have hL' := (hf i L ht le_rfl).mp (hg i).2
  let S := {m : ℕ | t ≤ m ∧ m ≤ L ∧ p m i}
  have hmem : h i ∈ S := ⟨ht'.le,hL',(hf i _ ht'.le hL').mpr le_rfl⟩
  have hs := Nat.sInf_mem (show S.Nonempty from ⟨h i,hmem⟩)
  exact (Nat.sInf_le hmem).antisymm ((hf i _ hs.1 hs.2.1).mp hs.2.2)

/-- Crossing indices of the hidden process, translated back by the fixed offset. -/
def base (P Q R t b : ℕ) [NeZero P] (x : ℕ → Graph (Fin n)) : HitIndex P Q R n → ℕ :=
  fun i => t-b + sInf {s | failures P Q R n (x s) i}

def shifted (P Q R t L j : ℕ) [NeZero P] (x : ℕ → Graph (Fin n)) :=
  onBand t L (failures P Q R n) (fun m => x (m-t+j))

theorem decode_shifted (ht : t ≤ L) (hb : b ≤ t) (hj : j ≤ b)
    {x : ℕ → Graph (Fin n)} (hx : Monotone x)
    (hg : interior t L (shifted P Q R t L j x)) :
    decode t L (shifted P Q R t L j x) = fun i => base P Q R t b x i + (b-j) := by
  apply decode_eq ht hg
  intro i m htm hmL
  have hm : ∀ {a d : ℕ}, a ≤ d → failures P Q R n (x a) i → failures P Q R n (x d) i :=
    fun h e => lt_of_lt_of_le e (opt_mono (P+i.1.val) (hx h))
  let S := {s | failures P Q R n (x s) i}
  have hi := hg i
  simp only [shifted, onBand, ite_eq_left (And.intro le_rfl ht),
    ite_eq_left (And.intro ht le_rfl), Nat.sub_self, zero_add] at hi
  have hs := Nat.sInf_mem (show S.Nonempty from ⟨L-t+j, hi.2⟩)
  have hj' : j < sInf S := lt_of_not_ge fun he => hi.1 (hm he hs)
  have he : failures P Q R n (x (m-t+j)) i ↔ sInf S ≤ m-t+j :=
    ⟨fun h => Nat.sInf_le (s:=S) h,fun h => hm h hs⟩
  rw [shifted, onBand, ite_eq_left ⟨htm,hmL⟩, he]
  change _ ↔ t-b + sInf S + (b-j) ≤ m
  omega

variable [Fintype X] [Fintype Y]

theorem avg_product (f : X × Y → ℝ) :
    avg f = avg fun x => avg fun y => f (x,y) := by
  simp only [avg, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type,
    ← Finset.mul_sum, mul_inv_rev]
  ring

/-- Uniform bound for expectations of bounded tests under two finite laws. -/
def close (ε : ℝ) (u : X → A) (v : Y → A) : Prop :=
  ∀ f : A → ℝ, (∀ a, |f a| ≤ 1) →
    |avg (fun x => f (u x)) - avg (fun y => f (v y))| ≤ ε

private theorem avg_negate (f : X → ℝ) : avg (fun x => -f x) = -avg f := by
  simp [avg]

/-- A test equal to minus one off the good event gives a one-sided estimate.
Only the first experiment needs a bound for missing the interval. -/
theorem transfer {p : X → ℕ → I → Prop} {q : Y → ℕ → I → Prop}
    {u : X → I → ℕ} {v : Y → I → ℕ} {ε δ : ℝ}
    (hd : close ε p q)
    (hu : ∀ x, interior t L (p x) → decode t L (p x) = u x)
    (hv : ∀ y, interior t L (q y) → decode t L (q y) = v y)
    (hδ : avg (fun x => miss t L (p x)) ≤ δ) :
    close (ε + 2*δ) u v := by
  have upper (f : (I → ℕ) → ℝ) (hf : ∀ a, |f a| ≤ 1) :
      avg (fun x => f (u x)) - avg (fun y => f (v y)) ≤ ε + 2*δ := by
    let g (s : ℕ → I → Prop) := if interior t L s then f (decode t L s) else -1
    have hg (s) : |g s| ≤ 1 := by
      unfold g
      split
      · exact hf _
      · norm_num
    have h₁ : avg (fun x => f (u x)) ≤
        avg (fun x => g (p x) + 2 * miss t L (p x)) := by
      apply avg_le
      intro x
      by_cases hx : interior t L (p x)
      · simp [g,miss,hx,hu x hx]
      · simp only [g,miss,ite_eq_right hx]
        linarith only [(abs_le.mp (hf (u x))).2]
    have h₂ : avg (fun y => g (q y)) ≤ avg (fun y => f (v y)) := by
      apply avg_le
      intro y
      by_cases hy : interior t L (q y)
      · simp [g,hy,hv y hy]
      · simp only [g,ite_eq_right hy]
        exact (abs_le.mp (hf (v y))).1
    rw [avg_add,mul_avg] at h₁
    linarith only [h₁,h₂,hδ,(abs_le.mp (hd g hg)).2]
  intro f hf
  have h := upper (fun a => -f a) (fun a => by simpa using hf a)
  rw [avg_negate,avg_negate] at h
  exact abs_le.mpr ⟨by linarith only [h],upper f hf⟩

theorem avg_initial_fin (h : m ≤ n.choose 2) (f : Fresh (Fin n) m → ℝ) :
    avg (fun ω : Full n => f (initial h ω)) = avg f := by
  have he := avg_initial h (V:=Fin n) (by simp [lengthAll]) f
  refine Eq.trans ?_ (he.trans ?_) <;> congr 1 <;> exact Subsingleton.elim _ _

theorem avg_observed (h : L+t ≤ n.choose 2)
    (f : (ℕ → HitIndex P Q R n → Prop) → ℝ) :
    avg (fun ω : Full n => f (observed P Q R t L ω)) =
      avg (fun ω : Fresh (Fin n) (L+t) => f (onBand t L (failures P Q R n) (prefixBag ω))) := by
  rw [← avg_initial_fin h]
  congr 1
  funext ω
  apply congrArg f
  funext k
  unfold observed onBand
  split
  · rw [prefix_initial h ω (by omega)]
  · rfl

abbrev Experiment (n t L : ℕ) := Fresh (Fin n) (L+t) × (Fin t → Bool)

def translated (P Q R t L b : ℕ) [NeZero P] (x : Experiment n t L → ℕ → Graph (Fin n))
    (s : Experiment n t L × (Fin b → Bool)) :=
  shifted P Q R t L (heads s.2) (x s.1)

theorem shift_full (P Q R : ℕ) [NeZero P] (hp : 3 ≤ P) {ε : ℝ} (h : PathShift n t L b ε)
    (hL : L+t ≤ n.choose 2) :
    ∃ x : Experiment n t L → ℕ → Graph (Fin n), (∀ s, Monotone (x s)) ∧
      close ε (observed (n:=n) P Q R t L) (translated P Q R t L b x) := by
  obtain ⟨x,hx,hs⟩ := h
  refine ⟨fun s => x s.1 s.2, fun s => hx s.1 s.2, ?_⟩
  intro f hf
  rw [avg_observed hL,avg_product,avg_product]
  exact hs _ (invariant hp) f hf

theorem heads_le (σ : Fin b → Bool) : heads σ ≤ b := by
  simpa only [heads, card_univ, Fintype.card_fin] using
    (card_filter_le (univ : Finset (Fin b)) fun i => σ i = true)

private theorem heads_complement (σ : Fin b → Bool) :
    heads (fun i => !σ i) = b - heads σ := by
  have h := card_filter_add_card_filter_not (s:=univ) (fun i => σ i = true)
  simp only [card_univ, Fintype.card_fin, Bool.not_eq_true] at h
  unfold heads
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true]
  omega

theorem reverse_binomial (f : ℕ → ℝ) :
    avg (fun σ : Fin b → Bool => f (b - heads σ)) = fairMean b f := by
  let flip (σ : Fin b → Bool) := fun i => !σ i
  have hi : Function.Involutive flip := by intro σ; funext i; simp [flip]
  rw [fairMean, avg_equiv (fun σ => f (heads σ)) (hi.toPerm flip)]
  simp only [Function.Involutive.toPerm, Equiv.coe_fn_mk, flip, heads_complement]

end SparseColours.VectorLaw
