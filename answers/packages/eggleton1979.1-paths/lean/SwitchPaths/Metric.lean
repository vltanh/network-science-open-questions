module

public import SwitchPaths.Layers

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SwitchPaths

variable {I X : Type} [Fintype I]

theorem count_steps (d : I → ℕ) (k : ℕ) (eq : load d = k) :
    ∀ n : I → ℕ, Walk Move k n (n + d) := by
  induction k generalizing d with
  | zero =>
    intro n
    rw [(load_zero d).mp eq, add_zero, Walk]
  | succ t ih =>
    have nz : d ≠ 0 := fun z => by rw [(load_zero _).mpr z] at eq; omega
    obtain ⟨b, r, hb, split, cap⟩ := layer d t nz eq.le
    have lo : load d ≤ load r + 1 := increment hb (fun i => by
      rw [split, Pi.add_apply, Nat.add_comm])
    have he : load r = t := by omega
    intro n
    rw [split, ← add_assoc]
    exact ⟨n + b, ⟨b, hb, .inl rfl⟩, ih r he (n + b)⟩

/-- A shortest walk for increments of a single sign. See `thm:schedule`. -/
theorem schedule (d : I → ℕ) :
    ∀ n : I → ℕ, Walk Move (load d) n (n + d) := by
  exact count_steps d _ rfl

theorem append {S : Type} {G : S → S → Prop} {k l : ℕ} {a b c : S}
    (p : Walk G k a b) (q : Walk G l b c) : Walk G (k + l) a c := by
  induction k generalizing a with
  | zero =>
    change a = b at p
    rwa [p, zero_add]
  | succ k ih =>
    obtain ⟨z, step, w⟩ := (show ∃ z, G a z ∧ Walk G k z b from p)
    rw [Nat.succ_add]
    exact ⟨z, step, ih w⟩

theorem reverse {k : ℕ} {n m : I → ℕ} (p : Walk Move k n m) : Walk Move k m n := by
  induction k generalizing n with
  | zero => exact Eq.symm (show n = m from p)
  | succ k ih =>
    obtain ⟨z, ⟨b, hb, alt⟩, w⟩ := (show ∃ z, Move n z ∧ Walk Move k z m from p)
    exact append (ih w) (show Walk Move 1 z n from
      ⟨n, ⟨b, hb, alt.symm⟩, rfl⟩)

/-- Meet at the coordinatewise maximum. See `thm:geodesic`. -/
theorem geodesic (n m : I → ℕ) :
    Walk Move (cost n m) n m := by
  have e : n + (m - n) = m + (n - m) := by
    funext i
    simp only [Pi.add_apply, Pi.sub_apply]
    omega
  have p := schedule (m - n) n
  rw [e] at p
  exact append p (reverse (schedule (n - m) m))

theorem walk_coordinates {R : Side I X → Side I X → Prop} (h : Rules R)
    {k : ℕ} {n : I → ℕ} {v : Stock I X} :
    Walk (Adj R) k (display X n) v ↔ ∃ m, v = display X m ∧ Walk Move k n m := by
  induction k generalizing n with
  | zero =>
    simp only [Walk]
    exact ⟨fun e => ⟨n, e.symm, rfl⟩, fun ⟨_, eq, e⟩ => by rw [eq, e]⟩
  | succ t ih =>
    constructor
    · rintro ⟨z, s, w⟩
      obtain ⟨r, rfl, step⟩ := (coordinates h n z).mp s
      obtain ⟨m, eq, tail⟩ := ih.mp w
      exact ⟨m, eq, r, step, tail⟩
    · rintro ⟨m, eq, z, s, w⟩
      exact ⟨display X z, (coordinates h _ _).mpr ⟨z, rfl, s⟩, ih.mpr ⟨m, eq, w⟩⟩

/-- The displays constitute the entire connected component. See `thm:component`. -/
theorem component {R : Side I X → Side I X → Prop} (h : Rules R)
    (n : I → ℕ) (v : Stock I X) :
    (∃ t, Walk (Adj R) t (display X n) v) ↔ ∃ m, v = display X m := by
  constructor
  · rintro ⟨k, w⟩
    obtain ⟨m, eq, _⟩ := (walk_coordinates h).mp w
    exact ⟨m, eq⟩
  · rintro ⟨m, eq⟩
    exact ⟨_, (walk_coordinates h).mpr ⟨m, eq, geodesic n m⟩⟩

/-- Exact minimum number of replacements between displays. See `thm:distance`. -/
theorem distance {R : Side I X → Side I X → Prop} (h : Rules R)
    (n m : I → ℕ) :
    IsLeast {t : ℕ | Walk (Adj R) t (display X n) (display X m)} (cost n m) := by
  refine ⟨(walk_coordinates h).mpr ⟨m, rfl, geodesic n m⟩, ?_⟩
  intro k w
  obtain ⟨r, eq, p⟩ := (walk_coordinates h (k := k) (n := n) (v := display X m)).mp w
  obtain rfl := display_inj X eq
  exact lower p

end SwitchPaths
