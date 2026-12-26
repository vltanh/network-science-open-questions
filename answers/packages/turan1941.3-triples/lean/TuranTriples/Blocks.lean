module

public import TuranTriples.Union

@[expose] public section

namespace TuranTriples

open Finset

/-- All triples within a class and the arrows of a directed three-cycle. -/
def cycleRule (i j k : ℕ) : Bool :=
  (i == j && j == k) || (i == j && k == (i+1)%3) ||
    (j == k && i == (j+1)%3) || (i == k && j == (i+1)%3)

def cyclic (i j k : Fin 3) : Bool := cycleRule i j k

theorem two_block : Block 2 (4*2) := by
  let e : Rule (Fin 1) := fun _ _ _ => true
  refine ⟨Fin 1, inferInstance, inferInstance, e, ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩, ?_, ?_⟩
  · intro n f s he
    exact certify (d := 1) (ok := fun _ _ _ => false)
      (fun _ => 0) (fun _ _ => by decide)
      (fun _ hi _ hj _ hk hij hik hjk => False.elim
        ((by decide : true ≠ false) (he _ hi _ hj _ hk hij hik hjk)))
      (w := 1) (fun _ _ => by decide) (by decide +kernel)
  · rw [density_count, show count e = 1 by decide +kernel]
    norm_num

theorem three_block : Block 3 (4*3) := by
  refine ⟨Fin 3, inferInstance, inferInstance, cyclic,
    ⟨by decide +kernel,by decide +kernel⟩, ?_, ?_⟩
  · intro n f s he
    exact certify (d := 3) (ok := fun i j k => !cycleRule i j k)
      (fun i => (f i).val) (fun i _ => (f i).isLt)
      (fun _ hi _ hj _ hk hij hik hjk => congrArg Bool.not
        (he _ hi _ hj _ hk hij hik hjk))
      (w := 7) (fun i _ => (show ∀ x : Fin 3, (7 : ℕ).testBit x.val from by decide) (f i))
      (by decide +kernel)
  · rw [density_count, show count cyclic = 12 by decide +kernel]
    norm_num

theorem packed (a b c d : ℕ) :
    Pack (4*a+5*b+2*c+3*d)
      (4 * ((4*a+5*b+2*c+3*d : ℕ) : ℚ) - 64 * a * gain₅ - 8 * b * gain₆) := by
  have h := (((copies (by decide) four_block a).add
    (copies (by decide) five_block b)).add
    (copies (by decide) two_block c)).add (copies (by decide) three_block d)
  convert h using 1
  push_cast
  ring

theorem blocks (n a b c d : ℕ) (h : 0 < 4*a + 5*b + 2*c + 3*d) :
    Bound n (4*a + 5*b + 2*c + 3*d + 1) (ratio (4*a + 5*b + 2*c + 3*d) a b) := by
  apply ((packed a b c d).nonempty h).bound n h
  unfold ratio
  have hm : 0 < ((4*a+5*b+2*c+3*d : ℕ) : ℚ) := by exact_mod_cast h
  exact le_of_eq (mul_div_cancel₀ _ (pow_ne_zero 3 hm.ne')).symm


def rate : ℚ := 4 - 8 * gain₆ / 5

theorem uniform_block (m : ℕ) (hm : 4 ≤ m) :
    ∃ d : ℚ, Block m d ∧ d ≤ m * rate := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : 8 ≤ m
    · obtain ⟨d,hb,hd⟩ := ih (m-4) (by omega) (by omega)
      have hv : (4*4 - 64*gain₅) ≤ (4:ℚ)*rate := by norm_num [rate,gain₅,gain₆]
      have hq := add_le_add hd hv
      rw [← add_mul, ← Nat.cast_ofNat (R := ℚ) (n := 4), ← Nat.cast_add] at hq
      have hu := hb.add (by omega) four_block
      rw [Nat.sub_add_cancel hm] at hq hu
      exact ⟨_,hu,hq⟩
    have hr : m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨_,four_block,by norm_num [rate,gain₅,gain₆]⟩
    · exact ⟨_,five_block,by norm_num [rate,gain₆]⟩
    · exact ⟨_,four_block.add (by decide) two_block,by norm_num [rate,gain₅,gain₆]⟩
    · exact ⟨_,four_block.add (by decide) three_block,by norm_num [rate,gain₅,gain₆]⟩

theorem uniform (n m : ℕ) (hm : 4 ≤ m) :
    Bound n (m+1) ((4 - 8 * gain₆ / 5) / (m : ℚ)^2) := by
  obtain ⟨d,hb,hd⟩ := uniform_block m hm
  have hn : 0 < m := by omega
  apply hb.bound n hn
  refine hd.trans (le_of_eq ?_)
  unfold rate
  field_simp

end TuranTriples
