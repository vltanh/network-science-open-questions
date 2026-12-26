module

public import Checkerboards.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

namespace Checkerboards

variable {q a b s n : ℕ}

theorem half_even (x : ℕ) : halfProduct (2*x) = x*x := by
  unfold halfProduct
  congr 1 <;> omega

theorem half_odd (x : ℕ) : halfProduct (2*x+1) = x*(x+1) := by
  unfold halfProduct
  congr 1 <;> omega

theorem square (x : ℕ) :
    4*halfProduct x ≤ x^2 ∧ x^2 ≤ 4*halfProduct x + 1 := by
  rcases show x=2*(x/2) ∨ x=2*(x/2)+1 by omega with h | h
  · rw [h,half_even]
    constructor <;> nlinarith
  rw [h,half_odd]
  constructor <;> nlinarith

theorem floor_formula (t : ℕ) : halfProduct t = t^2 / 4 := by
  have := square t
  omega

theorem half_pos (h : 2 ≤ q) : 0 < halfProduct q := by
  rw [floor_formula]
  have := Nat.mul_le_mul h h
  rw [sq]
  omega

theorem max_product (h : a + b ≤ q) : a*b ≤ halfProduct q := by
  have sq' : 4*(a*b) ≤ (a+b)^2 := by
    rcases le_total a b with ab | ba
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ab
      nlinarith
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ba
    nlinarith
  have l : (a+b)^2 ≤ q^2 := by simpa only [sq] using Nat.mul_le_mul h h
  rw [floor_formula]
  omega

theorem pair_bound (h : a+b ≤ q) :
    4*q*(a*b) + (q-1)*((a+b)*(q-(a+b))) ≤ 4*halfProduct q*(a+b) := by
  by_cases e : a+b = q
  · rw [e,Nat.sub_self,mul_zero,mul_zero,add_zero]
    nlinarith [Nat.mul_le_mul_left q (max_product h)]
  have hq : 1 ≤ q := by omega
  have hd : 1 ≤ q-(a+b) := by omega
  have eq : (q-1)+1 = q := by omega
  have ed : q-(a+b)+(a+b) = q := by omega
  have lo : a+b ≤ (a+b)*(q-(a+b)) := by
    simpa only [mul_one] using Nat.mul_le_mul_left (a+b) hd
  have s : 4*(a*b) ≤ (a+b)^2 := by
    have := (square (a+b)).1
    have := max_product (q:=a+b) (a:=a) (b:=b) le_rfl
    omega
  have id : (q-1)*((a+b)*(q-(a+b))) + (a+b)*(q-(a+b)) =
      q*((a+b)*(q-(a+b))) := by rw [←add_one_mul,eq]
  have id' : q*((a+b)*(q-(a+b))) + q*(a+b)^2 = q^2*(a+b) := by
    calc
      _ = q*(a+b)*(q-(a+b)+(a+b)) := by ring
      _ = _ := by rw [ed]; ring
  nlinarith only [id,id',lo,Nat.mul_le_mul_left q s,
    Nat.mul_le_mul_right (a+b) (square q).2]

theorem interior (l : 0 < a) (r : a < q) : q-1 ≤ a*(q-a) := by
  have t : 1 ≤ q-a := by omega
  obtain ⟨u,h⟩ := Nat.exists_eq_add_of_le (show 1 ≤ a by omega)
  obtain ⟨v,e⟩ := Nat.exists_eq_add_of_le t
  have eq : q-1 = u+v+1 := by omega
  rw [eq,e,h]
  nlinarith

theorem minority (h : a ≤ n) : n*min a (n-a) ≤ 2*(a*(n-a)) := by
  have p : a+(n-a) = n := by omega
  rcases le_total a (n-a) with l | l
  · rw [min_eq_left l]
    nlinarith [congrArg (· * a) p,Nat.mul_le_mul_left a l]
  rw [min_eq_right l]
  nlinarith [congrArg (· * (n-a)) p,Nat.mul_le_mul_left (n-a) l]

theorem even_size (n : ℕ) (hn : 4 ≤ n) (he : n % 2 = 0) :
    n * halfProduct (n-1) = (n-2) * halfProduct n := by
  obtain ⟨k,h⟩ : ∃ k, n=2*(k+1) := ⟨n/2-1,by omega⟩
  rw [h,show 2*(k+1)-1=2*k+1 by omega,show 2*(k+1)-2=2*k by omega,half_odd,half_even]
  ring

theorem strict_gap (n : ℕ) (hn : 6 ≤ n) :
    4*n*halfProduct (n-1)*halfProduct (n-2) <
      4*(n-2)*(halfProduct n * halfProduct (n-2)) + (n-2)*(n-3)^2 := by
  by_cases he : n%2 = 0
  · have := even_size n (by omega) he
    have pos : 0 < (n-2)*(n-3)^2 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    nlinarith only [pos,congrArg (· * halfProduct (n-2)) this]
  obtain ⟨k,h⟩ : ∃ k, n=2*(k+3)+1 := ⟨n/2-3,by omega⟩
  rw [h,show 2*(k+3)+1-1=2*(k+3) by omega,show 2*(k+3)+1-2=2*(k+2)+1 by omega,
    show 2*(k+3)+1-3=2*(k+2) by omega,half_odd,half_even,half_odd]
  nlinarith

end Checkerboards
