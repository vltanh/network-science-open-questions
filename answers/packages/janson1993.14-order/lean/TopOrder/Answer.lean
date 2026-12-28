module

public import TopOrder.Transform

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace TopOrder

set_option maxHeartbeats 850000 in
/-- Every determinant gives a strict lower bound for the corresponding limiting difference. See `thm:limit`. -/
theorem strictLimit (h e : ℕ → ℕ → ℝ) (a : ℕ → ℕ → ℕ → ℝ) (p : ℕ → ℝ)
    (ho : ordered (row 1) (h 1) (e 1))
    (hm : ∀ r, 1 ≤ r → minors (row r) (row (r+1)) (a r))
    (hd : ∀ r, 1 ≤ r → ∀ i ∈ row r, a r i i = 1)
    (hz : ∀ r, 1 ≤ r → ∀ i ∈ row r, ∀ j ∈ row r, i < j → a r i j = 0)
    (hr : ∀ r, 1 ≤ r → h (r+1) = act (row r) (a r) (h r))
    (hh : ∀ r, 1 ≤ r → ∀ i ∈ row (r+1), 0 < h (r+1) i)
    (he : ∀ r, 1 ≤ r → ∀ i ∈ row (r+1),
      0 < act (row r) (a r) (e r) i ∧ act (row r) (a r) (e r) i ≤ e (r+1) i)
    (hf : ∀ r, 1 ≤ r → ∀ i ∈ row (r+1), ∀ j ∈ row (r+1), i < j →
      0 < gap (act (row r) (a r) (e r)) (e (r+1)) i j)
    (hp : ∀ i, 1 ≤ i → Tendsto (fun r => h r i) atTop (𝓝 (p i)))
    (hq : ∀ i, 1 ≤ i → Tendsto (fun r => e r i) atTop (𝓝 1))
    (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) :
    p j < p i ∧ ∀ r, 2 ≤ r → j ≤ 2*r →
      0 < gap (h r) (e r) i j ∧ gap (h r) (e r) i j < p i-p j := by
  have step (r : ℕ) (h1 : 1 ≤ r) (ord : ordered (row r) (h r) (e r))
      (v : ℕ) (hv : v ∈ row (r+1)) (w : ℕ) (hw : w ∈ row (r+1)) (hlt : v < w) :
      0 < gap (h (r+1)) (e (r+1)) v w ∧
        (v ∈ row r → w ∈ row r → gap (h r) (e r) v w < gap (h (r+1)) (e (r+1)) v w) := by
    rw [hr r h1]
    exact propagate _ _ _ _ _ _ ord (hm r h1) (hd r h1) (hz r h1)
      (by rw [← hr r h1]; exact hh r h1) (he r h1) (hf r h1) v w hv hw hlt
  have ord (r : ℕ) (h1 : 1 ≤ r) : ordered (row r) (h r) (e r) := by
    induction r, h1 using Nat.le_induction with
    | base => exact ho
    | succ r h1 ih => exact fun v hv w hw hlt => (step r h1 ih v hv w hw hlt).1.le
  have hj : 1 ≤ j := hi.trans hij.le
  have grow (r : ℕ) (h1 : 1 ≤ r) (h2 : j ≤ 2*r) :
      gap (h r) (e r) i j < gap (h (r+1)) (e (r+1)) i j := by
    apply (step r h1 (ord r h1) i ?_ j ?_ hij).2 <;> simp only [row, mem_Icc] <;> omega
  have lim : Tendsto (fun r => gap (h r) (e r) i j) atTop (𝓝 (p i-p j)) := by
    simpa only [mul_one, one_mul, gap] using
      ((hp i hi).mul (hq j hj)).sub ((hq i hi).mul (hp j hj))
  have bounds (r : ℕ) (h1 : 2 ≤ r) (h2 : j ≤ 2*r) :
      0 < gap (h r) (e r) i j ∧ gap (h r) (e r) i j < p i-p j := by
    constructor
    · cases r with
      | zero => omega
      | succ r =>
        have ht : 1 ≤ r := by omega
        exact (step r ht (ord r ht) i (by simp only [row, mem_Icc]; omega)
          j (by simp only [row, mem_Icc]; omega) hij).1
    · apply lt_of_lt_of_le (grow r (by omega) h2)
      apply ge_of_tendsto lim
      filter_upwards [eventually_ge_atTop (r+1)] with n hn
      induction n, hn using Nat.le_induction with
      | base => exact le_rfl
      | succ n hn ih => exact ih.trans (grow n (by omega) (by omega)).le
  obtain ⟨left, right⟩ := bounds (j+2) (by omega) (by omega)
  exact ⟨sub_pos.mp (left.trans right), bounds⟩

/-- A finite enclosure from domination of increments. See `lem:enclosure`. -/
theorem enclosure (h e : ℕ → ℝ) (p : ℝ) (r : ℕ)
    (hd : ∀ m, r ≤ m → h m ≤ h (m+1) ∧ h (m+1)-h m ≤ e (m+1)-e m)
    (hh : Tendsto h atTop (𝓝 p)) (he : Tendsto e atTop (𝓝 1)) :
    h r ≤ p ∧ p ≤ h r+(1-e r) := by
  have bounds (m : ℕ) (hm : r ≤ m) : h r ≤ h m ∧ h m-e m ≤ h r-e r := by
    induction m, hm using Nat.le_induction with
    | base => exact ⟨le_rfl, le_rfl⟩
    | succ m hm ih =>
      exact ⟨ih.1.trans (hd m hm).1, by linarith only [ih.2, (hd m hm).2]⟩
  have hi : p-1 ≤ h r-e r := le_of_tendsto (hh.sub he) <|
    (eventually_ge_atTop r).mono fun m hm => (bounds m hm).2
  exact ⟨ge_of_tendsto hh ((eventually_ge_atTop r).mono fun m hm => (bounds m hm).1),
    by linarith⟩

end TopOrder
