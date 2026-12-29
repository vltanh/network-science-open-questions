module

public import LateClique.Completion

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {V : Type} [Fintype V] {d : ℕ} {U : Finset V} {G J : Graph V} {x y : V}
variable {B : ℝ}

def price (B : ℝ) (r : ℕ) : ℝ := if r = 0 then 0 else B^(r-1)

def weight (B : ℝ) (d : ℕ) (G : Graph V) (v : V) : ℝ := price B (d - deg G v)

/-- Total weight of the residual degrees inside U. -/
def potential (B : ℝ) (d : ℕ) (U : Finset V) (G : Graph V) : ℝ :=
  ∑ v ∈ U, weight B d G v

lemma price_nonneg (hB : 1 ≤ B) (r : ℕ) : 0 ≤ price B r := by
  have : 0 < B := by linarith
  unfold price
  split <;> positivity

lemma price_pos (hB : 1 ≤ B) {r : ℕ} (hr : 0 < r) : 1 ≤ price B r := by
  simp only [price,ite_eq_right hr.ne']
  exact one_le_pow₀ hB

lemma weight_nonneg (hB : 1 ≤ B) (d : ℕ) (G : Graph V) (v : V) :
    0 ≤ weight B d G v := price_nonneg hB _

lemma potential_active (B : ℝ) (d : ℕ) (U : Finset V) (G : Graph V) :
    potential B d U G = ∑ v ∈ active d U G, weight B d G v := by
  unfold potential active
  rw [sum_filter]
  apply sum_congr rfl
  intro v _
  split
  · rfl
  · rename_i h
    simp [weight,price,Nat.sub_eq_zero_of_le (not_lt.mp h)]

lemma potential_lower (hB : 1 ≤ B) (d : ℕ) (U : Finset V) (G : Graph V) :
    (#(active d U G) : ℝ) ≤ potential B d U G := by
  rw [potential_active]
  simpa using (sum_le_sum (s := active d U G) (f := fun _ => (1 : ℝ))
    (g := weight B d G) (fun v hv => price_pos hB (Nat.sub_pos_of_lt (mem_active.mp hv).2)))

lemma potential_one (hB : 1 ≤ B) (hr : 0 < deficit d U G) :
    1 ≤ potential B d U G := by
  have ha : 1 ≤ #(active d U G) := by
    by_contra! h
    have h0 : #(active d U G) = 0 := by omega
    have h1 := (active_bounds d U G).2
    rw [h0,mul_zero] at h1
    omega
  exact (show (1:ℝ) ≤ #(active d U G) by exact_mod_cast ha).trans (potential_lower hB _ _ _)

lemma potential_empty (B : ℝ) (hd : 0 < d) (U : Finset V) :
    potential B d U emptyGraph = #U * B^(d-1) := by
  simp [potential,weight,price,hd.ne']

lemma price_drop (hB : 1 ≤ B) {r : ℕ} (hr : 0 < r) :
    (1-1/B) * price B r ≤ price B r - price B (r-1) := by
  have hB0 : 0 < B := by linarith
  rcases r with _|(_|r)
  · omega
  · simp [price]
    positivity
  · simp [price,pow_succ]
    field_simp
    linarith

lemma potential_drop (hB : 1 ≤ B) (hs : Simple G) (he : (x,y) ∈ options d U G) :
    (1-1/B)*(weight B d G x + weight B d G y) ≤
      potential B d U G - potential B d U (link G x y) := by
  obtain ⟨hx,hy,hne,hm⟩ := mem_options.mp he
  have hr : ¬ G y x := fun h' => hm (hs.2 _ _ h')
  have h := endpoint_sum (weight B d (link G x y)) (weight B d G) hx.1 hy.1 hne
    (fun v hv hw => by simp only [weight,deg_link_other G hv hw])
  have h' := endpoint_sum (weight B d G) (weight B d G) hx.1 hy.1 hne (fun _ _ _ => rfl)
  unfold potential
  rw [h,h']
  have hx1 := price_drop hB (Nat.sub_pos_of_lt hx.2)
  have hy1 := price_drop hB (Nat.sub_pos_of_lt hy.2)
  unfold weight
  rw [deg_link hne hm,link_comm G x y,deg_link hne.symm hr,Nat.sub_add_eq,Nat.sub_add_eq]
  linarith

lemma reciprocal_tangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : b ≤ a)
    (k : ℕ) : 1 + k * ((a-b)/a) ≤ (a/b)^k := by
  have h1 : 0 ≤ (a-b)/a := div_nonneg (by linarith) ha.le
  apply (one_add_mul_le_pow (by linarith : -2 ≤ (a-b)/a) k).trans
  apply pow_le_pow_left₀ (by linarith)
  field_simp
  nlinarith [sq_nonneg (a-b)]

lemma loss_nonneg (hB : 1 ≤ B) : 0 ≤ 1-1/B :=
  sub_nonneg.mpr ((div_le_iff₀ (by linarith : 0 < B)).mpr (by linarith))

lemma weight_count (hB : 1 ≤ B) (hs : Simple G) (d : ℕ) (U : Finset V) :
    2*((#(active d U G):ℝ)-d)*potential B d U G ≤
      ∑ p ∈ options d U G, (weight B d G p.1 + weight B d G p.2) := by
  rw [sum_add_distrib,sum_option_snd hs, ← two_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [potential_active,mul_sum,sum_options]
  apply sum_le_sum
  intro v hv
  dsimp only
  rw [sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (weight_nonneg hB _ _ _)
  rw [sub_le_iff_le_add]
  exact_mod_cast card_partners hv

lemma total_drop (hB : 1 ≤ B) (hs : Simple G) (d : ℕ) (U : Finset V) :
    2*(1-1/B)*((#(active d U G):ℝ)-d)*potential B d U G ≤
      ∑ p ∈ options d U G,
        (potential B d U G - potential B d U (link G p.1 p.2)) := by
  have hc := mul_le_mul_of_nonneg_left (weight_count hB hs d U) (loss_nonneg hB)
  rw [mul_sum] at hc
  apply le_trans (le_trans (le_of_eq (by ring)) hc)
  apply sum_le_sum
  rintro ⟨x,y⟩ he
  exact potential_drop hB hs he

lemma potential_gain (hB : 1 ≤ B) (hs : Simple G) (hr : 2 < deficit d U G) (k : ℕ) :
    (#(options d U G):ℝ) + 2*k*(1-1/B)*((#(active d U G):ℝ)-d) ≤
      ∑ p ∈ options d U G, (potential B d U G / potential B d U (link G p.1 p.2))^k := by
  let L := potential B d U G
  let F := options d U G
  let M (p : V × V) := potential B d U (link G p.1 p.2)
  have hL : 0 < L := by
    have h := potential_one hB (show 0 < deficit d U G by omega)
    unfold L
    linarith
  have h1 (p : V × V) (hp : p ∈ F) :
      1 + k*((L - M p)/L) ≤ (L/M p)^k := by
    obtain ⟨x,y⟩ := p
    have hr' : 0 < deficit d U (link G x y) := by
      have := deficit_link hs hp
      omega
    have hM : 0 < M (x,y) := lt_of_lt_of_le zero_lt_one (potential_one hB hr')
    have hx := mul_nonneg (loss_nonneg hB)
      (add_nonneg (weight_nonneg hB d G x) (weight_nonneg hB d G y))
    have hu := hx.trans (potential_drop hB hs hp)
    exact reciprocal_tangent hL hM (sub_nonneg.mp hu) k
  apply le_trans _ (sum_le_sum h1)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum]
  apply add_le_add le_rfl
  simp only [div_eq_mul_inv (L - M _), ← sum_mul]
  have hg : 2*(1-1/B)*((#(active d U G):ℝ)-d)*L ≤
      ∑ p ∈ F, (L - M p) := total_drop hB hs d U
  have hh := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hg (inv_nonneg.mpr hL.le)) (Nat.cast_nonneg (α := ℝ) k)
  rw [mul_assoc _ L, mul_inv_cancel₀ hL.ne',mul_one] at hh
  linarith

end LateClique
