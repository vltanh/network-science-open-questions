module

public import LateClique.SmallProcess
public import LateClique.Clique

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {n d k : ℕ} {S : Finset (Fin n)} {G : Graph (Fin n)}

lemma small_reserved {V : Type} [Fintype V] {S : Finset V} {G : Graph V}
    (hk : 1 ≤ k) (hd : k ≤ d) (hs : #S = k)
    (hg : prepared d Sᶜ G) :
    run d (indicator (smallFinish d S)) (d*k/2) G = 1 := by
  have ha : active d Sᶜ G = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hx,h⟩ := mem_active.mp hx
    exact h.ne ((prepared_iff hg.1).mp hg x hx)
  have h : SmallState d S G := by
    refine ⟨hg.1.widen (subset_univ _),?_,?_,?_⟩
    · exact fun x hx y _ he => mem_compl.mp (hg.1.inside _ _ he) hx
    · rw [ha]; simp
    rw [ha]; simp
  have ht : deficit d univ G = d*k := by
    have he : deficit d univ G = deficit d Sᶜ G + d * #(Sᶜ)ᶜ := by
      exact hg.1.deficit_univ
    rw [he,hg.2,compl_compl,hs,zero_add]
  rw [(smallProcess (j := 0) S hs hk hd G h (by rw [ha]; simp) (by rw [ht])).1]
  simp [smallProb]

def smallEvent (n d k : ℕ) (G : Graph (Fin n)) : Prop :=
  disconnected G ∧ ∃ S : Finset (Fin n), #S = k ∧ smallFinish d S G

lemma small_reserved_event (hk : 1 ≤ k) (hd : k ≤ d) (hn : k < n) (hs : #S = k)
    (hg : prepared d Sᶜ G) :
    1 ≤ run d (indicator (smallEvent n d k)) (d*k/2) G := by
  rw [← small_reserved (G := G) hk hd hs (by convert! hg using 1; congr!)]
  apply run_mono
  intro J
  by_cases hJ : smallFinish d S J
  · have h : #S < #(univ : Finset (Fin n)) := by simpa [hs]
    obtain ⟨v,_,hv⟩ := exists_mem_notMem_of_card_lt_card h
    have he : smallEvent n d k J :=
      ⟨⟨S,card_pos.mp (by omega),⟨v,hv⟩,hJ.1⟩,S,hs,hJ⟩
    simp [indicator,hJ,he]
  simp [indicator,hJ]
  split <;> simp

lemma small_positions (hk : 1 ≤ k) (hd : k ≤ d) (hn : k < n)
    (he : Even (d*(n-k))) (T : Finset (Finset (Fin n))) (hcard : ∀ S ∈ T, #S = k) :
    (∑ S ∈ T, run d (indicator (prepared d Sᶜ)) (d * #Sᶜ / 2) emptyGraph) ≤
      process d (smallEvent n d k) := by
  let f (S : Finset (Fin n)) := indicator (prepared d Sᶜ)
  let v := d*(n-k)/2
  have hv : d*n/2 = v + d*k/2 := by
    have h : d*n = d*(n-k) + d*k := by rw [← mul_add,Nat.sub_add_cancel hn.le]
    rw [even_iff_two_dvd] at he
    dsimp [v]
    omega
  have hsum :
      (∑ S ∈ T, run d (indicator (prepared d Sᶜ)) (d * #Sᶜ / 2) emptyGraph) =
        run d (fun J => ∑ S ∈ T, f S J) v emptyGraph := by
    rw [run_sum]
    exact sum_congr rfl fun S hs => by rw [card_compl,Fintype.card_fin,hcard S hs]
  rw [hsum,process,Fintype.card_fin,hv,run_add]
  apply run_mono
  intro G
  by_cases ha : ∃ S ∈ T, prepared d Sᶜ G
  · obtain ⟨S,hs,hG⟩ := ha
    rw [sum_eq_single_of_mem S hs,show f S G = 1 by simp [f,indicator,hG]]
    · exact small_reserved_event hk hd hn (hcard S hs) hG
    intro W _ hw
    have hw' : ¬ prepared d Wᶜ G := fun H =>
      hw ((active_reserved (hk.trans hd) H).symm.trans (active_reserved (hk.trans hd) hG))
    simp [f,indicator,hw']
  push Not at ha
  have h (S) (hs : S ∈ T) : f S G = 0 := by simp [f,indicator,ha S hs]
  rw [sum_eq_zero h]
  exact (prob_bounds _ _ _ _).1

lemma small_cancel (hk : 1 ≤ k) (hn : 2*k ≤ n) {c P : ℝ} (hc : 0 < c)
    (h : c * n.choose k ≤ P * ((n:ℝ) * (log n)^(d-1))^k) :
    c / (2^k * (k.factorial:ℝ)) ≤ P * (log n)^(k*(d-1)) := by
  have hn0 : 0 < n := by omega
  have hf : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hmul := mul_le_mul_of_nonneg_left h
    (show 0 ≤ 2^k * (k.factorial:ℝ) by positivity)
  rw [mul_pow,← pow_mul,Nat.mul_comm (d-1) k] at hmul
  rw [div_le_iff₀ (by positivity)]
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (n:ℝ)^k)).mp
  exact (mul_le_mul_of_nonneg_left (choose_lower hn) hc.le).trans (by linarith)

/-- Lower bound for disconnection with a deficient clique. See `cor:smalllower`. -/
theorem smallLower (d k : ℕ) (hk : 1 ≤ k) (hd : k ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, Even (d*(n-k)) →
      c ≤ process (V := Fin n) d (fun G => disconnected G ∧
        ∃ S : Finset (Fin n), #S = k ∧ smallFinish d S G) *
          (Real.log n)^(k*(d-1)) := by
  obtain ⟨c,hc,N,hN⟩ := reservation d k (hk.trans hd)
  have hf : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  refine ⟨c/(2^k * (k.factorial:ℝ)),by positivity,max N (max (2*k) ⌈exp 1⌉₊),?_⟩
  intro n hn he
  obtain ⟨hn',hn''⟩ := max_le_iff.mp hn
  obtain ⟨hnk,hnl⟩ := max_le_iff.mp hn''
  have hlog : 0 ≤ log n := zero_le_one.trans (log_one hnl)
  apply small_cancel hk hnk hc
  let T := powersetCard k (univ : Finset (Fin n))
  have hcard : #T = n.choose k := by simp [T,card_powersetCard]
  have hs (S) (h : S ∈ T) : #S = k := (mem_powersetCard.mp h).2
  have hl := small_positions hk hd (by omega) he T hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hl (by positivity))
  rw [← hcard,sum_mul,mul_comm,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro S hS
  exact hN n hn' Sᶜ (by rw [compl_compl,hs S hS])
    (by rw [card_compl,Fintype.card_fin,hs S hS]; exact he)

end LateClique
