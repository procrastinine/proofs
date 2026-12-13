import Gacs.CoherentCost

/-!
# Probability of many discrepancies along one possible walk

The final slope depends on the length group. Larger operations are all
put in its last bin. The number of tests on a single walk, as opposed to
the volume of the whole surrounding region, bounds the score jump even
for these operations.
-/

open Real Gacs.Toom Gacs.Smooth Gacs.Hybrid.Power

noncomputable section

namespace Gacs.Hybrid.Coherent

variable {Ω : Type*} {r : RecordBound Pt Ω} {p ρ : ℝ} {B K J L : ℕ}

theorem first (h : Tail r p ρ) (hρ : 0 ≤ ρ) (hL : 1 ≤ L) (x : Pt) :
    r.amp (Dense r x L 1) ∅ ∅ ≤ (3*L:ℝ)^3 * ρ := by
  refine dense_one r hρ ?_ hL x
  intro V
  rw [charge_test r]
  have hk (a : Pt) : ∑ o ∈ r.bin V ∅ 0 with o ∈ r.near a, r.b o ≤ ρ := by
    have hb := h.bound a 1 le_rfl
    rw [Nat.cast_one, Real.one_rpow, div_one] at hb
    refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => r.nonneg i)).trans hb
    intro i hi
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨h₂, ((Finset.mem_filter.mp h₁).2.2).trans_le (h.enough V i)⟩
  simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul V
    (fun a => ∑ o ∈ r.bin V ∅ 0 with o ∈ r.near a, r.b o) ρ (fun a _ => hk a)

theorem cover_entropy (h : Tail r p ρ) (hB : 2 ≤ B) (hK : 1 ≤ K)
    (hJ : L+1 ≤ B^J) (x : Pt) :
    (cover h hB hK hJ x).entropy (64*13*B) (J+1) ≤
      L/(64*B:ℝ) + L * coeff B K 0 * (B+1:ℝ) := by
  have hn : 0 < ((reach L x).card:ℝ) := by exact_mod_cast Finset.card_pos.mpr (reach_nonempty L x)
  unfold Cover.entropy
  apply add_le_add
  · change log ((reach L x).card:ℝ) / _ ≤ _
    have h₁ := log_le_log hn
      (show ((reach L x).card:ℝ) ≤ 13^L by exact_mod_cast card_reach_le L x)
    rw [Real.log_pow] at h₁
    have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<13)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h₃ : log ((reach L x).card:ℝ) ≤ L*13 :=
      h₁.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    exact (mul_le_mul_of_nonneg_right h₃ (by positivity : (0:ℝ) ≤ 64*B)).trans_eq (by ring)
  · refine le_trans (Finset.sum_le_sum ?_) (sum_loss hB hK L (le_refl 0) (J+1))
    intro j _
    let S := walkCover L (radius B K j) x
    have he : S.Nonempty := ⟨_,pick_mem L x (radius_pos B hK j) ∅⟩
    have hp : 0 < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr he
    have ha := log_le_log hp (count_cost hB hK L j x)
    rw [Real.log_exp, mul_comm (Power.slope B (j+1))] at ha
    change log (S.card:ℝ)/Power.slope B (j+1) ≤ _
    rw [div_le_iff₀ (slope_pos hB _)]
    simpa only [loss, coeff, mul_zero, add_zero] using ha

theorem combined_cost (h : Tail r p ρ) (hB : 2 ≤ B) (hK : 1 ≤ K)
    (hJ : L+1 ≤ B^J) (x : Pt) (hc : 1732 * (64*B:ℝ) * (K*ρ*growth B) ≤ 1)
    (hk : 16 * B * coeff B K 0 * (B+1:ℝ) ≤ 1) :
    1732 * L * (K*ρ*growth B) + (cover h hB hK hJ x).entropy (64*13*B) (J+1) ≤
      3*L/(32*B:ℝ) := by
  apply (add_le_add_right (cover_entropy h hB hK hJ x) _).trans
  have h₁ := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) L)
  have h₂ := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) L)
  have hb : 0 < (B:ℝ) := by positivity
  field_simp
  linarith

def decay (B : ℕ) := exp (-1/(8*(B:ℝ)^2))

theorem decay_range (hB : 2 ≤ B) : 0 < decay B ∧ decay B < 1 := by
  exact ⟨exp_pos _,Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity))⟩

theorem scale_limit (hB : 16 ≤ B) (j : ℕ) : length B 1 j + 1 ≤ B^(j+2) := by
  unfold Power.length
  rw [pow_succ B (j+1), mul_one]
  have h₁ := Nat.mul_le_mul_left (B^(j+1)) hB
  have h₂ : 0 < B^(j+1) := by positivity
  omega

theorem exponent (hB : 16 ≤ B) (j : ℕ) :
    exp (Power.slope B (j+2+1) * (3*length B 1 j/(32*B:ℝ) - (B^j:ℕ))) ≤
      (decay B ^ j)^2 := by
  unfold decay
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
  rw [Power.slope, Power.length]
  push_cast
  rw [pow_add (B:ℝ) j 2, pow_succ (B:ℝ) j]
  field_simp
  linarith

variable [Fintype Ω] [DecidableEq Ω] {w : Wiring (ℤ × ℤ) Bool Ω (fun _ => necStep)}
  (e : Experiment w (fun _ => true))

theorem dense (h : Tail e.records p ρ)
    (hB : 16 ≤ B) (hb : growth B ≤ (B:ℝ)^p) (hp : 1 < p) (hρ : 0 ≤ ρ)
    (hK : 1 ≤ K) (hc : 1732*(64*B:ℝ)*(K*ρ*growth B) ≤ 1)
    (hk : 16 * B * coeff B K 0 * (B+1:ℝ) ≤ 1) (j : ℕ) (x : Pt) :
    ‖select (Dense e.records x (length B 1 j) (B^j)) e.output‖ ≤ decay B ^ j := by
  let L := length B 1 j
  let J := j+2
  have h₂ : 2 ≤ B := by omega
  have hL : 1 ≤ L := Nat.succ_le_of_lt (by unfold L Power.length; positivity)
  have hJ : L+1 ≤ B^J := scale_limit hB j
  let C := cover h h₂ hK hJ x
  have hg := growth_pos B
  have hsmall : K*ρ*growth B ≤ 1 := by
    have hh : 1 ≤ 1732*(64*B:ℝ) := by
      have : 16 ≤ (B:ℝ) := by exact_mod_cast hB
      linarith
    exact le_trans (le_mul_of_one_le_left (by positivity) hh) hc
  have hs : 0 < Power.slope B (J+1) := slope_pos h₂ _
  have ha : ∀ o < w.n, C.level o < J+1 ∧ Power.slope B (J+1) ≤ C.t (C.level o) := by
    intro o _
    have hh : C.level o ≤ J := layer_le ..
    exact ⟨Nat.lt_succ_of_le hh,C.anti hh⟩
  apply le_of_sq_le_sq _ (pow_nonneg (decay_range h₂).1.le _)
  let b := 1732 * L * (K*ρ*growth B)
  have hsum : ∀ i ∈ C.family, ∑ o ∈ Finset.range w.n,
      Scores.toll C (down h B K J) (up h B K J) o i ≤ b :=
    fun i hi => total h h₂ hb hp hρ hK hsmall hL hJ x hi
  have he := e.score_bound C (fun _ _ => rfl)
    (by positivity : 0 < (64*13*B:ℝ)) (reach_nonempty L x) hs ha
    (down h B K J) (up h B K J) (fun o _ => (weights h hK B J o).1)
    (fun o _ => (weights h hK B J o).2.1) (by
      intro o ho
      have hh : e.records.b o = e.c.cost o := by simp [Experiment.records,ho]
      rw [← hh]
      exact (weights h hK B J o).2.2.le)
    hsum (Dense e.records x L (B^j)) (l := B^j) (fun _ h => h)
  refine he.trans (le_trans ?_ (exponent hB j))
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub
    (combined_cost h h₂ hK hJ x hc hk) le_rfl) hs.le)

end Gacs.Hybrid.Coherent
