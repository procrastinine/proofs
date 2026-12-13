module

public import Quench.Potts.Rectangles.FirstLimit

/-!
# Excluding additional low eigenstates on rings of either parity
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Matrix

variable {Q : ℕ} [NeZero Q] {n : ℕ} {l : ℝ} {P : Bulk l}
  (D : Calibrated (Fin Q) P) (S : RowSpectrum (Fin Q) n)
  {x₀ x₁ b t K ε : ℝ} {r : ℕ}

namespace Calibrated

include D

theorem first_term (hQ : 2 ≤ Q) (hn : 0 < n) (i : Fin n → Fin Q)
    (hi : (S.line i).energy = ringFirst (Fin Q) n) (t x₁ : ℝ) :
    (if 0 < (S.line i).gap (ringVacuum (Fin Q) n) l then exp (t*(x₁-S.scaled P i)) else 0) =
      exp (t*(x₁-firstRate (Fin Q) l n)) := by
  have hv := velocity_pos D.ang D.acute
  have he : 0 < (S.line i).gap (ringVacuum (Fin Q) n) l := by
    rw [RowLine.gap,hi]
    exact div_pos (sub_pos.mpr (S.first_index hQ hn).1) hv
  rw [ite_eq_left he,RowSpectrum.scaled,D.rate_eq,hi,firstRate]

theorem three_terms (hQ : 2 ≤ Q) (hn : 0 < n) {i j k : Fin n → Fin Q}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (hi : (S.line i).energy = ringFirst (Fin Q) n)
    (hj : (S.line j).energy = ringFirst (Fin Q) n)
    (hk : 0 < (S.line k).gap (ringVacuum (Fin Q) n) l) (x₁ t : ℝ) :
    2 * exp (t*(x₁-firstRate (Fin Q) l n)) + exp (t*(x₁-S.scaled P k)) ≤
      excitedTrace (Fin Q) P x₁ n t := by
  rw [D.excited_sum S]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ {k,i,j})
    (fun a _ _ => by split <;> positivity))
  rw [sum_insert (by simp [hki,hkj]),sum_insert (by simp [hij]),sum_singleton,
    D.first_term S hQ hn i hi,D.first_term S hQ hn j hj,ite_eq_left hk]
  exact le_of_eq (by ring)

end Calibrated

include D in
theorem Isolated.remaining (I : Isolated (Fin Q) P x₀ x₁ b)
    (hh : BoundedHeat (Fin Q) l)
    (hc : ∀ᶠ n : ℕ in atTop, Even n → ∀ S : RowSpectrum (Fin Q) n, S.lowCount P b = 2)
    (hQ : 2 ≤ Q) {d : ℝ} (hd : d < b) :
    ∀ᶠ n : ℕ in atTop, ∀ (S : RowSpectrum (Fin Q) n) (i j : Fin n → Fin Q),
      i ≠ j → (S.line i).energy = ringFirst (Fin Q) n →
      (S.line j).energy = ringFirst (Fin Q) n →
      ∀ k, k ≠ i → k ≠ j → 0 < (S.line k).gap (ringVacuum (Fin Q) n) l → d < S.scaled P k := by
  obtain ⟨U,_,hu⟩ := I.resolved D hh hc
  have ht := (Heat.vanish hd).const_mul (U*exp b)
  rw [mul_zero] at ht
  obtain ⟨t,ht₀,ht'⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))).exists
  let E := exp (t*(x₁-d))
  have hE : 0 < E := exp_pos _
  have he : U * exp (b - t*(b-x₁)) < 1/2 * E := by
    refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_right ht' hE)
    unfold E
    rw [mul_assoc U,← exp_add,mul_assoc U,← exp_add]
    congr 2
    ring
  have h := (((I.first_limit D hh hc hQ (by decide)).const_sub x₁).const_mul t).rexp
  rw [sub_self,mul_zero,exp_zero] at h
  filter_upwards [eventually_gt_atTop 0,hu t ht₀,
    h.eventually (lt_mem_nhds (show 1-E/4 < 1 by linarith))] with n hn h₁ h₂
  intro S i j hij hi hj k hki hkj hk
  by_contra! hv
  have h₃ : E ≤ exp (t*(x₁-S.scaled P k)) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_left hv _) (by linarith))
  have h₄ := (abs_le.mp h₁).2
  rw [Nat.cast_ofNat] at h₄
  linarith [D.three_terms S hQ hn hij hki hkj hi hj hk x₁ t]

end Quench.Potts
end
