import Kpz.YangianEnergy.ApproxEnds
import Kpz.ThermalState.StripDecay

/-!
# Connected thermal correlations across a seam

A change of Gibbs weight moves a periodic connected correlation to
the open chain. Centre the first observable in the periodic state
before making the change. The multiplier and the imaginary-time
insertion can be approximated in the same end strips.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Yangian Kpz.ThermalState
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.Yangian.Periodic

namespace Seam

variable {d n : ℕ} [NeZero d] {h : Two d} {K t : ℝ}
    {X A : Obs d (n+1)} (hL : 4 ≤ n+1)

lemma covariance_identity {H O : Obs d (n+1)} (hh : Hᴴ = H) (ho : Oᴴ = O) :
    connected H 1 X A =
      gibbs H 1 (weight H (-1) * weight O 1) *
      connected O 1 ((weight O (-1) * weight H 1) * ThermalState.centered H 1 X) A := by
  let Z := ThermalState.centered H 1 X
  have hz : gibbs H 1 Z = 0 := by
    unfold Z
    rw [ThermalState.centered,
      gibbs_sub, gibbs_smul, gibbs_one _ _ hh, mul_one, sub_self]
  let R := weight O (-1) * weight H 1
  let z := gibbs H 1 (weight H (-1) * weight O 1)
  have he (B : Obs d (n+1)) : z * gibbs O 1 (R * B) = gibbs H 1 B := by
    unfold z R
    rw [gibbs, gibbs, gibbs, ← Matrix.mul_assoc, weight_mul_neg, one_mul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, weight_mul_neg, one_mul, ← partition]
    have hp := partition_ne_zero H 1 hh
    have hq := partition_ne_zero O 1 ho
    field_simp
  rw [← gibbs_centered_mul]
  change gibbs H 1 (Z * A) = z * connected O 1 (R * Z) A
  rw [connected, Matrix.mul_assoc, mul_sub, he, ← mul_assoc, he, hz, zero_mul, sub_zero]

def covarianceCost (K : ℝ) := factor K 1 * (3*stripCost K + 1)

lemma covarianceCost_pos (K : ℝ) : 0 < covarianceCost K := by
  have := stripCost_pos K
  unfold covarianceCost factor
  positivity

omit [NeZero d] in
lemma mean_evolution {H W : Obs d n} (hc : Commute H W) (A : Obs d n) (β t : ℝ) :
    gibbs H β (imaginary W t A) = gibbs H β A := by
  rw [imaginary, Matrix.mul_assoc,
    gibbs_cycle H _ _ β (commute_weight W (-t) hc.symm).symm,
    Matrix.mul_assoc, weight_mul_neg, Matrix.mul_one]

theorem adjusted_estimate {w : Two d} (hw : ‖w‖ ≤ K)
    (hc : Commute (hamiltonian hL h) (hamiltonian hL w))
    (hh : hᴴ = h) (hk : ‖h‖ ≤ K) (ht : |t| ≤ 1) (hx : endsOnly 1 X) :
    let H := hamiltonian hL h
    EndEstimate (adjustment hL h 1 (n+1) * ThermalState.centered H 1 (imaginary (hamiltonian hL w) t X))
      (covarianceCost K * ‖X‖) := by
  intro H p hp
  let R := adjustment hL h 1
  let Y := imaginary (partialEnergy (link hL w) (p+1)) t X
  let F := factor K 1
  let U := stripCost K
  have hf : 0 < F := by unfold F factor; positivity
  have hu : 0 < U := stripCost_pos _
  have hR := (adjustment_estimate hL h hk 1 le_rfl).1
  obtain ⟨hP,hD⟩ := adjustment_estimate hL h hk 1 (Nat.succ_le_succ hp)
  obtain ⟨hy,hb,hd⟩ := imaginary_strip hL hw ht hx hp
  let z := gibbs H 1 X
  let W := Y - z • 1
  have hz : ‖z‖ ≤ ‖X‖ := norm_gibbs_le _ _ _ (hamiltonian_star hL hh)
  have hw : ‖W‖ ≤ (2*U+1) * ‖X‖ := by
    refine (norm_sub_le Y (z • 1)).trans ?_
    rw [norm_smul, norm_one, mul_one, add_mul, one_mul]
    exact add_le_add hb hz
  have h₁ : ‖R (p+1)‖ ≤ F := hP
  have h₂ : ‖R (n+1) - R (p+1)‖ ≤ F * (1/2)^p :=
    hD.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)) hf.le)
  refine ⟨R (p+1) * W, (adjustment_local hL h 1 (p+1)).mul
    (hy.sub (Avoid.one.smul z)), ?_, ?_⟩
  · refine (norm_mul_le _ _).trans ((mul_le_mul h₁ hw (norm_nonneg _) hf.le).trans ?_)
    change F * ((2*U+1) * ‖X‖) ≤ F * (3*U+1) * ‖X‖
    rw [← mul_assoc]
    gcongr
    linarith
  · have he : ThermalState.centered H 1 (imaginary (hamiltonian hL w) t X) = imaginary (hamiltonian hL w) t X - z • 1 := by
      unfold H
      rw [ThermalState.centered, mean_evolution hc]
    have he' : R (n+1) * (imaginary (hamiltonian hL w) t X - z • 1) - R (p+1) * W =
        R (n+1) * (imaginary (hamiltonian hL w) t X - Y) + (R (n+1) - R (p+1)) * W := by
      unfold W
      rw [Matrix.sub_mul, ← add_sub_assoc, ← Matrix.mul_add, sub_add_sub_cancel]
    rw [he]
    change ‖R (n+1) * _ - R (p+1) * W‖ ≤ _
    rw [he']
    refine (norm_add_le _ _).trans ((add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul hR hd (norm_nonneg _) hf.le))
      ((norm_mul_le _ _).trans (mul_le_mul h₂ hw (norm_nonneg _) (by positivity)))).trans_eq ?_)
    unfold covarianceCost F U
    ring

end Seam
end Kpz.Yangian.Periodic
