import Kpz.YangianEnergy.SeamCanonical
import Kpz.YangianEnergy.FieldInsertion
import Kpz.YangianEnergy.TiltedVariance

/-!
# Spatial decay with one total charge

The total charge commutes with the Hamiltonian. The seam observable
and the charge both have zero expectation, so that a field derivative
does not leave a disconnected contribution at the seam.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Yangian Kpz.ThermalState
open scoped Matrix.Norms.L2Operator

namespace Kpz.Yangian.Periodic

open Kpz.ThermalHierarchy

variable {d n : ℕ} [NeZero d] {H Q X A : Obs d n} {b : ℝ}

open Seam

theorem seam_charge (d : ℕ) [NeZero d] {h q : Two d} (hh : hᴴ = h) (hq : qᴴ = q) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ {n r : ℕ} (hL : 4 ≤ n+1) {X A : Obs d (n+1)},
        endsOnly 1 X → 2*(2*r) ≤ n+1 → 1 ≤ r →
        Before (n+1-2*r) A → After (2*r) A →
        Commute (hamiltonian hL h) (hamiltonian hL q) →
        gibbs (hamiltonian hL h) 1 (hamiltonian hL q) = 0 →
        gibbs (hamiltonian hL h) 1 X = 0 →
        ‖canonical (hamiltonian hL h) A (hamiltonian hL q * X)‖ ≤
          C * ρ^r * (1+‖hamiltonian hL q‖^2) * ‖X‖ * ‖A‖ := by
  let K := ‖h‖ + ‖q‖
  have hk : 0 ≤ K := by unfold K; positivity
  have hk' : ‖h‖ ≤ K := le_add_of_nonneg_right (norm_nonneg _)
  obtain ⟨C,ρ,hc,hp,hr,he⟩ := seam_strip d K hk
  have hu := stripCost_pos K
  refine ⟨2*C + 48*stripCost K,ρ,by positivity,hp,hr,?_⟩
  intro n r hL X A hx hn hr' ha ha' hc' hz hx'
  let H := hamiltonian hL h
  let Q := hamiltonian hL q
  have hH : Hᴴ = H := hamiltonian_star hL hh
  have hQ : Qᴴ = Q := hamiltonian_star hL hq
  let b := ρ^r
  have hb : 0 < b := pow_pos hp _
  have hb' : |b| ≤ 1 := by rw [abs_of_pos hb]; exact pow_le_one₀ hp.le hr.le
  have hJ : ‖tilt h 1 q b‖ ≤ K := by
    simpa only [abs_one,one_mul] using tilt_norm h q (T := 1) (by norm_num : |(1:ℝ)| ≤ 1) hb'
  have hj : Commute (hamiltonian hL (tilt h 1 q b)) H := by
    rw [← tilt_hamiltonian,tilt,one_smul]
    exact (Commute.refl H).add_left (hc'.symm.smul_left b)
  apply canonical_bound
  intro t ht
  have ht' : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
  let Y := imaginary H t X
  have hy : gibbs H 1 Y = 0 := (gibbs_imaginary H X 1 t).trans hx'
  have hY : ‖Y‖ ≤ 3 * stripCost K * ‖X‖ := by
    obtain ⟨_,hv,hw⟩ := imaginary_strip hL hk' ht' hx (Nat.zero_le n)
    rw [pow_zero,mul_one] at hw
    exact (norm_le_norm_sub_add _ _).trans ((add_le_add hw hv).trans_eq (by ring))
  have h₀ := he hh hk' hk' hL hx hn (by omega) ha ha' (Commute.refl _) t ht
  have h₁ := he (tilt_herm hh hq 1 b) hJ hk' hL hx hn (by omega) ha ha' hj t ht
  rw [← tilt_hamiltonian] at h₁
  rw [mul_comm 2 r,pow_mul] at h₀ h₁
  have h₂ := field_insertion hH hQ hc' hz hy A hb
  have h₃ := (h₂.trans (add_le_add (add_le_add h₁ h₀) (by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY
        (by positivity : 0 ≤ 16 * ‖Q‖^2)) (norm_nonneg A)) (sq_nonneg b))))
  have hv : imaginary H t (Q * X) = Q * Y := by
    unfold Y imaginary
    rw [← mul_assoc, (commute_weight H (-t) hc').eq, mul_assoc Q, mul_assoc Q]
  rw [hv]
  apply le_of_mul_le_mul_left _ hb
  refine h₃.trans ?_
  change C*b^2*‖X‖*‖A‖ + C*b^2*‖X‖*‖A‖ +
      16*‖Q‖^2*(3*stripCost K*‖X‖)*‖A‖*b^2 ≤
    b * ((2*C+48*stripCost K)*b*(1+‖Q‖^2)*‖X‖*‖A‖)
  exact sub_nonneg.mp (by
    ring_nf
    positivity)

end Kpz.Yangian.Periodic
