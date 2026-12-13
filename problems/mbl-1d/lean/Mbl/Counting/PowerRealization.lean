module

public import Mbl.Counting.PowerBudget
public import Mbl.Counting.PowerTemporal
public import Mbl.Counting.PowerInserted
public import Mbl.Counting.PowerOverlap

/-!
# A finite short-average certificate for the remote comparison

The test is built from a finite Hamiltonian, the original and remote
energy cuts and a reference box inside the larger one. At the two
averaging times the finite weights are compared with b and b'.
The bounds on both temporal defects, the compensated angle change and
the current costs then follow from the same data.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.Power

open Matrix Finset MeasureTheory Mbl.Memory
open scoped Matrix.Norms.L2Operator

open ScaleDecay Real

variable {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    {H N M L J Q R : Matrix K K ℂ}
    {u h s κ b b' B C d ε η : ℝ} {m : ℕ}

/-- M generates the remote phase, N is the large-box energy at the
original cut, and L,R are the restrictions left and right of the
compensating cut. Q is the Hamiltonian in the smaller box. The uniform
constant is independent of κ and m. -/
theorem short_bounds (hH : H.IsHermitian) (hN : N.IsHermitian)
    (hM : M.IsHermitian) (hL : L.IsHermitian) (hJ : J.IsHermitian)
    (hQ : Q.IsHermitian) (hR : R.IsHermitian) (hlr : Commute L R)
    (hu : 1 ≤ u) (hm : 1 ≤ m) (hk : 0 < κ) (hk' : κ ≤ 1) (hc : 1 ≤ C)
    (hb : b ≤ B) (hd : b' ≤ b) (hB : 1 ≤ u*B) (hs : s = m*u) (hh : h = κ/√s)
    (h₁ : |shortWeight H N u - b| ≤ accuracy κ m u)
    (h₂ : |shortWeight H N (2*u) - b'| ≤ accuracy κ m u)
    (ho : d*s ≤ |tracePair J (coords (star (propagator H s)) M-M)|)
    (hv : √(hsSq J) ≤ C*√s)
    (h₃ : √(hsSq (M^2)) ≤ C*s) (h₄ : √(hsSq (L^2)) ≤ C*s)
    (h₅ : ‖N-(L+R)‖ ≤ C) (h₆ : ‖N*L-L*N‖ ≤ C) (h₇ : ‖M*J-J*M‖ ≤ C)
    (hj : ‖J‖^2 * exp (-u) ≤ 1)
    (ht : total H N J u ≤ C*s*B)
    (hg : (∫ a, hsSq (slope Q R u a) ∂angle) ≤ u*B)
    (he : ∀ a : ℝ, |a| ≤ u → ‖propagator N a*short H N u a -
      propagator R a*short Q R u a‖ ≤ ε)
    (he' : ε^2 + 4*exp (-u) ≤ h^2)
    (hsq : ∀ a : ℝ, |a| ≤ u → ‖tau (short H N u a * star (short H N u a) *
      (coords (star (propagator H s)) (J^2)-J^2))‖ ≤ 1)
    (hsep : ∀ a : ℝ, |a| ≤ u → (shortTest hH N hM hL hJ u s h).spatial a ≤ η)
    (hη : 0 ≤ η) (hη' : η + 8*‖J‖*exp (-u) ≤ κ*√s/u) :
    (shortTest hH N hM hL hJ u s h).Bounds angle (8*C) d κ m u s b B (b-b') := by
  have hu' : 0 < u := by linarith
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hs₁ : 1 ≤ s := hs.symm ▸ one_le_mul_of_one_le_of_one_le hm' hu
  have hs' : 0 < s := by linarith
  have hB' := nonneg_of_mul_nonneg_right (zero_le_one.trans hB) hu'
  have hC : 0 < C := by linarith
  have hB₁ : 1 ≤ s*B := by
    rw [hs,mul_assoc]
    exact one_le_mul_of_one_le_of_one_le hm' hB
  have hh' : |h| ≤ 1 := by
    rw [hh,abs_of_pos (by positivity),div_le_iff₀ (by positivity),one_mul]
    exact hk'.trans (one_le_sqrt.mpr hs₁)
  have h₁' := abs_le.mp h₁
  have h₂' := abs_le.mp h₂
  have htol := accuracy_le hk hk' hm' hu'
  have hm₀ : 1/u ≤ B := by rwa [div_le_iff₀ hu',mul_comm]
  have hw : shortWeight H N u ≤ 2*B := by linarith only [hb,h₁'.2,htol,hm₀]
  have hw' : 0 ≤ shortWeight H N u := integral_nonneg fun _ => hsSq_nonneg _
  have hy : shortWeight H N u-shortWeight H N (2*u) ≤ b-b'+2*accuracy κ m u := by
    linarith only [h₁'.2,h₂'.1]
  have htime (z : ℝ) (hz : |z| ≤ 1) :
      √(∫ a, hsSq (coords (propagator H s) (short H N u (a+z))-short H N u (a+z))
        ∂angle) ≤ 8*C*m*√(b-b') + κ^2*√B := by
    rw [hs]
    exact time_budget hc hk hm' hu' hB (sub_nonneg.mpr hd) hy
      (short_temporal hH hN hu' m hz)
  have hmj : h^2*‖M*J-J*M‖^2*shortWeight H N u ≤ 2*C^2*B := by
    have hh₂ : h^2 ≤ 1 := by simpa only [sq_abs] using pow_le_one₀ (abs_nonneg _) hh' (n := 2)
    refine (mul_le_mul (mul_le_mul hh₂ (pow_le_pow_left₀ (norm_nonneg _) h₇ 2)
      (sq_nonneg _) zero_le_one) hw hw' (by positivity)).trans_eq ?_
    ring
  have hJ' : √(∫ a, hsSq (J*propagator M h*coords (propagator H s)
      (short H N u (a+h))) ∂angle) ≤ 8*C*√s*√B := by
    refine shifted_budget hc hs₁ hB₁ ht hmj hj ?_
    refine (inserted_current hH hN hM hJ hu' hh' s zero_le_one hsq).trans_eq ?_
    ring
  have hn : ‖N-(L+R)‖^2 + 2*‖N*L-L*N‖^2 ≤ 3*C^2 := by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) h₅ 2,pow_le_pow_left₀ (norm_nonneg _) h₆ 2]
  have hle : C ≤ 8*C := by linarith
  refine ⟨short_finite hH hN hM hL hJ hu' s h,hh,ho,
    hv.trans (mul_le_mul_of_nonneg_right hle (sqrt_nonneg _)),
    h₃.trans (mul_le_mul_of_nonneg_right hle hs'.le),
    h₄.trans (mul_le_mul_of_nonneg_right hle hs'.le),?_,
    weight_budget hc hB' hw,current_budget hc hs' hB' ((current_total hH hN J hu').trans ht),
    hJ',?_,htime h hh',?_,(short_spatial hH hN hM hL hJ hu' hη hsep).trans hη'⟩
  · change b ≤ shortWeight H N u + 1/u
    linarith only [h₁'.1,htol]
  · have h0 := htime 0 (by simp)
    simp only [add_zero] at h0
    exact h0
  · exact angle_budget hc hk hm' hu' hB (by rwa [← hs]) he' hg hn
      (short_angle hH hN hQ hR hL hlr hu' hh' he)

end Mbl.Counting.Power
