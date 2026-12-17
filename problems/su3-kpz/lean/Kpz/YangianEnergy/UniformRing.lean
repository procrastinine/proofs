import Kpz.YangianEnergy.Susceptibility
import Kpz.ThermalState.BulkWindow

/-!
# Static estimates uniform on bounded sets of interactions

To differentiate a boundary response we will need estimates over
a whole interval of Hamiltonians. A single choice of constants
controls both the error of an interior window and the covariance
of separated intervals on each sufficiently long ring.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian

open Kpz.ThermalState Kpz.ThermalHierarchy


open Kpz.Setting Periodic
open scoped Matrix.Norms.L2Operator


namespace Periodic

structure UniformRing (d : ℕ) [NeZero d] (K : ℝ) where
  C : ℝ
  ρ : ℝ
  pos : 0 < C
  rate : 0 < ρ
  decay : ρ < 1
  M : ℝ
  B : Buffer M
  coeff : B.coeff ≤ C
  change : 2*B.change ≤ C
  lower : B.q⁻¹ ≤ ρ
  static : ∀ {h : Two d} (hh : hᴴ = h), ‖h‖ ≤ K → correctionBound (openBond hh) 1 ≤ M
  seam : ∀ {h : Two d} (hh : hᴴ = h), ‖h‖ ≤ K → ∀ {n r : ℕ} (hL : 4 ≤ n+1)
    {A : Obs d (n+1)}, Before (n+1-r) A → After r A →
    ‖gibbs (hamiltonian hL h) 1 A -
      gibbs (bondEnergy (openBond hh) (univ : Finset (Fin n))) 1 A‖ ≤ C * ρ^r * ‖A‖

namespace UniformRing

theorem exists_uniform (d : ℕ) [NeZero d] {K : ℝ} (hk : 0 ≤ K) : Nonempty (UniformRing d K) := by
  obtain ⟨C,ρ,hc,hp,hr,he⟩ := seam_uniform d K 1 hk
  obtain ⟨B⟩ := buffer_exists (factor_one K 1 hk)
  have hb := B.change_pos
  have hq := B.coeff_pos
  refine ⟨⟨C + B.coeff + 2*B.change, max ρ B.q⁻¹, by positivity, hp.trans_le (le_max_left ..),
    max_lt hr (inv_lt_one_of_one_lt₀ B.rate), _, B, by linarith, by linarith, le_max_right ..,
    fun hh h => factor_mono hh h _, ?_⟩⟩
  intro h hh hK n r hL A ha ha'
  refine (he hh hK (β := 1) (by norm_num) hL ha ha').trans ?_
  gcongr
  · linarith
  · exact le_max_left ..

variable {d L r a b n o m : ℕ} [NeZero d] {K : ℝ} {h : Two d}
    (U : UniformRing d K) (hh : hᴴ = h) (hk : ‖h‖ ≤ K)

include hk in
theorem interior (hL : 4 ≤ n+1) (hl : 3*r+2 ≤ o) (hr : o+m+(3*r+1) ≤ n) :
    WindowError (openBond hh) 1 (hamiltonian hL h) o m (2*U.C * U.ρ^r) := by
  intro A
  let X := padL d 0 (n+1) o (m+1) A
  have hp : Before (n+1-r) X := Before.weaken (pad_before A) (by omega)
  have ha : After r X := After.weaken (pad_after A) (by omega)
  have hx : ‖X‖ ≤ ‖A‖ := Kpz.Experiment.norm_padL_le (by omega) _ _
  have ht := U.seam hh hk hL hp ha
  have hu := WindowError.chain U.B (U.static hh hk) hl hr A
  have h₁ := U.pos
  have h₂ := U.rate
  have h₃ := U.B.change_pos
  have h₄ := U.B.qpos
  rw [two_mul,add_mul,add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (gibbs (bondEnergy (openBond hh)
    (univ : Finset (Fin n))) 1 X) _).trans (add_le_add (ht.trans ?_) (hu.trans ?_))
  · gcongr
  exact mul_le_mul_of_nonneg_right (mul_le_mul U.change
    (pow_le_pow_left₀ (by positivity) U.lower _) (by positivity) h₁.le) (norm_nonneg _)

include hh hk in
theorem separated [NeZero L] (hL : 4 ≤ L) {A W : Obs d L}
    (h₁ : After r A) (h₂ : Before a A) (h₃ : After b W) (h₄ : Before (L-r) W)
    (hg : a + 2*r + 1 ≤ b) (hb : b ≤ L) :
    ‖connected (hamiltonian hL h) 1 A W‖ ≤ 4*U.C * U.ρ^r * ‖A‖ * ‖W‖ := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  let S := (univ : Finset (Fin n))
  let η := openBond hh
  let X := gibbs (hamiltonian hL h) 1
  let Y := gibbs (bondEnergy η S) 1
  have hp := U.pos
  have hr := U.rate
  have hq := U.B.qpos
  have hq' := U.B.coeff_pos
  have ha := h₂.weaken (show a ≤ n+1-r by omega)
  have hw := h₃.weaken (show r ≤ b by omega)
  have he := U.seam hh hk hL (ha.mul h₄) (h₁.mul hw)
  have ha' := U.seam hh hk hL ha h₁
  have hw' := U.seam hh hk hL h₄ hw
  have hm : correctionBound η (1/2) ≤ U.M :=
    (correctionBound_mono _ (by norm_num : |(1:ℝ)/2| ≤ |1|)).trans (U.static hh hk)
  have hc : ‖Y (A*W) - Y A * Y W‖ ≤ U.C * U.ρ^r * ‖A‖ * ‖W‖ := by
    have hf := finite_decay η S U.B hm h₂ h₃ hb (Or.inr hg)
    have h : ‖connected (bondEnergy η S) 1 A W‖ ≤ U.B.coeff * (U.B.q⁻¹)^r * ‖A‖ * ‖W‖ := by
      rw [inv_pow,mul_right_comm U.B.coeff,mul_right_comm,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
      exact hf
    refine h.trans ?_
    have := U.coeff
    have := U.lower
    gcongr
  let ε := U.C * U.ρ^r * ‖A‖ * ‖W‖
  have h₅ : ‖X (A*W)-Y (A*W)‖ ≤ ε :=
    he.trans ((mul_le_mul_of_nonneg_left (norm_mul_le ..) (by positivity)).trans_eq
      (mul_assoc _ _ _).symm)
  have h₆ : ‖(X A-Y A)*X W‖ ≤ ε :=
    (norm_mul_le ..).trans (mul_le_mul ha' (norm_gibbs_le _ _ _ (hamiltonian_star hL hh))
      (norm_nonneg _) (by positivity))
  have h₇ : ‖Y A*(X W-Y W)‖ ≤ ε := by
    refine (norm_mul_le ..).trans ((mul_le_mul (norm_gibbs_le _ _ _ (bondEnergy_herm _ _))
      hw' (norm_nonneg _) (norm_nonneg _)).trans_eq ?_)
    unfold ε
    ring
  change ‖X (A * W) - X A * X W‖ ≤ _
  rw [show X (A * W) - X A * X W =
    (X (A*W)-Y (A*W)) + (Y (A*W)-Y A*Y W) - (X A-Y A)*X W - Y A*(X W-Y W) by ring]
  refine (norm_sub_le ..).trans ((add_le_add ((norm_sub_le ..).trans (add_le_add
    ((norm_add_le ..).trans (add_le_add h₅ hc)) h₆)) h₇).trans_eq ?_)
  unfold ε
  ring

end UniformRing
end Periodic
end Kpz.Yangian
