module

public import Squeezing.QuadraticClock
public import Squeezing.SpinLimit

@[expose] public section

/-!
# A speed limit for the autonomous quench

At every time, the clock a N t controls the unsqueezed transverse noise.
An uncertainty inequality therefore bounds the performance of *every*
normalized readout, including one chosen after observing the dynamics.
-/

noncomputable section
namespace Squeezing
open ChainOperators Conjecture GuardHilbert ChargeTorque ChargeWave
open scoped Topology

namespace Quadratic
variable {N : ℕ} {K : Op N}

theorem wave_bound (N : ℕ) {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    ‖jy N (state N (wave (fun m => a*m^2) t))‖^2 ≤ (1+a*N*t)^2 * (N:ℝ)/4 := by
  have hc (m : ℝ) : chord (wave (fun m => a*m^2) t) m ≤ 4*(a*t)*|m| := by
    unfold chord wave
    apply (phase_lipschitz _ _).trans
    rw [show -t*(a*(m-1)^2)- -t*(a*(m+1)^2)=4*(a*t)*m by ring,
      abs_mul,abs_of_nonneg (show 0 ≤ 4*(a*t) by positivity)]
  rw [show a*N*t=N*(a*t) by ring]
  exact y_bound N (fun _ => norm_phase _) hc

/-- No temperature, order parameter or contrast assumption is needed
for the obstruction. -/
theorem speed_limit (h : Rotational K) (hN : 0 < N)
    {a t q : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hw : squeezeWitness (Protection.schrodinger (system K a) t (plusX N)) q) :
    1 ≤ q * (1 + (1+a*N*t)^2) := by
  have hq := (HybridQuench.commute_scalar (h.z.pow_right 2).symm (a:ℂ)).symm
  rw [system,h.witness _ hq,←Axial.profile_quadratic,evolution] at hw
  obtain ⟨v,w,hv,hvq,hwq,_⟩ := SpinLimit.axis (u:=wave (fun m => a*m^2) t) (fun m => norm_phase _)
    (fun m => by simp [wave]) hw
  have h0 := (sq_nonneg v).trans hvq
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hu : w^2 ≤ q * (1+a*N*t)^2 := by
    apply (mul_le_mul_iff_of_pos_left hn).mp
    linarith only [hwq,mul_le_mul_of_nonneg_left (wave_bound N ha ht) h0]
  linarith only [hu,hvq,hv]

theorem clock_upper (h : Rotational K) (hN : 64 ≤ N) {a G T : ℝ}
    (hT : 0 ≤ T) (hg : 0 < G)
    (hs : G^3 ≤ N) (ht : Real.pi/2 * G ≤ a*N*T) :
    let ψ t := Protection.schrodinger (system K a) t (plusX N)
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ T ∧
      (∀ s, 0 ≤ s → s ≤ t →
        (N:ℝ)^2/4 * (1 - 1/(N:ℝ)^(1/3:ℝ)) ≤ (expval (jx N) (ψ s))^2) ∧
      squeezeWitness (ψ t) (3/G^2) := by
  have hp : 0 < a*N*T := (by positivity : 0 < Real.pi/2 * G).trans_le ht
  have hh := pos_of_mul_pos_left hp hT
  have ha' := pos_of_mul_pos_left hh (Nat.cast_nonneg _)
  obtain ⟨t,_,hb,h0,hc,hw⟩ := adjustable h hN ha' hg hs
  exact ⟨t,h0,(mul_le_mul_iff_of_pos_left hh).mp (hb.trans ht),hc,hw⟩

end Quadratic
end Squeezing
