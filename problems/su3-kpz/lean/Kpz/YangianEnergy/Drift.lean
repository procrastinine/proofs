import Kpz.YangianEnergy.BoostEstimate
import Kpz.YangianEnergy.ThermodynamicLower

/-!
# Microscopic boost identities for the drift

For every physical spin direction and every Gibbs state generated
by finitely many members of the hierarchy, boosting the state
produces the response of the next current. This starts with the
physical susceptibility. The finite-volume static hypothesis in
the lower bound follows from the equilibrium identities for the
cut covariance.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian

open Kpz.ThermalState Kpz.ThermalHierarchy

open Periodic Filter Topology

lemma Periodic.width_combine {x y : Flows} {m : ℕ} (hx : width x ≤ m) (hy : width y ≤ m)
    (a b : ℝ) : width (a • x + b • y) ≤ m := by
  apply width_le.mpr
  intro n hn
  by_contra h
  have h₁ := Finsupp.notMem_support_iff.mp (fun he => h (width_le.mp hx n he))
  have h₂ := Finsupp.notMem_support_iff.mp (fun he => h (width_le.mp hy n he))
  simp [h₁,h₂] at hn

namespace RationalSquare

variable {N d m n : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ)

theorem boost_response (p : Probe) (x : Flows) :
    Q.response v (.current p.successor) x = -direction (Q.response v p) x (shift x) := by
  let m := 2 * width x + p.width + (Probe.current p.successor).width + 1
  let _ : NeZero m := ⟨by unfold m; omega⟩
  have hx : 2 * width x < m := by unfold m; omega
  have hp : p.width < m := by unfold m; omega
  have hp' : (Probe.current p.successor).width ≤ m := by unfold m; omega
  obtain ⟨C,ρ,_,hρ,hρ',he⟩ := Q.boost_estimate v hx hp hp'
  have hu := Q.response_derivative_limit v hp.le (by omega : width x ≤ m)
    ((width_shift x).trans (by omega))
  have hv := Q.response_limit v hp' (by omega : width x ≤ m)
  have hk : Tendsto (fun k : ℕ => 4*k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k (by norm_num : 0 < 4)) tendsto_id
  have h₁ := ((hu.add hv).comp hk).abs
  have h₂ : Tendsto (fun k : ℕ => C * (k:ℝ)^5 * ρ^k) atTop (𝓝 0) := by
    simpa only [mul_assoc, mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one 5 hρ.le hρ').const_mul C
  have hz := le_of_tendsto_of_tendsto h₁ h₂ (eventually_atTop.mpr ⟨8,he⟩)
  exact eq_neg_of_add_eq_zero_right (abs_nonpos_iff.mp hz)

/-- No thermodynamic or differentiability assumptions are required
for these two identities. -/
theorem microscopic_drift : Drift (Q.susceptibility v) (Q.drift v) where
  first x := Q.boost_response v .spin x
  next i x := by
    have h := Q.boost_response v (.current (axis i)) x
    rw [Probe.successor, shift_axis] at h
    exact h

variable [NeZero m] {c : Flows}

lemma counted_response_eq [NeZero n] (hc : width c + 1 ≤ m) (β s : ℝ) :
    (Q.countedRing hc β v n).drift β (m*n : ℕ) s =
      Q.ringResponse v (.current c) (β • c + s • shift c) (m*n) := by
  rw [Q.countedRing_eq, ringResponse_eq, map_add, map_smul, map_smul]
  let H := Q.flow (m*n) c
  let W := Q.flow (m*n) (shift c)
  let Y := charge (L := m*n) (V.act v)
  let J := Q.flowCurrent (m*n) c (V.act v)
  change (gibbs (tilt H β (ThermalState.centered H β W) s) 1 (Y * J)).re / _ =
    (gibbs (tilt H β W s) 1 (Y * J)).re / _
  have he : tilt H β (ThermalState.centered H β W) s =
      tilt H β W s - ((s : ℂ) * gibbs H β W) • 1 := by
    rw [tilt, tilt, ThermalState.centered, smul_sub, ← add_sub_assoc,
      ← Complex.coe_smul s (gibbs H β W • _), smul_smul]
  rw [he, scalar_gibbs]

theorem counted_drift_limit (hc : width c + 1 ≤ m) (β s : ℝ) :
    Tendsto (fun n => (Q.countedRing hc β v n).drift β (m*n : ℕ) s)
      atTop (𝓝 (Q.drift v c (β • c + s • shift c))) := by
  have hx := width_combine (by omega : width c ≤ m) ((width_shift c).trans hc) β s
  refine (Q.response_limit v (p := .current c) hc hx).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  let _ : NeZero n := ⟨by omega⟩
  exact (Q.counted_response_eq v hc β s).symm

theorem counted_derivative_limit (hc : width c + 1 ≤ m) (β : ℝ) :
    Tendsto (fun n => deriv ((Q.countedRing hc β v n).drift β (m*n : ℕ)) 0)
      atTop (𝓝 (deriv (fun s : ℝ => Q.drift v c (β • c + s • shift c)) 0)) :=
  Q.drift_derivative_of_values hc β v (Eventually.of_forall (Q.counted_drift_limit v hc β))

open Kpz.ThermalTransport

theorem lower_of_static {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {E : Equilibrium F} (A : Charge E) {β r : ℝ} {ε : ℕ → ℝ} {M : Flows → ℝ} {C : ℝ}
    (hc : width c + 1 ≤ m) (S : Static M (Q.susceptibility v) C) (R : Regular M)
    (hc' : c ≠ 0) (hr : 0 < r)
    (herr : Tendsto (fun n : ℕ => ((m*n:ℕ):ℝ)*ε n) atTop (𝓝 0))
    (hcomp : ∀ᶠ n : ℕ in atTop, ∀ s, 0 ≤ s → r*s ≤ (m*n : ℕ) →
      (Q.countedRing hc β v n).autocorrelation β (m*n : ℕ) s ≤ (E.phi A.j A.j 0 s).re + ε n) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ t in atTop, b*t ≤ A.correlation.moment 2 t :=
  Q.static_lower A hc v (Q.microscopic_drift v) S R hc' hr
    (Q.counted_derivative_limit v hc β) herr hcomp

end RationalSquare
end Kpz.Yangian
