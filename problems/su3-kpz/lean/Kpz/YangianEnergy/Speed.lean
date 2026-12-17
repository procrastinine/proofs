import Kpz.YangianEnergy.VelocityLimit
import Kpz.YangianEnergy.ExchangeDerivative

/-!
# Susceptibility controls the drift in every equilibrium state

The coefficient bound is uniform over equilibrium interactions of
arbitrary finite range. In particular the supremum in the threshold
criterion is finite without a lower bound on the susceptibility
uniform in the state.
-/

noncomputable section

open Kpz.LaxFamily Kpz.Lax Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator

namespace Kpz.Yangian.RationalSquare

open Periodic

variable {N d p : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) {c : Flows}

theorem velocity_bound [NeZero p] (hc : width c + 1 ≤ p) {K : ℝ} (hk : 0 < K)
    (hK : 4*‖(Q.localTerm (Nat.le_of_succ_le hc)).bond‖ ≤ K) (x : Flows) :
    |Q.drift v c x| ≤ 8*p*speedFor K * Q.susceptibility v x := by
  have hx : width x ≤ p*(width x+1) :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (NeZero.pos p))
  exact Q.velocity_at v hc hx rfl hk hK

theorem uniform_speed (c : Flows) :
    ∃ b : ℝ, 0 < b ∧ ∀ (v : Fin N → ℝ) (x : Flows),
      |Q.drift v c x| ≤ b * Q.susceptibility v x := by
  let p := width c + 1
  let K := 4 * ‖(Q.localTerm (show width c ≤ p from Nat.le_succ _)).bond‖ + 1
  have hk : 0 < K := by unfold K; positivity
  have hp : 0 < p := Nat.succ_pos _
  have := speedFor_pos hk
  exact ⟨8*p*speedFor K, by positivity, fun v x =>
    Q.velocity_bound v (le_refl p) hk (le_add_of_nonneg_right zero_le_one) x⟩

theorem bounded_drift (hv : V.act v ≠ 0) (c : Flows) :
    BddAbove (Set.range fun x => -Q.drift v c x / Q.susceptibility v x) := by
  obtain ⟨b,-,hb⟩ := Q.uniform_speed c
  refine ⟨b,?_⟩
  rintro _ ⟨x,rfl⟩
  exact (div_le_iff₀ (Q.susceptibility_pos v hv x)).mpr
    ((neg_le_abs _).trans (hb v x))

theorem velocity_test (hv : V.act v ≠ 0)
    (B : Boundary (Q.moment v) G.Cadj (Q.susceptibility v 0)) (hc : c ≠ 0) :
    VelocityTest (Q.moment v) (axis 0) (shift c) G.Cadj (Q.susceptibility v) (Q.drift v c) :=
  (Q.static_boundary v hv B).velocity hc _
    ((Q.microscopic_drift v).gradient (Q.static_boundary v hv B) (Q.moment_regular v) c)
    (Q.bounded_drift v hv c)

end Kpz.Yangian.RationalSquare
