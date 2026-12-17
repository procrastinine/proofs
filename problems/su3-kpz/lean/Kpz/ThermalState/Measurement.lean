import Kpz.ThermalState.BulkWindow

/-!
# A uniform approximation for two-time bond correlations

Inside a fixed window the reference measurement uses Gibbs means
in the thermodynamic limit and a finite Hamiltonian for the time
evolution. It can be compared with any larger system with a bound
on the static error and an estimate on the propagation speed.
-/

noncomputable section

open Matrix Finset Kpz.Singlet Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalState

variable {d n m o w r : ℕ} [NeZero d] {η : Bond d} {t K β M : ℝ}

def bulkProbe (η : Bond d) (β : ℝ) (X W : Two d) (i j : Fin m) (r : ℕ) (t : ℝ) :=
  bulkConnected η β (place i X) (probeAt η W j r t)

def speedFor (K : ℝ) := 2*K / Real.log (3/2)

lemma speedFor_pos (hk : 0 < K) : 0 < speedFor K := div_pos (by positivity)
  (Real.log_pos (by norm_num))

variable {C ρ ε : ℝ} {H : Obs d (n+1)}

theorem WindowError.increase (h : WindowError η β H o m ε) {δ : ℝ} (he : ε ≤ δ) :
    WindowError η β H o m δ :=
  fun A => (h A).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))

theorem WindowError.dynamic (h : WindowError η β H o m (C*ρ^r)) (hH : Hᴴ = H)
    (hc : 0 ≤ C) (hq : 3/4 ≤ ρ) (X W : Two d) (i j : Fin m) (a b : Fin n)
    (ho : o+(m+1) ≤ n+1) (ha : a.val = o+i.val) (hb : b.val = o+j.val)
    (hl : 1+r ≤ j.val) (hr : j.val+(1+r) ≤ m)
    (hv : speedFor K*t ≤ r)
    (hd : ‖evo H t (place b W) - probeAt η W b r t‖ ≤
      2*(‖place b W‖ * (1/2:ℝ)^r * Real.exp (2*K*t))) :
    ‖connected H β (place a X) (evo H t (place b W)) - bulkProbe η β X W i j r t‖ ≤
      (4+3*C)*‖toCfg X‖*‖toCfg W‖ * ρ^r := by
  have hq' : 0 < ρ := by linarith
  have he : ‖evo H t (place b W) -
      padL d 0 (n+1) o (m+1) (probeAt η W j r t)‖ ≤ 2*(‖toCfg W‖ * ρ^r) := by
    rw [pad_probeAt η W t ho j b hb hl hr]
    refine hd.trans ?_
    rw [mul_assoc ‖place b W‖]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (norm_place ..)
        ((cone_decay hv).trans (pow_le_pow_left₀ (by norm_num) hq r))
        (by positivity) (norm_nonneg _)) (by norm_num)
  have hh := h.measurement hH ho (by positivity) (place i X) _ _ he
  rw [pad_place ho i a ha] at hh
  refine hh.trans ?_
  calc
    _ ≤ 2*‖toCfg X‖*(2*(‖toCfg W‖*ρ^r)) +
          3*(C*ρ^r)*‖toCfg X‖*‖toCfg W‖ := by
      have hx := norm_place X i
      have hy := probeAt_norm η W j r t
      gcongr
    _ = _ := by ring

theorem open_measurement (B : Buffer M) (hβ : correctionBound η β ≤ M)
    (hc : 2*B.change ≤ C) (hq : 3/4 ≤ ρ) (hq' : B.q⁻¹ ≤ ρ) (X W : Two d)
    (i j : Fin m) (a b : Fin n) (ha : a.val = o+i.val) (hb : b.val = o+j.val)
    (ho : 3*r+2 ≤ o) (hp : o+m+(3*r+1) ≤ n)
    (hl : 1+r ≤ j.val) (hr : j.val+(1+r) ≤ m)
    (hk : 0 < K) (hK : 4*‖η.h‖ ≤ K) (ht : 0 ≤ t) (hv : speedFor K*t ≤ r) :
    ‖connected (bondEnergy η (univ : Finset (Fin n))) β (place a X)
        (evo (bondEnergy η (univ : Finset (Fin n))) t (place b W)) -
      bulkProbe η β X W i j r t‖ ≤ (4+3*C)*‖toCfg X‖*‖toCfg W‖ * ρ^r := by
  have hc' := B.change_pos
  have hq'' := B.qpos
  have he : WindowError η β (bondEnergy η (univ : Finset (Fin n))) o m (C*ρ^r) :=
    (WindowError.chain B hβ ho hp).increase (by gcongr; linarith)
  refine he.dynamic (bondEnergy_herm η _) (by linarith) hq X W i j a b (by omega)
    ha hb hl hr hv ?_
  exact ((supported_place W b).truncate hk hK (by omega : 1+r ≤ n) ht).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))

end Kpz.ThermalState
