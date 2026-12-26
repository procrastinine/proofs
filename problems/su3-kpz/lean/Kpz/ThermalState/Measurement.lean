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

variable {f : Kpz.Yangian.One d}

def fieldProbe (η : Bond d) (β : ℝ) (f : Kpz.Yangian.One d) (X W : Two d)
    (i j : Fin m) (r : ℕ) (t : ℝ) :=
  fieldConnected η β f (place i X) (probeAt η W j r t)

theorem fieldProbe_zero (X W : Two d) (i j : Fin m) :
    fieldProbe η β 0 X W i j r t = bulkProbe η β X W i j r t := by
  simp only [fieldProbe,bulkProbe,fieldConnected,bulkConnected,fieldValue_zero]

def speedFor (K : ℝ) := 2*K / Real.log (3/2)

lemma speedFor_pos (hk : 0 < K) : 0 < speedFor K := div_pos (by positivity)
  (Real.log_pos (by norm_num))

variable {C ρ ε : ℝ} {H : Obs d (n+1)}

theorem FieldWindowError.increase (h : FieldWindowError η β f H o m ε) {δ : ℝ} (he : ε ≤ δ) :
    FieldWindowError η β f H o m δ :=
  fun A => (h A).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))

theorem FieldWindowError.dynamic {T : Obs d (n+1)} (hf : η.Conserves f) (hf' : fᴴ = f)
    (h : FieldWindowError η β f H o m (C*ρ^r)) (hH : Hᴴ = H)
    (hc : 0 ≤ C) (hq : 3/4 ≤ ρ) (X W : Two d) (i j : Fin m) (a b : Fin n)
    (ho : o+(m+1) ≤ n+1) (ha : a.val = o+i.val) (hb : b.val = o+j.val)
    (hl : 1+r ≤ j.val) (hr : j.val+(1+r) ≤ m)
    (hv : speedFor K*t ≤ r)
    (hd : ‖evo T t (place b W) - probeAt η W b r t‖ ≤
      2*(‖place b W‖ * (1/2:ℝ)^r * Real.exp (2*K*t))) :
    ‖connected H 1 (place a X) (evo T t (place b W)) - fieldProbe η β f X W i j r t‖ ≤
      (4+3*C)*‖toCfg X‖*‖toCfg W‖ * ρ^r := by
  have hq' : 0 < ρ := by linarith
  have he : ‖evo T t (place b W) -
      padL d 0 (n+1) o (m+1) (probeAt η W j r t)‖ ≤ 2*(‖toCfg W‖ * ρ^r) := by
    rw [pad_probeAt η W t ho j b hb hl hr]
    refine hd.trans ?_
    rw [mul_assoc ‖place b W‖]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (norm_place ..)
        ((cone_decay hv).trans (pow_le_pow_left₀ (by norm_num) hq r))
        (by positivity) (norm_nonneg _)) (by norm_num)
  have hh := h.measurement hf hf' hH ho (by positivity) (place i X) _ _ he
  rw [pad_place ho i a ha] at hh
  refine hh.trans ?_
  calc
    _ ≤ 2*‖toCfg X‖*(2*(‖toCfg W‖*ρ^r)) +
          3*(C*ρ^r)*‖toCfg X‖*‖toCfg W‖ := by
      have hx := norm_place X i
      have hy := probeAt_norm η W j r t
      gcongr
    _ = _ := by ring

theorem open_field_measurement (hf : η.Conserves f) (hf' : fᴴ = f)
    (B : Buffer M) (hβ : correctionBound η β ≤ M)
    (hc : 2*B.change ≤ C) (hq : 3/4 ≤ ρ) (hq' : B.q⁻¹ ≤ ρ) (X W : Two d)
    (i j : Fin m) (a b : Fin n) (ha : a.val = o+i.val) (hb : b.val = o+j.val)
    (ho : 3*r+2 ≤ o) (hp : o+m+(3*r+1) ≤ n)
    (hl : 1+r ≤ j.val) (hr : j.val+(1+r) ≤ m)
    (hk : 0 < K) (hK : 4*‖η.h‖ ≤ K) (ht : 0 ≤ t) (hv : speedFor K*t ≤ r) :
    ‖connected (fieldEnergy η β f n) 1 (place a X)
        (evo (bondEnergy η (univ : Finset (Fin n))) t (place b W)) -
      fieldProbe η β f X W i j r t‖ ≤ (4+3*C)*‖toCfg X‖*‖toCfg W‖ * ρ^r := by
  have hc' := B.change_pos
  have hq'' := B.qpos
  have he : FieldWindowError η β f (fieldEnergy η β f n) o m (C*ρ^r) :=
    (FieldWindowError.chain hf hf' B hβ ho hp).increase (by gcongr; linarith)
  refine he.dynamic hf hf' (fieldEnergy_herm η β hf' _) (by linarith) hq X W i j a b (by omega)
    ha hb hl hr hv ?_
  exact ((supported_place W b).truncate hk hK (by omega : 1+r ≤ n) ht).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))

theorem open_measurement (B : Buffer M) (hβ : correctionBound η β ≤ M)
    (hc : 2*B.change ≤ C) (hq : 3/4 ≤ ρ) (hq' : B.q⁻¹ ≤ ρ) (X W : Two d)
    (i j : Fin m) (a b : Fin n) (ha : a.val = o+i.val) (hb : b.val = o+j.val)
    (ho : 3*r+2 ≤ o) (hp : o+m+(3*r+1) ≤ n)
    (hl : 1+r ≤ j.val) (hr : j.val+(1+r) ≤ m)
    (hk : 0 < K) (hK : 4*‖η.h‖ ≤ K) (ht : 0 ≤ t) (hv : speedFor K*t ≤ r) :
    ‖connected (bondEnergy η (univ : Finset (Fin n))) β (place a X)
        (evo (bondEnergy η (univ : Finset (Fin n))) t (place b W)) -
      bulkProbe η β X W i j r t‖ ≤ (4+3*C)*‖toCfg X‖*‖toCfg W‖ * ρ^r := by
  have h := open_field_measurement (conserves_zero η) conjTranspose_zero B hβ hc hq hq'
    X W i j a b ha hb ho hp hl hr hk hK ht hv
  simpa only [fieldEnergy_zero,HZ_all,connected,gibbs_scale,fieldProbe_zero] using h

end Kpz.ThermalState
