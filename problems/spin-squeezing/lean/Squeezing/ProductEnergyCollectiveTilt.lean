module

public import Squeezing.ProductEnergyCollectiveRadial

@[expose] public section

/-!
# From charge levels to the selected orientation

A quarter-turn identifies the charge spectrum with the x-polarized
preparation. In the rotated basis the squared distance of the spin
from its selected value is diagonal. Its exponential moment therefore
controls the physical root mean square of this observable.
-/

noncomputable section
namespace Squeezing.ProductEnergy.Collective

open ChainOperators HybridCasimir HybridGibbs Conjecture Mixed Ward
open Velocity GibbsSymmetry GraphCost TowerIdentity
open QuarticThermal.Distance (law_pos sum_law log_law)

variable {N : ℕ} {K : Op N} {β J u m A : ℝ}

def quarter (N : ℕ) := propagator (jy N) (Real.pi/2)

theorem quarter_unitary (N : ℕ) : quarter N ∈ unitary (Op N) :=
  propagator_unitary (conjugate_symmetric N) _

theorem quarter_commute (hk : Rotational K) : Commute K (quarter N) :=
  (propagator_commutes hk.y.symm _).symm

theorem quarter_x (N : ℕ) : jx N * quarter N = quarter N * jz N := by
  have ht : quarter N = expo (jy N) AuxiliaryBlock.quarter := by
    unfold quarter propagator expo AuxiliaryBlock.quarter
    congr 2
    push_cast
    ring
  rw [ht]
  exact AuxiliaryBlock.quarter_turn (spin_algebra N).1 (spin_algebra N).2.1

variable (s : Spectrum K)

def basis : OrthonormalBasis (Fin (2^N)) ℂ (Space N) :=
  s.B.map (Unitary.linearIsometryEquiv ⟨quarter N,quarter_unitary N⟩)

theorem x_level (i : Fin (2^N)) : jx N (basis s i) = (s.m i:ℂ) • basis s i := by
  change jx N (quarter N (s.B i)) = (s.m i:ℂ) • quarter N (s.B i)
  rw [←mul_apply_eq_comp,quarter_x,mul_apply_eq_comp,s.hm,map_smul]

theorem casimir_level (i : Fin (2^N)) : casimir N (basis s i) = (s.E i:ℂ) • basis s i := by
  change casimir N (quarter N (s.B i)) = (s.E i:ℂ) • quarter N (s.B i)
  rw [←mul_apply_eq_comp,(quarter_commute (Rotational.total_spin _)).eq,
    mul_apply_eq_comp,s.hE,map_smul]

theorem selected_level (hk : Rotational K) (J m : ℝ) (i : Fin (2^N)) :
    selected K J m (basis s i) = (fieldE s J m i:ℂ) • basis s i := by
  have he : K (basis s i) = (s.b i:ℂ) • basis s i := by
    change K (quarter N (s.B i)) = (s.b i:ℂ) • quarter N (s.B i)
    rw [←mul_apply_eq_comp,(quarter_commute hk).eq,mul_apply_eq_comp,s.hb,map_smul]
  rw [selected,sub_apply,smul_apply,he,x_level,smul_smul,←sub_smul,fieldE,
    Complex.ofReal_sub,Complex.ofReal_mul (J*m)]

theorem selected_log (hk : Rotational K) (β J m : ℝ) :
    logZ (selected K J m) β = logZ (axial K J m) β := by
  rw [logZ_eq (selected_level (levels hk) hk _ _),logZ_eq (axial_level (levels hk) _ _)]

def frame (hk : Rotational K) (β J m : ℝ) :
    Frame (initial K β J m) (gibbsLog (selected K J m) β) where
  ι := Fin (2^N)
  finite := inferInstance
  basis := basis s
  p := prob s β J m
  pos := law_pos _ _
  sum := sum_law _ _
  eigen i := by
    have he := selected_level s hk J m
    rw [initial,Pointer.base,mul_apply_eq_comp,root_level he,map_smul,root_level he,
      smul_smul,←sq,←Complex.ofReal_pow,Real.sq_sqrt (law_pos _ _ _).le,prob]
  log_eigen i := by
    have he := selected_level s hk J m
    rw [gibbsLog,sub_apply,smul_apply,smul_apply,one_apply_eq_self,he,smul_smul,
      ←sub_smul,prob,log_law,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_neg,logZ_eq he]

theorem initial_density (hk : Rotational K) (β J m : ℝ) :
    GraphEnergy.Thermal.Density (initial K β J m) :=
  (frame (levels hk) hk β J m).density

theorem deviation_level (m : ℝ) (i : Fin (2^N)) :
    deviationX N (2*m) (basis s i) = ((s.m i-N*m:ℝ):ℂ) • basis s i := by
  rw [deviationX,sub_apply,smul_apply,one_apply_eq_self,x_level,←sub_smul,
    show (N:ℝ)*(2*m)/2=N*m by ring,Complex.ofReal_sub]

theorem radial_level (m : ℝ) (i : Fin (2^N)) :
    fluctuationOp N m (basis s i) = (radial s m i:ℂ) • basis s i := by
  rw [fluctuation_eq,add_apply,sub_apply,smul_apply,smul_apply,one_apply_eq_self,
    casimir_level,x_level,smul_smul,←sub_smul,←add_smul,radial]
  push_cast
  rfl

def radialBound (u m A : ℝ) := Real.sqrt (8*Real.exp A * midpointCost u m)/u

theorem radialBound_pos (hu : 0 < u) (hm : 0 < m) (A : ℝ) : 0 < radialBound u m A := by
  have hp := midpointCost_pos hu hm
  unfold radialBound
  positivity

theorem radial_rms (hN : 0 < N) (hk : Rotational K) (h : Peak K β J m A) :
    rms (initial K β J m) (fluctuationOp N m) ≤ radialBound (β*J/2) m A * N := by
  let U := β*J/2
  let F := fluctuationOp N m
  let t := levels hk
  have hu : 0 < U := h.scale
  have hn : 0 < (N:ℝ) := by positivity
  have hp := radialBound_pos hu h.radius A
  apply le_of_sq_le_sq _ (mul_nonneg hp.le hn.le)
  rw [(frame t hk β J m).rms_eq]
  change ∑ i, prob t β J m i * ‖F (basis t i)‖^2 ≤ _
  have hh (i) : ‖F (basis t i)‖^2 ≤
      ((N:ℝ)/U)^2 * 8 * Real.exp (U*radial t m i/N/2) := by
    have hr := (radial_nonneg t m i).2
    have hx := Real.pow_div_factorial_le_exp (U*radial t m i/N/2) (by positivity) 2
    norm_num at hx
    rw [show F (basis t i) = _ from radial_level t m i,norm_smul,(basis t).norm_eq_one,
      mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    have ho := mul_le_mul_of_nonneg_left hx (show 0 ≤ ((N:ℝ)/U)^2 * 8 by positivity)
    apply le_trans _ ho
    exact le_of_eq (by field_simp; ring)
  apply le_trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hh i)
    (show 0 ≤ prob t β J m i from (law_pos _ _ _).le))
  simp_rw [mul_left_comm (prob t β J m _) (((N:ℝ)/U)^2 * 8),←Finset.mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (radial_exp t hN h) (by positivity))
  change _ ≤ (radialBound U m A*N)^2
  have ht := midpointCost_pos hu h.radius
  conv_rhs => rw [radialBound,mul_pow,div_pow,Real.sq_sqrt (by positivity)]
  exact le_of_eq (by unfold U; ring)

end Squeezing.ProductEnergy.Collective
