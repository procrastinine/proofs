import Kpz.ThermalState.RealCone
import Kpz.ThermalState.Window
import Kpz.ThermalState.Decay
import Kpz.Yangian.Place

/-!
# An interior two-time measurement in different finite intervals

After truncation, the time-evolved local operator is literally
the same matrix in each interval, padded by identities. A single
static boundary estimate therefore controls the entire two-time
measurement, including its centering.
-/

noncomputable section

open Matrix Finset Kpz.Singlet Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalState

variable {d n m o w r : ℕ} [NeZero d] {η : Bond d} {t K β M : ℝ}

theorem pad_evo (h : o + m ≤ n) (H A : Obs d m) (t : ℝ) :
    padL d 0 n o m (evo H t A) =
      evo (padL d 0 n o m H) t (padL d 0 n o m A) := by
  rw [← evo_imaginary,← evo_imaginary,imaginary,imaginary,
    padL_mul h,padL_mul h,pad_weight h,pad_weight h,map_smul]

theorem pad_nearH (η : Bond d) (h : o + (m+1) ≤ n+1)
    (i : Fin (m+1)) (k : Fin (n+1)) (hk : k.val = o+i.val)
    (hl : r ≤ i.val) (hr : i.val+r ≤ m) :
    padL d 0 (n+1) o (m+1) (nearH η i r) = nearH η k r := by
  rw [nearH,bondEnergy,map_sum,nearH,bondEnergy]
  refine sum_bij (fun j _ => ⟨o+j.val,by omega⟩) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_ballBonds] at hj ⊢
    omega
  · intro j _ j' _ he
    simp only [Fin.ext_iff] at he
    omega
  · intro j hj
    simp only [mem_ballBonds] at hj
    refine ⟨⟨j.val-o,by omega⟩,?_,?_⟩ <;> simp only [mem_ballBonds,Fin.ext_iff] <;> omega
  intro j _
  rw [pad_bond η h,Int.natCast_add]

theorem norm_place (W : Two d) (j : Fin n) : ‖place j W‖ ≤ ‖toCfg W‖ :=
  Kpz.Experiment.norm_padL_le (by omega) _ _

theorem supported_place (W : Two d) (j : Fin n) : SupportedAt j.castSucc 1 (place j W) := by
  intro i hi
  by_cases hi' : i.val < j.val
  · exact pad_after (toCfg W) i hi'
  refine pad_before (toCfg W) i ?_
  simp only [offset,Fin.val_castSucc] at hi
  omega

/-- The second index is the centre of the interval on which the
truncated dynamics acts. -/
def probeAt (η : Bond d) (W : Two d) (j : Fin n) (r : ℕ) (t : ℝ) :=
  evo (nearH η j.castSucc (1+r)) t (place j W)

theorem pad_probeAt (η : Bond d) (W : Two d) (t : ℝ) (h : o + (m+1) ≤ n+1)
    (j : Fin m) (k : Fin n) (hk : k.val = o+j.val)
    (hl : 1+r ≤ j.val) (hr : j.val+(1+r) ≤ m) :
    padL d 0 (n+1) o (m+1) (probeAt η W j r t) = probeAt η W k r t := by
  rw [probeAt,probeAt,pad_evo h,pad_place h j k hk,
    pad_nearH η h j.castSucc k.castSucc hk hl hr]

theorem probeAt_norm (η : Bond d) (W : Two d) (j : Fin n) (r : ℕ) (t : ℝ) :
    ‖probeAt η W j r t‖ ≤ ‖toCfg W‖ := by
  rw [probeAt,nearH,opnorm_evo (bondEnergy_herm η _)]
  exact norm_place W j

theorem probeAt_support (η : Bond d) (W : Two d) (j : Fin n) (r : ℕ) (t : ℝ) :
    SupportedAt j.castSucc (1+r) (probeAt η W j r t) :=
  (supported_place W j).evolved η (by omega) t

/-- A uniform estimate for all times before the light cone reaches
the boundary of the truncation interval. -/
theorem cone_decay
    (hv : (2*K / Real.log (3/2))*t ≤ r) :
    (1/2:ℝ)^r * Real.exp (2*K*t) ≤ (3/4:ℝ)^r := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 3/2))] at hv
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv) (by positivity :
    0 ≤ (1/2:ℝ)^r)).trans_eq ?_
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<3/2),← mul_pow]
  norm_num

end Kpz.ThermalState
