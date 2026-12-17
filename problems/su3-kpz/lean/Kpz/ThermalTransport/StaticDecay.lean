import Kpz.ThermalTransport.Static
import Kpz.ThermalState.Decay
import Kpz.Profile.ScatterTransport

/-!
# Support and norm conversion for Gibbs correlations

A local observable supported in an interval of radius r can be placed
in a larger box by a unital star homomorphism. Its operator norm in the
box is bounded by its Hilbert–Schmidt norm on the original interval.
Thus the finite open-chain decay estimate costs an exponential factor
in the two support radii and remains uniform in the box length.
-/

noncomputable section

open Filter Matrix Kpz.Setting Kpz.Rows Kpz.CurrentBound Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Topology ComplexConjugate

namespace Kpz.ThermalTransport

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ}
    {v w : Loc d} {r s : ℕ} {M : ℝ}

/-- A translated local operator in a box centered at zero. -/
theorem box_shift (v : Loc d) (m : ℤ) (n : ℕ) :
    inBox n 0 (translate m v) = inBox n (-m) v := by
  simpa using inBox_translate n (-m) m v

theorem Supported.before (hv : Supported v r) (n : ℕ) :
    Before (n+1+r+1) (inBox n 0 v) := by
  intro i hi
  apply comm_toMat hv
  simp only [Iv,Set.mem_ofPred_eq]
  push_cast
  omega

theorem Supported.after (hv : Supported v r) (n m : ℕ) (hr : r ≤ n+1+m) :
    After (n+1+m-r) (inBox n 0 (translate m v)) := by
  rw [box_shift]
  intro i hi
  apply comm_toMat hv
  simp only [Iv,Set.mem_ofPred_eq]
  push_cast
  omega

/-- The dimension factor belongs to the original support, independently
of how many identity operators are adjoined in a larger box. -/
theorem Supported.op_norm (hv : Supported v r) (n m : ℕ) (h : r + m ≤ n+1) :
    ‖inBox n (-(m:ℤ)) v‖ ≤ (d:ℝ)^(2*r+1) * ‖v‖ := by
  let Y := toMat (-(r:ℤ)) (2*r+1) (v : Hs d)
  let o := n+1+m-r
  let b : ℤ := -(m:ℤ)-(n+1:ℤ)
  have ho : o + (2*r+1) ≤ edges n+1 := by unfold o edges; omega
  have he : padL d b (edges n+1) o (2*r+1) Y = inBox n (-(m:ℤ)) v := by
    rw [padL_apply,show b + (o:ℤ) = -(r:ℤ) by unfold b o; omega,emb_eq_of_mem hv]
    rfl
  have hn : nrmA Y = ‖v‖ := by
    rw [← norm_emb (-(r:ℤ)),emb_eq_of_mem hv]; rfl
  rw [nrmA_eq] at hn
  have hd : (1:ℝ) ≤ d := by exact_mod_cast NeZero.one_le
  have hd' := one_le_pow₀ hd (n := 2*r+1)
  have hs : 0 < Real.sqrt ((d:ℝ)^(2*r+1)) := by positivity
  rw [div_eq_iff hs.ne'] at hn
  rw [← he]
  refine (Experiment.norm_padL_le ho _ _).trans ((Profile.Scatter.operator_le_hn Y).trans ?_)
  rw [hn,mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_self_iff.mpr (.inr hd')) (norm_nonneg _)

/-- The number of two-sided buffer steps available between two supports. -/
def steps (m r s : ℕ) := (m - (r+s+2))/2

theorem finite_covariance_bound (B : Buffer M) (hβ : correctionBound η (β/2) ≤ M)
    (hv : Supported v r) (hw : Supported w s) (m n : ℕ) (hn : r+s+m ≤ n) :
    ‖covariance (chainH η n) (inBox n 0 v) (inBox n 0 (translate m w)) β‖ *
        B.q^(steps m r s) ≤
      B.coeff * ((d:ℝ)^(2*r+1) * ‖v‖) * ((d:ℝ)^(2*s+1) * ‖w‖) := by
  have h := finite_decay η (Finset.univ : Finset (Fin (edges n))) B hβ
    (hv.before n).adjoint (hw.after n m (by omega)) (by unfold edges; omega)
    (t := steps m r s) (by unfold steps; omega)
  have he : bondEnergy η (Finset.univ : Finset (Fin (edges n))) = chainH η n := by
    rw [bondEnergy,chainH,Yangian.HZ_bonds]
  rw [he,Matrix.l2_opNorm_conjTranspose] at h
  have h₁ : ‖inBox n 0 v‖ ≤ (d:ℝ)^(2*r+1) * ‖v‖ := by
    simpa using hv.op_norm n 0 (by omega)
  have h₂ : ‖inBox n 0 (translate m w)‖ ≤ (d:ℝ)^(2*s+1) * ‖w‖ := by
    rw [box_shift]
    exact hw.op_norm n m (by omega)
  have hc := B.coeff_pos
  exact h.trans (by gcongr)

end Kpz.ThermalTransport
