import Kpz.ModeExclusion.FluxSweep
import Kpz.ThermalTransport.TrainCost
import Kpz.Profile.ScatterGapContraction

/-!
# A uniform interval bound for the change of energy current

In any finite projection the sum has only two endpoint values.
Unitarity bounds both independently of the length of the projection,
allowing a direct passage to the Hilbert space.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ} {x y : ℤ} {v w : Hs d}
open Kpz.LaxFamily Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Optical
open Kpz.Profile.Cut.Innovation

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n a s : ℕ}
  {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)
  (R : RectangleModule ι d a s) (ha₁ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)
open Kpz.Rows.Finite Kpz.ThermalTransport.Auxiliary Kpz.ThermalState
variable {L j : ℕ} (b : ℤ)
open scoped Kronecker

open Kpz.Singlet (adB adB_eq_Kb adB_eq_zero Kfun_eq_sum_adB)

namespace Train

open scoped Matrix.Norms.L2Operator

def endpoint (G : Gate ι d) (w : ℂ) (hj : j+2 ≤ L) : Hs d :=
  emb b L (ptrA (potential b G w hj))

lemma norm_endpoint (G : Gate ι d) (w : ℂ) (hj : j+2 ≤ L) :
    ‖endpoint b G w hj‖ ≤ 2+‖w‖ := by
  have hh : ‖hSite ι d b L j‖ ≤ 1 := by
    refine (norm_siteHom ι _).trans_eq ?_
    rw [Gate.bondF_eq_padL _ _ hj,swapBond_h,padL_Psw01 hj,
      norm_unitary (Psw_unitary (ne_succ_fin hj))]
  let A := G.Rg (⟨j,Nat.lt_of_succ_lt hj⟩ : Fin L)
  let V := G.Uk (r:=L) (j+2)
  let U := G.Uk (r:=L) j
  let F := act (hSite ι d b L j) A + w • 1
  have hA : ‖A‖ = 1 := norm_unitary (G.Rg_unitary _).1
  have hV : ‖Vᴴ‖ = 1 := (Matrix.l2_opNorm_conjTranspose _).trans (norm_unitary (G.Uk_unitary _).1)
  have hU : ‖U‖ = 1 := norm_unitary (G.Uk_unitary _).1
  have hF : ‖F‖ ≤ 2+‖w‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [act,norm_smul,norm_smul,Complex.norm_I,one_mul,norm_one,mul_one]
    refine add_le_add_left ?_ _
    refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
    rw [hA,one_mul,mul_one]
    linarith
  rw [endpoint,norm_emb,←normalizedHS_eq_nrmA]
  refine (normalizedHS_op_le _).trans ((norm_ptrA _).trans ?_)
  change ‖Vᴴ * F * U‖ ≤ _
  refine (norm_mul_le _ _).trans ?_
  rw [hU,mul_one]
  exact (norm_mul_le _ _).trans (by rw [hV,one_mul];exact hF)

lemma projected_step (hP : S.h = swapM) (u : ℝ) (hj : j+3 ≤ L) :
    let G := R.realGate S hS ha.le ha₁ u
    let w := readScale a s u
    Complex.I • EL (Iv b L) (change G (b+j+1)) =
      w • (endpoint b G w (j:=j+1) hj - endpoint b G w (j:=j) (L:=L) (by omega)) := by
  intro G w
  have hj' : eFlux d (b+j+1) = emb b L (flux d b L j) := by
    rw [flux_in b j hj,flux,act,Ring.lie_def,Nat.cast_add,Nat.cast_one,←add_assoc]
  have hx := emb_mem b (flux d b L j)
  have h := congrArg (fun X => emb b L (ptrA X)) (potential_step hS R ha₁ ha b hP u hj)
  rw [Rows.ptrA_smul,ptrA_sub',Gate.ptrA_siteHomG,emb_smul,emb_sub,Rows.ptrA_smul,ptrA_sub',
    emb_smul,emb_sub] at h
  rw [change,hj',map_sub,G.EL_Trow (HL_mono (Iv_subset_Iic b L) hx),
    EL_of_mem hx,toMat_emb]
  exact h

lemma projected_sum (hP : S.h = swapM) (u : ℝ) (k : ℕ) (hk : j+k+2 ≤ L) :
    let G := R.realGate S hS ha.le ha₁ u
    let w := readScale a s u
    Complex.I • EL (Iv b L) (∑ i ∈ range k, change G (b+(j+i:ℕ)+1)) =
      w • (endpoint b G w (j:=j+k) hk - endpoint b G w (j:=j) (L:=L) (by omega)) := by
  intro G w
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,map_add,smul_add,ih (by omega),
      projected_step hS R ha₁ ha b hP u (j:=j+k) hk,←smul_add]
    congr 1
    abel

theorem change_sum (hP : S.h = swapM) (u : ℝ) (k j : ℕ) :
    let G := R.realGate S hS ha.le ha₁ u
    let w := readScale a s u
    ‖∑ i ∈ range k,change G (j+i:ℕ)‖ ≤ ‖w‖ * (2*(2+‖w‖)) := by
  intro G w
  refine le_of_tendsto (tendsto_EL_box _).norm ?_
  filter_upwards [eventually_ge_atTop (j+k+1)] with N hN
  let m := N-1+j
  have hk : m+k+2 ≤ 2*N+1 := by unfold m;omega
  have h := projected_sum hS R ha₁ ha (-(N:ℤ)) hP u k hk
  have he (i : ℕ) : -(N:ℤ)+((m+i:ℕ):ℤ)+1 = (j+i:ℕ) := by unfold m;omega
  simp_rw [he] at h
  rw [←one_mul ‖_‖,←Complex.norm_I,←norm_smul,h,norm_smul]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
  rw [two_mul (2+‖w‖)]
  exact add_le_add (norm_endpoint _ _ _ _) (norm_endpoint _ _ _ _)

end Train
end Kpz.ModeExclusion.Microscopic
