import Kpz.ModeExclusion.PulseReadout
import Kpz.ModeExclusion.PulseDynamics
import Kpz.ModeExclusion.FreshProjection

/-!
# A scalar pulse as a product tested against bounded observables
-/
noncomputable section

open Matrix Finset Filter Topology Kpz.Rows Kpz.Setting Kpz.Lax Kpz.ThermalState
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Cut
open scoped Matrix.Norms.L2Operator InnerProductSpace
namespace Kpz.ModeExclusion.Quantum
variable {d L m : ℕ} [NeZero d] {x y z : Hs d} {K : ℝ}


open Microscopic Kpz.Fibre

lemma pair_prefix (b : ℤ) {j : ℕ} (hj : j < L) (q : Matrix (Fin d) (Fin d) ℂ)
    (P : Obs d j) :
    observe d (fresh q (b+j) (emb b j P)) = pair d (emb b j P) (qv q (b+j)) := by
  rw [fresh_prefix b hj,←pair_emb]
  have e : 0+j ≤ L := by omega
  rw [←Bond.padL_shift 0 b,zero_add,emb_padL e,emb_loc]
  simp

lemma pair_fresh {i : ℤ} (hx : x ∈ HL (Set.Iic (i-1))) (q : Matrix (Fin d) (Fin d) ℂ) :
    observe d (fresh q i x) = pair d x (qv q i) := by
  refine tendsto_nhds_unique (((observe d).continuous.tendsto _).comp
    (tendsto_EL_box (fresh q i x))) ?_
  refine (pair_tendsto (tendsto_EL_box x) (tendsto_const_nhds (x:=qv q i))).congr' ?_
  filter_upwards [eventually_ge_atTop i.natAbs] with n hn
  let j := (i+n).toNat
  have hj : j < 2*n+1 := by unfold j;omega
  have e : i = -(n:ℤ)+j := by unfold j;omega
  rw [e] at hx
  rw [Function.comp_apply,e,project_fresh _ hj _ hx,project_left hj.le hx,
    ←emb_toMat,pair_prefix _ hj]

lemma fresh_norm {i : ℤ} (hx : x ∈ HL (Set.Iic (i-1))) (q : Matrix (Fin d) (Fin d) ℂ) :
    ‖fresh q i x‖ = ‖qv q i‖*‖x‖ := by
  apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
  have h := congrArg norm (fresh_inner hx hx q q)
  simpa [inner_self_eq_norm_sq_to_K,norm_mul,mul_pow] using h

end Kpz.ModeExclusion.Quantum
