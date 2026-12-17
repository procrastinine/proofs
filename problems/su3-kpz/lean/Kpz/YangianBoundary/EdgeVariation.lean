import Kpz.YangianBoundary.Pole

/-!
# Variation of the physical rational scattering matrix

The edge calculation is additive under multiplication of normalized
phases. Connectivity of the tensor-product graph then gives all
amplitudes with the same scalar subtraction at the root.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic
open scoped ContDiff

variable {N d L : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {p : Fin L}

lemma label_variation (j : Fin Q.size) :
    Variation (fun u t => star (Q.z (-u) j) * Q.z (t-u) j)
      (fun _ => 1) (fun t => (t:ℂ)*(-Complex.I*((Q.S.pair.x j:ℂ) - Q.S.pair.x Q.root))) := by
  refine along_graph (p := fun k => Variation
    (fun u t => star (Q.z (-u) k) * Q.z (t-u) k)
    (fun _ => 1) (fun t => (t:ℂ)*(-Complex.I*((Q.S.pair.x k:ℂ) - Q.S.pair.x Q.root))))
      Q.S.pair.preconnected (root := Q.root) ?_ ?_ j
  · simp only [Q.labels.root_value,star_one,one_mul,sub_self,mul_zero]
    exact Variation.fixed contDiff_const
  · intro l k e hk
    have h := Pole.phase_variation (sub_ne_zero.mpr (Q.labels.gaps e))
    refine (h.product hk).congr ?_ (by simp) ?_
    · intro u t
      rw [Q.labels.step e, Q.labels.step e,star_mul]
      ring
    · intro t
      rw [Complex.ofReal_sub]
      ring

def shiftedPair := pairX V V - (Q.S.pair.x Q.root:ℂ) • 1

omit [NeZero d] in
lemma shifted_herm : (shiftedPair Q)ᴴ = shiftedPair Q := by
  simp only [shiftedPair,pairX,conjTranspose_sub,conjTranspose_sum,conjTranspose_kronecker,
    conjTranspose_smul,V.herm,conjTranspose_one,Complex.star_def,Complex.conj_ofReal]

omit [NeZero d] in
lemma shifted_sum :
    ∑ j, ((Q.S.pair.x j:ℂ) - Q.S.pair.x Q.root) • Q.S.pair.P j = shiftedPair Q := by
  simp only [sub_smul,← Q.S.pair.eig,Finset.sum_sub_distrib,← Finset.mul_sum,
    ← Finset.smul_sum,Q.S.pair.complete,mul_one,shiftedPair]

def slope (X : Mat (Fin d × Fin d)) (t : ℝ) := (-Complex.I*(t:ℂ)) • X

theorem pair_variation :
    Variation (fun u t => (Q.R (-u))ᴴ * Q.R (t-u)) (fun _ => 1) (slope (shiftedPair Q)) := by
  let T := fun j => ((ContinuousLinearMap.id ℂ ℂ).smulRight (Q.S.pair.P j)).restrictScalars ℝ
  have h := Variation.sum univ (fun j _ => (label_variation Q j).map (T j))
  refine h.congr ?_ ?_ ?_
  · intro u t
    rw [RationalSquare.R,RationalSquare.R,Q.S.pair.op_star,Q.S.pair.op_mul]
    rfl
  · intro t
    change ∑ j, (1:ℂ) • Q.S.pair.P j = 1
    simp only [one_smul,Q.S.pair.complete]
  · intro t
    rw [slope,← shifted_sum,Finset.smul_sum]
    refine sum_congr rfl fun j _ => ?_
    change ((t:ℂ)*(-Complex.I*((Q.S.pair.x j:ℂ)-Q.S.pair.x Q.root))) • Q.S.pair.P j = _
    rw [smul_smul]
    congr 1
    ring

lemma gate_variation {i : Fin L} (hi : p ≠ i) :
    Variation (fun u t => (pair hi (Q.R (-u)))ᴴ * pair hi (Q.R (t-u)))
      (fun _ => 1) (fun t => (-Complex.I*(t:ℂ)) • pair hi (shiftedPair Q)) := by
  have h := (pair_variation Q).map ((pair hi).toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  refine h.congr ?_ ?_ ?_
  · intro u t
    change pair hi _ = _
    rw [map_mul, pair_star]
  · intro t
    exact map_one (pair hi)
  · intro t
    exact map_smul (pair hi) _ _

end Kpz.Yangian.BoundaryRow
