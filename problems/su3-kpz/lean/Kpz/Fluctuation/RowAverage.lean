import Kpz.Fluctuation.LimitMultiplier

/-!
# Integrating the continuum rows

A weighted integral of the action on each vector defines a bounded
operator. Reversing the orientation gives its adjoint.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

open Kpz.Transport Kpz.Fibre Kpz.Profile.Cut Kpz.ZeroMomentum

variable {q : Mat (Fin d)} {b : ℕ → ℤ} {t : ℝ} {X Y : ℕ → Hs d}

open UniformSpace

open MeasureTheory Kpz.Profile.Gauge Kpz.Profile.Gauge.Shear Contact Contact.Scales Optical Scatter.Cell
variable {m : ℕ} {S : Kpz.LaxFamily.Setting m d}
  (hS : IsDefiningSU S) {s k' : ℕ → ℕ} {u z : ℕ → ℝ} {r v ε : ℝ}

variable (C : Cutoff) (he : 0 < ε) (i : Fin (d-1)) (o : Bool)

def rowIntegral : Space d →ₗ[ℂ] Space d where
  toFun x := ∫ p in Shear.upper, (unitWeight C d p:ℂ) • continuumRow hS i o he p x
  map_add' x y := by
    simp only [map_add,smul_add]
    exact integral_add (row_integrable hS C i o he x) (row_integrable hS C i o he y)
  map_smul' c x := by
    simp only [map_smul,RingHom.id_apply,← integral_smul]
    exact integral_congr_ae (.of_forall fun p => smul_comm _ _ _)

def rowAverage : Operator d :=
  (rowIntegral hS C he i o).mkContinuous (∫ p in Shear.upper, |unitWeight C d p|) (by
    intro x
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le ((unit_integrable C d).abs.mul_const ‖x‖)
      (.of_forall fun p => ?_)
    simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs,LinearIsometry.norm_map]
    exact le_rfl)

lemma rowAverage_apply (x : Space d) :
    rowAverage hS C he i o x =
      ∫ p in Shear.upper, (unitWeight C d p:ℂ) • continuumRow hS i o he p x := rfl

theorem rowAverage_adjoint :
    star (rowAverage hS C he i o) = rowAverage hS C he i (!o) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    rowAverage_apply,rowAverage_apply,← integral_inner (row_integrable hS C i (!o) he x),
    ← inner_conj_symm _ x,← integral_inner (row_integrable hS C i o he y),← integral_conj]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [inner_smul_right,map_mul,Complex.conj_ofReal,inner_conj_symm]
  rw [← (continuumRow hS i (!o) he p).inner_map_map (continuumRow hS i o he p y) x,
    continuumRow_inverse]

lemma rowAverage_commute {V : Operator d}
    (hc : ∀ p x, continuumRow hS i o he p (V x) = V (continuumRow hS i o he p x)) :
    Commute (rowAverage hS C he i o) V := by
  apply ContinuousLinearMap.ext
  intro x
  rw [mul_apply_eq_comp,mul_apply_eq_comp,
    rowAverage_apply,rowAverage_apply,← V.integral_comp_comm (row_integrable hS C i o he x)]
  exact integral_congr_ae (.of_forall fun p => by simp only [map_smul,hc])

lemma rowAverage_shift (hb : Located b) :
    Commute (rowAverage hS C he i o) (shift d hb).toContinuousLinearMap :=
  rowAverage_commute hS C he i o (continuumRow_shift hS hb i o he)

theorem averages_commute {δ : ℝ} (D : Cutoff) (hd : 0 < δ) (j : Fin (d-1)) (l : Bool) :
    Commute (rowAverage hS C he i o) (rowAverage hS D hd j l) := by
  refine rowAverage_commute hS C he i o (fun p => ?_)
  have hc : Commute (rowAverage hS D hd j l) (continuumRow hS i o he p).toContinuousLinearMap :=
    rowAverage_commute hS D hd j l (fun q => continuumRow_commute hS j i l o hd he q p)
  exact DFunLike.congr_fun hc.symm.eq

end Kpz.Fluctuation
