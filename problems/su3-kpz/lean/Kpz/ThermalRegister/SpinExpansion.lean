import Kpz.ThermalRegister.SpinTransport

/-!
# Two expansions of the one-step Casimir increment

The ordinary pairing gives the drift. The pairing weighted by the mixed
Casimir tests the size of the increment. In each case total spin symmetry
moves both derivatives to the input side of the gate.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}

namespace Casimir

variable {e : Fin (Sec.k+1) → ℝ} {R : Gate α d}
  {J : Fin N → Matrix ι ι ℂ} {X : Matrix ι ι ℂ} {c : ℝ}

lemma sq_sub (L H : Matrix ι ι ℂ) :
    hn (L-H)^2 = hn L^2 - 2*ip L H + hn H^2 := by
  simpa only [Matrix.one_mul, ip_self] using split_pair 1 L H conjTranspose_one

variable [Nonempty α] [NeZero d]

theorem drift_expansion (hr : Rotates R A S.V)
    (hc : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)
    (i : Fin (Sec.k+1)) (Y : Matrix α α ℂ) (hy : Sec.P i Y = Y) :
    ((d:ℝ) * hn Y^2) * drift (chain (A:=A) Sec R) e i =
      ∑ b, hn (change R S.V Y b)^2 - 2*∑ b, ip (current A Y b) (change R S.V Y b) := by
  have he : A.cas Y = (e i:ℂ) • Y := by simpa only [hy] using hc i Y
  have h (Z : PairM α (Fin d)) : ip Z (laplace (siteL A) Z) = energy (siteL A) Z :=
    (energy_eq (left_herm A) _).symm
  rw [← drift_eq hr hc i Y hy,← ip,increment,ip_sub',ip_scale',ip_self,h,
    ← push_hn R (vcj R.R Y),push_vcj,hn_aux,Fintype.card_fin,← current_norm A Y he,energy]
  simp_rw [← push_hn R (adM (siteL A _) (vcj R.R Y)),push_gradient hr,sq_sub]
  rw [sum_add_distrib,sum_sub_distrib,← Finset.mul_sum]
  ring

theorem weight_expansion (hr : Rotates R A S.V) (hX : Commute R.R (Xof A))
    (Y : Matrix α α ℂ) (c : ℝ) :
    ip (Xof A * vcj R.R Y) (increment A c (vcj R.R Y)) =
      ∑ b, ip (Xof A * change R S.V Y b) (change R S.V Y b) -
        2*∑ b, ip (Xof A * current A Y b) (change R S.V Y b) := by
  rw [increment,weighted_energy (left_herm A) (Xof_herm A) (pair_laplace A) _
    (weighted_zero hX Y) c,Finset.mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [← push_ip R,push_mul,push_fix hX,push_gradient hr,split_pair _ _ _ (Xof_herm A)]
  unfold current
  rw [pair_zero]
  ring

end Casimir

end Kpz.ThermalRegister
