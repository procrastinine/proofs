import Kpz.ThermalPressure.LazyCellGap
import Kpz.ThermalPressure.LazyCellCasimir
import Kpz.ThermalPressure.LazyOddFusion

/-!
# The split gate on grouped fundamental spins
-/

noncomputable section

open Matrix Finset Kpz.CurrentBound Kpz.LaxFamily Kpz.Lax
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Gap Kpz.Profile.Casimir
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalPressure.HalfLine

namespace OddCell

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  {M B X Y Z : Matrix α α ℂ} {r D c ε : ℝ}

open Kpz.Yangian Kpz.Rows Kpz.Rows.Gate Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary
open Kpz.Yangian.Cells

variable {d m j : ℕ} [NeZero d] {R : Gate α d}

local notation "C" => Kpz.ThermalCurrent.Quadratic.singleton


variable {S : Tensor α d} {K : ℝ}

omit [Nonempty α] [NeZero d] in
lemma tensor_turn (h : Brackets S (gateTensor R)) (i : Fin (d*d)) :
    Commute R.R (auxHom α (Fin d) (spins S i) +
      siteHom α (Fin d) (spins (definingSite d) i)) := by
  have hu := total_commute h (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  rw [gateTensor,AlgEquiv.apply_symm_apply] at hu
  exact hu.symm

lemma tensor_size (hs : Sᴴ = S) (he : laplace S X = ((2*(d:ℝ):ℝ):ℂ) • X)
    (hk : 0 < K) (hc : 0 ≤ c) (hck : c*K ≤ 2) (z : ℂ) :
    hn (adM ((c:ℂ) • (flatten S + z • 1)) (auxHom α (Fin d) X)) ≤
      Real.sqrt d * ((4/K)*hn X) := by
  let Y := auxHom α (Fin d) X
  have ha : adM (flatten S + z • 1) Y = adM (flatten S) Y := by
    rw [ad_apply,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
      one_mul,mul_one,add_sub_add_right_eq_sub,ad_apply]
  have hd : hn (adM (flatten S) Y) ≤ 2 * Real.sqrt d * hn X := by
    apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (hn_nonneg _))
    rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    dsimp only [Y]
    rw [laplace_energy hs he]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (sq_nonneg (hn X))]
  change hn (adM _ Y) ≤ _
  rw [ad_smul_left,ha,hn_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
  calc
    _ ≤ c * (2 * Real.sqrt d * hn X) := mul_le_mul_of_nonneg_left hd hc
    _ = Real.sqrt d * ((c*2)*hn X) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      apply mul_le_mul_of_nonneg_right _ (hn_nonneg _)
      rw [le_div_iff₀ hk]
      linarith

open RectangleModule

variable {a s : ℕ}

lemma paired_brackets (P : RectangleModule α d a s) (ha₀ : 1 ≤ a)
    (ha : a < d) (hs : 1 ≤ s) (u t : ℝ) (ht : |t| ≤ 1) :
    Brackets P.chargeTensor P.chargeTensor ∧
    Brackets P.chargeTensor (gateTensor (P.pairedAsGate ha₀ ha hs u t ht)) := by
  have he : P.shiftedSpin u = P.chargeTensor +
      ((chargeCenter d a s:ℂ)+2 * -(Complex.I * (u:ℂ))) • 1 := by
    rw [shiftedSpin,chargeTensor,add_smul,← add_assoc,sub_add_cancel]
  let z := (chargeCenter d a s:ℂ)+2 * -(Complex.I * (u:ℂ))
  have h₁ := (P.chargeTensor_covariant ha u).action.left_scalar (-z)
  have h₂ := (P.paired_quadratic ha₀ ha hs ht u).action.left_scalar (-z)
  rw [he,neg_smul,add_neg_cancel_right] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem paired_large (P : RectangleModule α d a s) (ha₀ : 1 ≤ a)
    (ha : a < d) (hs : 1 ≤ s) (u t : ℝ) (ht : |t| ≤ 1)
    (m : ℕ) [NeZero m] (hm : 2 ≤ m) (ho : Odd m)
    (hk : threshold m ≤ halfWidth a s + |u|) :
    AdjointGap (cellGate (P.pairedAsGate ha₀ ha hs u t ht) m)
      (spins P.chargeTensor) (cost m * (halfWidth a s + |u|)) := by
  obtain ⟨hb,hg⟩ := paired_brackets P ha₀ ha hs u t ht
  apply large_gap hm ho hk (tensor_turn hg) (adjoint_gap_paired P ha₀ ha hs u t ht)
    (paired_shape P ha₀ ha hs u t ht)
  intro F hF X hX
  have hp := P.chargeTensor_covariant ha u
  have hw := width_ge_one ha₀ hs
  have h := scale_bounds hw ht u
  have hd : P.totalSpin = flatten P.chargeTensor + (chargeCenter d a s:ℂ) • 1 := by
    rw [totalSpin,chargeTensor,map_sub,map_smul,map_one,sub_add_cancel]
  rw [hd]
  exact tensor_size hp.adj (spin_laplace hb hp.zero F hF hX)
    (by linarith [abs_nonneg u]) h.1 h.2.1 _


end OddCell

end Kpz.ThermalPressure.HalfLine
