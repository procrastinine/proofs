import Kpz.ThermalRegister.LogHit
import Kpz.ThermalCurrent.VertexGenerator

/-!
# Comparing energies of left, site and total spins

The partial Casimir cannot increase by an unbounded factor in
one step. This follows by comparing sums of squared matrix
commutators and uses no highest-weight selection rule.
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

def laplace (J : Fin N → Matrix ι ι ℂ) (X : Matrix ι ι ℂ) :=
  ∑ b, adM (J b) (adM (J b) X)

def energy (J : Fin N → Matrix ι ι ℂ) (X : Matrix ι ι ℂ) :=
  ∑ b, hn (adM (J b) X)^2

theorem ad_symm {T : Matrix ι ι ℂ} (ht : Tᴴ = T) (X Y : Matrix ι ι ℂ) :
    pairing (adM T X) Y = pairing X (adM T Y) := by
  simp only [pairing,ad_apply,conjTranspose_sub,conjTranspose_mul,ht,
    sub_mul,mul_sub,Matrix.trace_sub,Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm T (Xᴴ*Y),Matrix.mul_assoc]

theorem energy_eq (hj : ∀ b, (J b)ᴴ = J b) (X : Matrix ι ι ℂ) :
    energy J X = (pairing X (laplace J X)).re := by
  simp only [laplace, energy, pairing_sum', Complex.re_sum]
  exact sum_congr rfl fun b _ => by rw [← ad_symm (hj b), pairing, hn_sq]

theorem eigen_energy (hj : ∀ b, (J b)ᴴ = J b) (he : laplace J X = (c:ℂ) • X) :
    energy J X = c * hn X^2 := by
  rw [energy_eq hj,he,pairing_smul',Complex.re_ofReal_mul,pairing,hn_sq]

lemma hn_sub (X Y : Matrix ι ι ℂ) :
    hn (X-Y)^2 ≤ 2 * hn X^2 + 2 * hn Y^2 := by
  have he := hn_add_le X (-Y)
  rw [hn_neg, ← sub_eq_add_neg] at he
  exact le_trans (pow_le_pow_left₀ (hn_nonneg _) he _) (by nlinarith [sq_nonneg (hn X - hn Y)])

lemma left_sum (hj : ∀ b, (J b)ᴴ = J b) (h : ∑ b, J b * J b = (c:ℂ) • 1)
    (X : Matrix ι ι ℂ) :
    ∑ b, hn (J b * X)^2 = c*hn X^2 := by
  simp only [hn_sq,conjTranspose_mul,hj,Matrix.mul_assoc, ← Complex.re_sum,← Matrix.trace_sum]
  simp_rw [← Matrix.mul_assoc (J _) (J _) X]
  rw [← mul_sum,← sum_mul,h,smul_mul_assoc,Matrix.one_mul,mul_smul_comm,trace_smul,
    smul_eq_mul,Complex.re_ofReal_mul]

lemma right_sum (hj : ∀ b, (J b)ᴴ = J b) (h : ∑ b, J b * J b = (c:ℂ) • 1)
    (X : Matrix ι ι ℂ) :
    ∑ b, hn (X * J b)^2 = c*hn X^2 := by
  have he (Y : Matrix ι ι ℂ) : hn Yᴴ^2 = hn Y^2 := by
    rw [hn_sq,hn_sq,conjTranspose_conjTranspose,Matrix.trace_mul_comm]
  rw [← he X,← left_sum hj h]
  exact sum_congr rfl fun b _ => by rw [← he (X * J b),conjTranspose_mul,hj]

theorem energy_bound (hj : ∀ b, (J b)ᴴ = J b) (h : ∑ b, J b * J b = (c:ℂ) • 1)
    (X : Matrix ι ι ℂ) :
    energy J X ≤ 4*c*hn X^2 := by
  unfold energy
  refine (sum_le_sum fun b _ => hn_sub (J b * X) (X * J b)).trans_eq ?_
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,left_sum hj h,right_sum hj h]
  ring

theorem energy_compare (T D : Fin N → Matrix ι ι ℂ) (X : Matrix ι ι ℂ) :
    energy T X ≤ 2 * energy (fun b => T b+D b) X + 2 * energy D X := by
  rw [energy,energy,energy,Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  have he : adM (T b) X = adM (T b + D b) X - adM (D b) X := by
    simp only [ad_apply,add_mul,mul_add]
    abel
  rw [he]
  exact hn_sub _ _

variable [Nonempty α]

lemma eigen_nonneg (hc : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)
    (i : Fin (Sec.k+1)) : 0 ≤ e i := by
  obtain ⟨X,hx⟩ := sector_witness Sec i
  have hp : 0 < hn (Sec.P i X) := lt_of_le_of_ne (hn_nonneg _) (fun h => hx (hn_eq_zero h.symm))
  apply nonneg_of_mul_nonneg_left _ (sq_pos_of_pos hp)
  rw [← eigen_energy A.herm (show laplace A.T _ = _ from hc i X)]
  exact sum_nonneg fun _ _ => sq_nonneg _

lemma eigen_zero (hc : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X) :
    e 0 = 0 := by
  have he := hc 0 1
  rw [Sec.P_zero_apply, ← ntr, ntr_one, one_smul] at he
  have hz : A.cas 1 = 0 := by simp [Rep.cas]
  rw [hz] at he
  exact Complex.ofReal_eq_zero.mp ((smul_eq_zero.mp he.symm).resolve_right one_ne_zero)

lemma eigen_upper (hc : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)
    (i : Fin (Sec.k+1)) : e i ≤ 4*(N*A.cT) := by
  obtain ⟨X,hx⟩ := sector_witness Sec i
  have hp : 0 < hn (Sec.P i X) := lt_of_le_of_ne (hn_nonneg _) (fun h => hx (hn_eq_zero h.symm))
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
  rw [← eigen_energy A.herm (show laplace A.T _ = _ from hc i X)]
  exact energy_bound A.herm (generator_casimir A) _

end Casimir

end Kpz.ThermalRegister
