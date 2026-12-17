import Kpz.ThermalRegister.SpinCoefficient

/-!
# Exact reduction of the linear terms

The unweighted linear term is determined by the spin coefficient.
In the weighted term the product rule leaves one further pairing
between the input gradient and the gradient with the site spins rotated.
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

lemma ip_right (T X Y : Matrix ι ι ℂ) : ip (X*T) Y = ip X (Y*Tᴴ) := by
  rw [ip,ip,pairing,pairing,conjTranspose_mul,Matrix.mul_assoc,Matrix.trace_mul_comm,
    Matrix.mul_assoc]

lemma ip_complex (z : ℂ) (X : Matrix ι ι ℂ) :
    ip X (z • X) = z.re * hn X^2 := by
  have h := congrArg Complex.im (pairing_swap X X)
  rw [Complex.star_def,Complex.conj_im] at h
  rw [ip,pairing_smul',Complex.mul_re,show (pairing X X).im = 0 by linarith,mul_zero,
    sub_zero,← ip,ip_self]

lemma move_ad (W M Y : Matrix ι ι ℂ) :
    W * adM M Y = adM (W*M) Y - adM W Y * M := by
  simp only [ad_apply,Matrix.mul_assoc,Matrix.mul_sub,Matrix.sub_mul]
  abel

lemma moved_herm (R : Gate α d) (V : Rep S.𝔤 (Fin d)) (b : Fin N) :
    (moved R V b)ᴴ = moved R V b := by
  rw [moved,push_star,siteR,conjTranspose_kronecker,V.herm,conjTranspose_one]

variable [Nonempty α] [NeZero d]

theorem current_contract {Z : Fin N → PairM α (Fin d)} {z : ℂ}
    (hz : ∀ b, trR (Z b) = z • A.T b)
    (Y : Matrix α α ℂ) (hy : A.cas Y = (c:ℂ) • Y) :
    ∑ b, ip (current A Y b) (adM (Z b) (auxHom α _ Y)) = z.re * c * ((d:ℝ)*hn Y^2) := by
  rw [mul_assoc z.re,← current_norm A Y hy,Finset.mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [current,ip_aux,ad_apply (Z b),auxHom_apply,trR_sub,trR_mul_kron,trR_kron_mul,hz,
    smul_mul_assoc,mul_smul_comm,← smul_sub,← ad_apply,ip_complex,hn_aux,Fintype.card_fin]
  ring

theorem drift_contract (hr : Rotates R A S.V)
    (hc : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)
    {z : ℂ} (hz : ∀ b, trR (moved R S.V b) = z • A.T b)
    (i : Fin (Sec.k+1)) (Y : Matrix α α ℂ) (hy : Sec.P i Y = Y) :
    ((d:ℝ) * hn Y^2) * drift (chain (A:=A) Sec R) e i =
      ∑ b, hn (change R S.V Y b)^2 - 2 * (z.re * e i * ((d:ℝ)*hn Y^2)) := by
  have he : A.cas Y = (e i:ℂ) • Y := by simpa only [hy] using hc i Y
  rw [drift_expansion hr hc i Y hy,← current_contract (Z:=moved R S.V) hz Y he]
  rfl

def rotatedGradient (R : Gate α d) (A : Rep S.𝔤 α) (Y : Matrix α α ℂ) :=
  ∑ b, current A Y b * moved R S.V b

theorem linear_contract {z : ℂ} (hz : ∀ b, trR (Xof A * moved R S.V b) = z • A.T b)
    (Y : Matrix α α ℂ) (hy : A.cas Y = (c:ℂ) • Y) :
    ∑ b, ip (Xof A * current A Y b) (change R S.V Y b) =
      z.re * c * ((d:ℝ)*hn Y^2) -
        ip (rotatedGradient R A Y) (adM (Xof A) (auxHom α _ Y)) := by
  rw [← current_contract (Z:=fun b => Xof A * moved R S.V b) hz Y hy,rotatedGradient,
    ip_sum,← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [ip_left,Xof_herm,change,move_ad,ip_sub',ip_right,moved_herm]

theorem weight_contract (hr : Rotates R A S.V) (hX : Commute R.R (Xof A))
    {z : ℂ} (hz : ∀ b, trR (Xof A * moved R S.V b) = z • A.T b)
    (Y : Matrix α α ℂ) (hy : A.cas Y = (c:ℂ) • Y) :
    ip (Xof A * vcj R.R Y) (increment A c (vcj R.R Y)) =
      ∑ b, ip (Xof A * change R S.V Y b) (change R S.V Y b) -
        2 * (z.re * c * ((d:ℝ)*hn Y^2) -
          ip (rotatedGradient R A Y) (adM (Xof A) (auxHom α _ Y))) := by
  rw [weight_expansion hr hX,linear_contract hz Y hy]

end Casimir

end Kpz.ThermalRegister
