import Kpz.ThermalRegister.SpinMoments

/-!
# A weighted energy identity for the Casimir

Pair the change of Casimir with the mixed Casimir times the input.
An integration by parts turns the double commutators into a sum
of weighted gradient squares. The cross term is the Casimir of the
weight and vanishes after tracing over the physical site.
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

def ip (X Y : Matrix ι ι ℂ) := (pairing X Y).re

lemma ip_self (X : Matrix ι ι ℂ) : ip X X = hn X^2 := (hn_sq _).symm

lemma ip_add (X Y Z : Matrix ι ι ℂ) : ip (X+Y) Z = ip X Z + ip Y Z := by
  simp [ip,pairing,add_mul]

lemma ip_sub (X Y Z : Matrix ι ι ℂ) : ip (X-Y) Z = ip X Z - ip Y Z := by
  simp [ip,pairing,sub_mul]

lemma ip_comm (X Y : Matrix ι ι ℂ) : ip X Y = ip Y X := by
  rw [ip,ip,← pairing_swap,Complex.star_def,Complex.conj_re]

lemma ip_sub' (X Y Z : Matrix ι ι ℂ) : ip X (Y-Z) = ip X Y - ip X Z := by
  rw [ip_comm,ip_sub,ip_comm Y,ip_comm Z]

lemma ip_sum {γ : Type} [Fintype γ] (f : γ → Matrix ι ι ℂ) (X : Matrix ι ι ℂ) :
    ip (∑ i, f i) X = ∑ i, ip (f i) X := by rw [ip,pairing_sum,Complex.re_sum]; rfl

lemma ip_sum' {γ : Type} [Fintype γ] (f : γ → Matrix ι ι ℂ) (X : Matrix ι ι ℂ) :
    ip X (∑ i, f i) = ∑ i, ip X (f i) := by rw [ip,pairing_sum',Complex.re_sum]; rfl

lemma ip_scale (a : ℝ) (X Y : Matrix ι ι ℂ) : ip ((a:ℂ) • X) Y = a * ip X Y := by
  rw [ip,pairing_smul,Complex.star_def,Complex.conj_ofReal,Complex.re_ofReal_mul,ip]

lemma ip_scale' (a : ℝ) (X Y : Matrix ι ι ℂ) : ip X ((a:ℂ) • Y) = a * ip X Y := by
  rw [ip,pairing_smul',Complex.re_ofReal_mul,ip]

lemma ip_left (T X Y : Matrix ι ι ℂ) : ip (T*X) Y = ip X (Tᴴ*Y) := by
  rw [ip,ip,pairing,pairing,conjTranspose_mul,Matrix.mul_assoc]

lemma ip_ad {T : Matrix ι ι ℂ} (ht : Tᴴ = T) (X Y : Matrix ι ι ℂ) :
    ip (adM T X) Y = ip X (adM T Y) := by rw [ip,ip,ad_symm ht]

lemma half_energy {T : Matrix ι ι ℂ} (ht : Tᴴ = T) (hx : Xᴴ = X) (Y : Matrix ι ι ℂ) :
    2*ip (adM T X * Y) (adM T Y) = ip (adM T (adM T X) * Y) Y := by
  have he : (adM T X)ᴴ = -adM T X := by
    rw [ad_apply,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,ht,hx,neg_sub]
  have h := ip_ad ht (adM T X * Y) Y
  rw [ad_mul,ip_add, ip_left (adM T X) (adM T Y),he,neg_mul, ip_comm (adM T Y),
    show ip (-(adM T X * Y)) (adM T Y) = -ip (adM T X * Y) (adM T Y) by
      simp [ip,pairing,neg_mul]] at h
  linarith

theorem weighted_energy (hj : ∀ b, (J b)ᴴ = J b) (hx : Xᴴ = X)
    (hl : laplace J X = (c:ℂ) • X) (Y : Matrix ι ι ℂ) (hy : ip (X*Y) Y = 0) (e : ℝ) :
    ip (X*Y) (laplace J Y - (e:ℂ) • Y) =
      ∑ b, ip (X * adM (J b) Y) (adM (J b) Y) := by
  rw [ip_sub',ip_scale',hy,mul_zero,sub_zero,laplace,ip_sum']
  simp_rw [← ip_ad (hj _) (X*Y), ad_mul _ X Y, ip_add]
  rw [sum_add_distrib, add_eq_right]
  have he := sum_congr (s₁:=univ) (s₂:=univ) rfl
    (fun b _ => half_energy (hj b) hx Y)
  rw [← Finset.mul_sum, ← ip_sum,← Finset.sum_mul, ← laplace, hl,smul_mul_assoc,
    ip_scale,hy,mul_zero] at he
  linarith

theorem split_pair (X L H : Matrix ι ι ℂ) (hx : Xᴴ = X) :
    ip (X*(L-H)) (L-H) =
      ip (X*L) L - 2*ip (X*L) H + ip (X*H) H := by
  rw [mul_sub,ip_sub,ip_sub',ip_sub',ip_left X H L,hx,ip_comm H (X*L)]
  ring

end Casimir

end Kpz.ThermalRegister
