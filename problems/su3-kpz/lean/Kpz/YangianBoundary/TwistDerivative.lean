import Kpz.YangianBoundary.TwistOrder

/-!
# Differentiating the level-one relation

The incoming ordered charge is constant. Differentiating at a
general spectral parameter therefore gives an identity for the
logarithmic derivative. Taking ordinary Taylor coefficients preserves
both endpoints and the commutator.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic

variable {N d L : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {p i j : Fin L}
    (Q : RationalSquare V) (t : ℝ) (b : Fin N)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma differentiate {U : ℝ → Mat ι} (hu : Smooth U) {A Z Y : Mat ι}
    (hi : ∀ t : ℝ, U t * (t • A + Z) = (t • A - (1/2:ℂ) • Y) * U t) :
    deriv U t * (t • A + Z) + U t * A =
      A * U t + (t • A - (1/2:ℂ) • Y) * deriv U t := by
  have h : HasDerivAt (fun t : ℝ => t • A) A t := by
    have e := (hasDerivAt_id' t).smul_const A
    rw [one_smul] at e
    exact e
  have hd := (smooth_diff hu t).fun_mul (h.add_const Z)
  have he := (h.sub_const ((1/2:ℂ) • Y)).fun_mul (smooth_diff hu t)
  rw [funext hi] at hd
  exact hd.unique he

private lemma exchange_log {U : ℝ → Mat ι} (hu : Smooth U) {A Z Y : Mat ι}
    (hi : ∀ t : ℝ, U t * (t • A + Z) = (t • A - (1/2:ℂ) • Y) * U t)
    (h₁ : (U t)ᴴ * U t = 1) (h₂ : U t * (U t)ᴴ = 1) :
    let M := deriv U t * (U t)ᴴ
    M * (t • A - (1/2:ℂ) • Y) + U t * A * (U t)ᴴ =
      A + (t • A - (1/2:ℂ) • Y) * M := by
  have hc := congrArg (fun X => (U t)ᴴ * X * (U t)ᴴ) (hi t)
  simp only [← Matrix.mul_assoc,h₁,one_mul] at hc
  rw [Matrix.mul_assoc _ (U t),h₂,mul_one] at hc
  have he := congrArg (fun X => X * (U t)ᴴ) (differentiate t hu hi)
  simp only [Matrix.add_mul,Matrix.mul_assoc,h₂,mul_one,hc] at he
  simpa only [Matrix.mul_assoc] using he

def wardMap (Y : Mat ι) : Mat ι →ₗ[ℝ] Mat ι :=
  ((-Complex.I/2) • adM Y).restrictScalars ℝ

lemma wardMap_apply (Y H : Mat ι) : wardMap Y H = (1/2:ℂ) • spinDeriv H Y := by
  change (-Complex.I/2) • (Y*H-H*Y) = _
  rw [spinDeriv,← neg_sub (H*Y),smul_neg,smul_smul,← neg_smul]
  congr 1
  ring

private lemma exchange_response {H A Y C : Mat ι}
    (h : H * (t • A - (1/2:ℂ) • Y) + C = A + (t • A - (1/2:ℂ) • Y) * H) :
    A + (-Complex.I) • adM A (t • (Complex.I • H)) =
      C + wardMap Y (Complex.I • H) := by
  change A + (-Complex.I) • adM A (t • (Complex.I • H)) =
    C + (-Complex.I/2) • adM Y (Complex.I • H)
  simp only [← Complex.coe_smul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,
    Matrix.smul_mul,ad_apply] at h ⊢
  have e : -Complex.I * ((t:ℂ) * Complex.I) = t := by
    linear_combination -(t:ℂ) * Complex.I_mul_I
  have f : -Complex.I / 2 * Complex.I = 1/2 := by
    linear_combination -(1/2:ℂ) * Complex.I_mul_I
  simp only [← smul_sub,smul_smul,e,f]
  linear_combination (norm := module) -h

variable [NeZero L] [NeZero d] (v : Fin N → ℝ)

def far (L : ℕ) [NeZero L] (x : Flows) (A : One d) :=
  coefficients x (carry Q (plain L) (fun _ => loc 0 A))

lemma response_split (L : ℕ) [NeZero L] :
    response Q (loc 0 (V.act v)) (plain L) t =
      carry Q (plain L) (fun _ => loc 0 (V.act v)) t +
        wardMap (ordered V (V.act v) L) (energy Q (plain L) t) := by
  obtain ⟨Z,hz⟩ := exchange_identity Q L v
  obtain ⟨ha,hb⟩ := row_unitary Q (plain L) t
  exact exchange_response t (exchange_log t (smooth_row Q (plain L)) hz ha hb)

end Kpz.Yangian.BoundaryRow
