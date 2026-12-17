import Kpz.ThermalRegister.SpinScaled

/-!
# A drift estimate with an explicit negative term

The leading derivative contribution cancels the leading spin loss.
The error is of order c divided by the cube of the width. The remaining
negative term is exactly the overlap across opposite adjoint bands.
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

variable [Nonempty α] [NeZero d] {B : Rep S.𝔤 (Fin N)}

variable {I J' : Type} [Fintype I] [Fintype J'] {P : PairSpectrum A S.V I}
  {root : I} {z : ℝ → I → ℂ} (h : P.Labels root z)
  {C s L : ℝ} (hs : C ≤ s) (hc : 0 ≤ C)
  (hgap : ∀ ⦃i j⦄, P.graph.Adj i j → abs (|P.x i-P.x j| - s) ≤ C)
  {r : ℝ} (hr : 1 ≤ r) (hsep : GradientBound P (s/(2*r)))
  (hcard : (Fintype.card I:ℝ)^4*r^2 ≤ L^4)

def driftCost (v a C D K : ℝ) := 4*(1+8*D+8*D^2+2*C)*a*v + 2*K

lemma shifted_upper {D s : ℝ} (hd : 0 ≤ D) (hs : 1 ≤ s) :
    (s+1)*(s+2*D)^2 ≤ s^3 + (1+8*D+8*D^2)*s^2 := by
  have he : s ≤ s^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left he hd,
    mul_le_mul_of_nonneg_left he (sq_nonneg D),
    mul_le_mul_of_nonneg_left (hs.trans he) (sq_nonneg D)]

lemma drift_arith {v a D K w o x u j y s C : ℝ}
    (hv : 0 ≤ v) (ha : 0 ≤ a) (hd : 0 ≤ D) (hk : 0 ≤ K) (hs : 1 ≤ s)
    (hj : 0 ≤ j) (ho : 0 ≤ o)
    (hy : y = u - 2*(x*j))
    (hu : s^5*u ≤ 4*(s+1)*(v*w) + (s^2+s)*(K*j))
    (hw : w+s^4*o ≤ (s+2*D)^2*(a*j))
    (hx : (s^3-2*C*s^2)*(2*a*v) ≤ s^5*x) :
    s^3*y + 4*s^3*v*o ≤ driftCost v a C D K * j := by
  have hp : 0 < s := by linarith
  have ht := mul_le_mul_of_nonneg_left hw (show 0 ≤ 4*(s+1)*v by positivity)
  have hh := mul_le_mul_of_nonneg_right (shifted_upper hd hs)
    (show 0 ≤ 4*v*a*j by positivity)
  have hb := mul_le_mul_of_nonneg_right hx hj
  have hr := mul_le_mul_of_nonneg_right (show s^2+s ≤ 2*s^2 by nlinarith)
    (show 0 ≤ K*j by positivity)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  rw [hy,driftCost]
  linarith only [hu,ht,hh,hb,hr,show 0 ≤ s^4*v*o by positivity]

variable {Q : PairSpectrum A B J'} {g : J' → ℤ} {D : ℝ}
  (h₀ : ∀ i, -1 ≤ g i ∧ g i ≤ 1)
  (h₁ : ∀ i j, g i = g j → g i ≠ 0 → Q.x i = Q.x j)
  (h₂ : ∀ j, |Q.x j - (g j:ℝ)*s| ≤ D)
  (hd : 0 ≤ D) (hsd : 4*D ≤ s)

def opposite (Q : PairSpectrum A B J') (g : J' → ℤ) (Y : Matrix α α ℂ) :=
  band Q g 1 * auxHom α _ Y * band Q g (-1)

def driftConstant (S : Setting N d) (C L D : ℝ) :=
  driftCost S.V.cT S.𝔤.Cadj C D (derivativeCost S C L)

lemma driftConstant_nonneg (S : Setting N d) (hc : 0 ≤ C) (hd : 0 ≤ D) (L : ℝ) :
    0 ≤ driftConstant S C L D := by
  have hv := S.cV_pos
  have ha := S.𝔤.Cadj_pos
  have hk := derivativeCost_nonneg S C L
  unfold driftConstant driftCost
  positivity

include hs hc hgap hr hsep hcard h₀ h₁ h₂ hd hsd

theorem drift_opposite (hb : IsAdjoint B) (hs' : 1 ≤ s) (ha : 0 < N*A.cT)
    (he : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)
    (i : Fin (Sec.k+1)) (Y : Matrix α α ℂ) (hy : Sec.P i Y = Y) :
    s^3*(hn Y^2 * drift (chain (A:=A) Sec (spectralGate h 0)) e i) +
      4*s^3*S.V.cT*hn (opposite Q g Y)^2 ≤ driftConstant S C L D * (e i * hn Y^2) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  have he' : A.cas Y = (e i:ℂ) • Y := by simpa only [hy] using he i Y
  have hp := eigen_nonneg he i
  have hw := band_comparison Q g h₀ h₁ h₂ hd hsd (auxHom α _ Y)
  rw [adjoint_gradient hb A Y he'] at hw
  have ht := derivative_scaled h hs hc hgap hr hsep hcard hb Y he' hp
  have hr := spectral_rotates h 0
  obtain ⟨a,ha'⟩ := simple_coefficient hr Sec (show A.cT ≠ 0 from fun hh => by
    rw [hh,mul_zero] at ha; exact lt_irrefl _ ha)
  have hx := loss_scaled h hc hgap ha' ha (by linarith)
  have hz := drift_contract hr he ha' i Y hy
  let m := (d:ℝ)*hn Y^2
  have hk := drift_arith S.cV_pos.le S.𝔤.Cadj_pos.le hd (derivativeCost_nonneg S C L)
    hs' (j:=e i*m) (show 0 ≤ e i*m by unfold m; positivity)
    (o:=d*hn (opposite Q g Y)^2) (by positivity) (w:=d*hn (squareDerivative A B Y)^2)
    (x:=a.re) (u:=∑ b, hn (change (spectralGate h 0) S.V Y b)^2)
    (y:=m*drift (chain (A:=A) Sec (spectralGate h 0)) e i)
    (by unfold m; rw [hz]; ring) (by unfold m; convert ht using 1; ring)
    (by
      unfold squareDerivative opposite m
      convert mul_le_mul_of_nonneg_left hw hd'.le using 1 <;> ring)
    hx
  apply le_of_mul_le_mul_left _ hd'
  unfold m at hk
  unfold driftConstant
  convert hk using 1 <;> ring

end Casimir

end Kpz.ThermalRegister
