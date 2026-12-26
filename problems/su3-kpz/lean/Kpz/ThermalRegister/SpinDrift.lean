import Kpz.ThermalRegister.SpinScaled

/-!
# A drift estimate with an explicit negative term

The leading derivative contribution cancels the leading spin loss.
The error is of order c divided by the cube of the width. The remaining
negative term is exactly the overlap across opposite adjoint bands,
multiplied by the squared angle of the rapidity.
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

def driftCost (v a C D K : ℝ) := 4*(1+8*D+8*D^2+3*C)*a*v + 2*K

lemma shifted_upper {D s : ℝ} (hd : 0 ≤ D) (hs : 1 ≤ s) :
    (s+1)*(s*D+D^2) ≤ 2*(D+D^2)*s^2 := by
  have he : s ≤ s^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right he hd,mul_le_mul_of_nonneg_right he (sq_nonneg D),
    mul_le_mul_of_nonneg_right hs (sq_nonneg D)]

/-- The leading terms cancel at every angle, and the negative term is multiplied by the
square of the angle. -/
lemma drift_arith {v a D K w o x t j y s C γ u M : ℝ}
    (hv : 0 ≤ v) (ha : 0 ≤ a) (hd : 0 ≤ D) (hk : 0 ≤ K) (hs : 1 ≤ s)
    (hc : 0 ≤ C) (hcs : C ≤ s) (hj : 0 ≤ j) (ho : 0 ≤ o)
    (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (hγ : γ*(s^2+4*u^2) = s^2)
    (hy : y = t - 2*(x*j))
    (ht : s^5*t ≤ (s+1)*(v*M) + (s^2+s)*(K*j))
    (hM : M = (2*γ)^2*w + (4*u*γ)^2*(a*j))
    (hw : w+s^4*o ≤ (s+2*D)^2*(a*j))
    (hx : γ*(s^2-γ*(2*C*s+C^2))*(2*a*v) ≤ s^4*x) :
    s^3*y + 4*γ^2*s^3*v*o ≤ driftCost v a C D K * j := by
  have hp : 0 < s := by linarith
  have hγ₂ : γ^2 ≤ 1 := pow_le_one₀ h₀ h₁
  have hM₁ : M ≤ (4*γ*s^2 + 16*γ^2*(s*D+D^2))*(a*j) - 4*γ^2*(s^4*o) := by
    have h₂ := mul_le_mul_of_nonneg_left hw (show 0 ≤ 4*γ^2 by positivity)
    rw [hM]
    linear_combination h₂ + (4*γ*(a*j))*hγ
  have h₂ := mul_le_mul_of_nonneg_left hM₁ (show 0 ≤ (s+1)*v by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hx (show 0 ≤ 2*s*j by positivity)
  have hz : 0 ≤ v*(a*j) := by positivity
  have h₄ : γ^2*((s+1)*(s*D+D^2)) ≤ 2*(D+D^2)*s^2 :=
    (mul_le_of_le_one_left (by positivity) hγ₂).trans (shifted_upper hd hs)
  have h₅ : γ^2*(s*(2*C*s+C^2)) ≤ 3*C*s^2 := by
    refine (mul_le_of_le_one_left (by positivity) hγ₂).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hcs (mul_nonneg hc hp.le)]
  have h₆ : γ*s^2 ≤ s^2 := mul_le_of_le_one_left (sq_nonneg _) h₁
  have h₇ := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₄ (by norm_num : (0:ℝ) ≤ 16))
      (mul_le_mul_of_nonneg_left h₅ (by norm_num : (0:ℝ) ≤ 4)))
      (mul_le_mul_of_nonneg_left h₆ (by norm_num : (0:ℝ) ≤ 4))) hz
  have h₈ := mul_le_mul_of_nonneg_right (show s^2+s ≤ 2*s^2 by nlinarith)
    (show 0 ≤ K*j by positivity)
  have h₉ : 0 ≤ γ^2*s^4*v*o := by positivity
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  rw [hy,driftCost]
  linarith only [ht,h₂,h₃,h₇,h₈,h₉]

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

theorem drift_opposite (u : ℝ) (hb : IsAdjoint B) (hs' : 1 ≤ s) (ha : 0 < N*A.cT)
    (he : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)
    (i : Fin (Sec.k+1)) (Y : Matrix α α ℂ) (hy : Sec.P i Y = Y) :
    s^3*(hn Y^2 * drift (chain (A:=A) Sec (spectralGate h u)) e i) +
      4*angle s u^2*s^3*S.V.cT*hn (opposite Q g Y)^2 ≤ driftConstant S C L D * (e i * hn Y^2) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  have he' : A.cas Y = (e i:ℂ) • Y := by simpa only [hy] using he i Y
  have hp := eigen_nonneg he i
  have hw := band_comparison Q g h₀ h₁ h₂ hd hsd (auxHom α _ Y)
  have hm := mixed_energy Q (2*angle s u) (4*u*angle s u) (auxHom α _ Y)
  rw [adjoint_gradient hb A Y he'] at hw hm
  have hs₀ : 0 < s := by linarith
  have ht := derivative_scaled h hs hc hgap hr hsep hcard hs₀ u hb Y he' hp
  have hr := spectral_rotates h u
  obtain ⟨a,ha'⟩ := simple_coefficient hr Sec (show A.cT ≠ 0 from fun hh => by
    rw [hh,mul_zero] at ha; exact lt_irrefl _ ha)
  have hx := loss_scaled h hc hgap u ha' ha hs₀
  have hz := drift_contract hr he ha' i Y hy
  let m := (d:ℝ)*hn Y^2
  have hk := drift_arith S.cV_pos.le S.𝔤.Cadj_pos.le hd (derivativeCost_nonneg S C L)
    hs' hc hs (j:=e i*m) (show 0 ≤ e i*m by unfold m; positivity)
    (o:=d*hn (opposite Q g Y)^2) (by positivity) (angle_nonneg s u) (angle_le_one s u)
    (angle_mul hs₀ u) (w:=d*hn (squareDerivative A B Y)^2)
    (M:=d*hn (angleDerivative A B s u Y)^2)
    (x:=a.re) (t:=∑ b, hn (change (spectralGate h u) S.V Y b)^2)
    (y:=m*drift (chain (A:=A) Sec (spectralGate h u)) e i)
    (by unfold m; rw [hz]; ring) (by unfold m; convert ht using 1; ring)
    (by
      unfold angleDerivative squareDerivative m
      rw [hm]
      ring)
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
