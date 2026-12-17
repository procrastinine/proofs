import Kpz.ThermalRegister.SpinMean

/-!
# A variance bound at zero rapidity

Controlling derivatives of the tensor projections makes the
reflection of site spins quantitative. This gives a lower bound
on the second moment at small input Casimir.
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

variable [Nonempty α] [NeZero d] {I : Type} [Fintype I] {P : PairSpectrum A S.V I}
  {root : I} {z : ℝ → I → ℂ} (h : P.Labels root z)

lemma weight_small {L : ℝ} (hL : 0 ≤ L) (hb : N*S.V.cT*(N*A.cT) ≤ L^2)
    (Z : PairM α (Fin d)) :
    ip (Xof A * Z) Z ≤ L * hn Z^2 := by
  rw [sq,← mul_assoc]
  exact (ip_upper _ _).trans (mul_le_mul_of_nonneg_right (hn_le_of_sq_le hL
    ((mixed_left A Z).trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _)))) (hn_nonneg _))

lemma ip_reflect (F G : Matrix ι ι ℂ) (hr : 4 * hn (G+F)^2 ≤ hn F^2) :
    2 * ip G F ≤ -hn F^2 := by
  have hh : 2 * hn (G+F) ≤ hn F := by
    apply (pow_le_pow_iff_left₀ (mul_nonneg (by norm_num) (hn_nonneg _))
      (hn_nonneg _) two_ne_zero).mp
    rw [mul_pow,show (2:ℝ)^2 = 4 by norm_num]
    exact hr
  have hi := ip_upper (G+F) F
  rw [ip_add,ip_self] at hi
  linarith [mul_le_mul_of_nonneg_right hh (hn_nonneg F)]

lemma variance_from_test (hr : Rotates R A S.V) (hX : Commute R.R (Xof A))
    (hc : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)
    (i : Fin (Sec.k+1)) (Y : Matrix α α ℂ) (hy : Sec.P i Y = Y) (hne : Y ≠ 0)
    (hw : 2 * ip (Xof A * vcj R.R Y) (increment A (e i) (vcj R.R Y)) ≤
      -hn (adM (Xof A) (auxHom α _ Y))^2) :
    S.V.cT*(e i)^2 ≤ 4*(N*A.cT)*second (chain (A:=A) Sec R) e i := by
  have he : A.cas Y = (e i:ℂ) • Y := by simpa only [hy] using hc i Y
  let F := adM (Xof A) (auxHom α _ Y)
  let W := Xof A * vcj R.R Y
  let H := increment A (e i) (vcj R.R Y)
  have ht : (hn F^2)^2 ≤ 4 * (hn W^2 * hn H^2) := by
    have hh : hn F^2 ≤ -(2 * ip W H) := le_neg.mpr hw
    apply (pow_le_pow_left₀ (sq_nonneg _) hh 2).trans
    rw [neg_sq,mul_pow,show (2:ℝ)^2 = 4 by norm_num]
    exact mul_le_mul_of_nonneg_left (ip_sq _ _) (by norm_num)
  unfold F W H at ht
  rw [pair_gradient A Y he,weighted_norm hX,second_eq hr hc i Y hy] at ht
  have hp : 0 < hn Y := lt_of_le_of_ne (hn_nonneg _) (fun hh => hne (hn_eq_zero hh.symm))
  have hd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  have := S.cV_pos
  apply le_of_mul_le_mul_right _ (show 0 < S.V.cT * ((d:ℝ)*hn Y^2)^2 by positivity)
  convert ht using 1 <;> ring

variable {r : ℝ} (hr : 0 < r) (hg : GradientBound P r)

include hr hg

theorem reflection_test (hc : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)
    (i : Fin (Sec.k+1)) (Y : Matrix α α ℂ) (hy : Sec.P i Y = Y)
    (hsmall : 32 * (N*S.V.cT) * e i ≤ r^2) :
    2*ip (rotatedGradient (spectralGate h 0) A Y) (adM (Xof A) (auxHom α _ Y)) ≤
      -hn (adM (Xof A) (auxHom α _ Y))^2 := by
  apply ip_reflect
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (reflected_error h hg hc i Y hy)
    (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [← mul_assoc,← mul_assoc,← mul_assoc (4:ℝ) 8,show (4:ℝ)*8=32 by norm_num]
  exact mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)

theorem quadratic_test {L : ℝ} (hL : 0 ≤ L) (hb : N*S.V.cT*(N*A.cT) ≤ L^2)
    (hlarge : 32 * (N*S.V.cT) * L ≤ r^2) (Y : Matrix α α ℂ) :
    2 * ∑ b, ip (Xof A * change (spectralGate h 0) S.V Y b)
        (change (spectralGate h 0) S.V Y b) ≤ hn (adM (Xof A) (auxHom α _ Y))^2 := by
  have hh := sum_le_sum (s:=univ) fun b _ =>
    weight_small hL hb (change (spectralGate h 0) S.V Y b)
  rw [← Finset.mul_sum] at hh
  refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
  rw [mul_left_comm,mul_left_comm (r^2) L]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (spectral_change h hg 0 Y) hL)
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  exact (show 2*(L*(16*(N*S.V.cT)*hn (adM (Xof A) (auxHom α _ Y))^2)) =
    32 * (N*S.V.cT) * L * hn (adM (Xof A) (auxHom α _ Y))^2 by ring).le.trans
    (mul_le_mul_of_nonneg_right hlarge (sq_nonneg _))


/-- The bound applies in particular when the derivative scale is linear in the
width and the register Casimir is quadratic in the width. -/
theorem small_variance (hc : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)
    (ha : 0 < N*A.cT) (hs : (N*S.V.cT)^2 ≤ S.V.cT * (N*A.cT))
    {L : ℝ} (hL : 0 ≤ L) (hb : N*S.V.cT*(N*A.cT) ≤ L^2)
    (hlarge : 32 * (N*S.V.cT) * L ≤ r^2)
    (i : Fin (Sec.k+1)) (hsmall : 32 * (N*S.V.cT) * e i ≤ r^2) :
    S.V.cT*(e i)^2 ≤ 4*(N*A.cT)*second (chain (A:=A) Sec (spectralGate h 0)) e i := by
  have hr' := spectral_rotates h 0
  have hx := spectral_mixed h 0
  have ha' : A.cT ≠ 0 := fun h₀ => by rw [h₀,mul_zero] at ha; exact lt_irrefl _ ha
  obtain ⟨z₀,hz⟩ := mixed_coefficient hr' Sec ha'
  obtain ⟨Y,hy⟩ := sector_witness Sec i
  have he : Sec.P i (Sec.P i Y) = Sec.P i Y := Sec.P_idem i Y
  apply variance_from_test hr' hx hc i _ he hy
  rw [weight_contract hr' hx hz _ (by simpa only [he] using hc i (Sec.P i Y))]
  have h₁ := reflection_test h hr hg hc i _ he hsmall
  have h₂ := quadratic_test h hr hg hL hb hlarge (Sec.P i Y)
  have h₃ : 0 ≤ z₀.re * e i * ((d:ℝ)*hn (Sec.P i Y)^2) :=
    mul_nonneg (mul_nonneg (mixed_nonneg hr' hx hz ha hs) (eigen_nonneg hc i)) (by positivity)
  linarith

end Casimir

end Kpz.ThermalRegister
