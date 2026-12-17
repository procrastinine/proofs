import Kpz.ThermalRegister.MomentHit

/-!
# Tracial moments as Hilbert--Schmidt matrix elements

A vector in one register sector determines the whole one-step
Casimir law. The mean increment and its second moment can therefore
be computed from a single conjugation, without a sum over initial
matrix units.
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

variable [Nonempty α] [NeZero d]

lemma sector_law_one (hr : Rotates R A S.V)
    (i j : Fin (Sec.k+1)) (Y : Matrix α α ℂ) (hy : Sec.P i Y = Y) :
    hn (liftL (Sec.P j) (vcj R.R Y)) ^ 2 =
      ((d:ℝ) * hn Y^2) * chain (A:=A) Sec R i j := by
  rw [sector_law Sec R.unit_left R.unit_right (D:=S.V.T) (fun b => (hr b).eq),
    sum_eq_single i]
  · rw [hy,Fintype.card_fin,chain]
    ring
  · intro k _ hk
    have hz : Sec.P k Y = 0 := by rw [← hy, Sec.P_orth hk]
    simp [hz, hn_sq]
  simp

def diagonal (Sec : LaxData.Sectors A.T) (f : Fin (Sec.k+1) → ℝ) (Z : PairM α ι) :=
  ∑ j, (f j:ℂ) • liftL (Sec.P j) Z

lemma project_diagonal (Sec : LaxData.Sectors A.T) (f : Fin (Sec.k+1) → ℝ)
    (i : Fin (Sec.k+1)) (Z : PairM α ι) :
    liftL (Sec.P i) (diagonal (A:=A) Sec f Z) = (f i:ℂ) • liftL (Sec.P i) Z := by
  refine blkM_ext fun a b => ?_
  simp only [diagonal,blkM_liftL,blkM_sum,blkM_smul,map_sum,map_smul]
  rw [sum_eq_single i,Sec.P_idem]
  · exact fun j _ hj => by rw [Sec.P_orth (Ne.symm hj),smul_zero]
  simp

lemma diagonal_pairing (Sec : LaxData.Sectors A.T) (f g : Fin (Sec.k+1) → ℝ)
    (Z : PairM α ι) :
    (pairing (diagonal (A:=A) Sec f Z) (diagonal (A:=A) Sec g Z)).re =
      ∑ j, f j * g j * hn (liftL (Sec.P j) Z)^2 := by
  conv_lhs => arg 1; arg 1; rw [diagonal]
  rw [pairing_sum,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [pairing_smul,Complex.star_def,Complex.conj_ofReal,pairing,Sec.trace_liftL,
    project_diagonal,Matrix.mul_smul,trace_smul,smul_eq_mul, ← mul_assoc,
    ← Complex.ofReal_mul,Complex.re_ofReal_mul,hn_sq,
    Sec.trace_liftL,Sec.liftL_idem]

lemma diagonal_eq {X : PairM α ι} {f : Fin (Sec.k+1) → ℝ} {Z : PairM α ι}
    (h : ∀ i, liftL (Sec.P i) X = (f i:ℂ) • liftL (Sec.P i) Z) :
    X = diagonal (A:=A) Sec f Z := by
  refine blkM_ext fun a b => ?_
  conv_lhs => rw [← Sec.sum_apply (blkM X a b)]
  simp only [diagonal,blkM_sum,blkM_smul]
  exact sum_congr rfl fun j _ => by rw [← blkM_liftL,h,blkM_smul]

lemma diagonal_one (Sec : LaxData.Sectors A.T) (Z : PairM α ι) :
    diagonal (A:=A) Sec (fun _ => 1) Z = Z := by
  symm
  exact diagonal_eq fun j => by simp

/-- The signed displacement in Casimir space. -/
def increment (A : Rep S.𝔤 α) (x : ℝ) (Z : PairM α ι) :=
  laplace (siteL A) Z - (x:ℂ) • Z

theorem increment_eq (hc : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)
    (x : ℝ) (Z : PairM α ι) :
    increment A x Z = diagonal (A:=A) Sec (fun j => e j - x) Z := by
  have hl : laplace (siteL A) Z = diagonal (A:=A) Sec e Z := by
    have hsum : (∑ j, liftL (Sec.P j) Z) = Z := by
      exact blkM_ext fun a b => by simp only [blkM_sum,blkM_liftL,Sec.sum_apply]
    conv_lhs => rw [← hsum]
    have hs (X : Fin (Sec.k+1) → PairM α ι) :
        laplace (siteL A) (∑ j, X j) = ∑ j, laplace (siteL A) (X j) := by
      simp only [laplace,map_sum]
      exact sum_comm
    rw [hs]
    exact sum_congr rfl fun j _ => left_laplace hc j Z
  rw [increment,hl]
  conv_lhs => rhs; arg 2; rw [← diagonal_one (A:=A) Sec Z]
  simp only [diagonal,Complex.ofReal_sub,Complex.ofReal_one,one_smul,
    Finset.smul_sum,sub_smul,Finset.sum_sub_distrib]

theorem drift_eq (hr : Rotates R A S.V)
    (hc : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)
    (i : Fin (Sec.k+1)) (Y : Matrix α α ℂ) (hy : Sec.P i Y = Y) :
    (pairing (vcj R.R Y) (increment A (e i) (vcj R.R Y))).re =
      ((d:ℝ) * hn Y^2) * drift (chain (A:=A) Sec R) e i := by
  rw [increment_eq hc]
  conv_lhs => arg 1; arg 1; rw [← diagonal_one (A:=A) Sec (vcj R.R Y)]
  rw [diagonal_pairing,drift,Finset.mul_sum]
  exact sum_congr rfl fun j _ => by rw [sector_law_one hr i _ Y hy]; ring

theorem second_eq (hr : Rotates R A S.V)
    (hc : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)
    (i : Fin (Sec.k+1)) (Y : Matrix α α ℂ) (hy : Sec.P i Y = Y) :
    hn (increment A (e i) (vcj R.R Y))^2 =
      ((d:ℝ) * hn Y^2) * second (chain (A:=A) Sec R) e i := by
  rw [increment_eq hc,hn_sq,← pairing,diagonal_pairing,second,Finset.mul_sum]
  exact sum_congr rfl fun j _ => by rw [sector_law_one hr i _ Y hy]; ring

end Casimir

end Kpz.ThermalRegister
