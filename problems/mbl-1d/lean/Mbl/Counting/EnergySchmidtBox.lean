module

public import Mbl.Counting.EnergySchmidtFamily
public import Mbl.Counting.QuasimodeBox

/-!
# A finite energy measurement at a cut

The two subsystem dimensions and energy labels may vary with volume
and disorder. The only common parameter is a bound b on the norm of
the interaction between the subsystems. Taking the auxiliary conserved
observable to be zero leaves the choice of quasimodes unrestricted.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.EnergySchmidt

open Matrix Finset Mbl.TraceBasis Mbl.Memory Mbl.Localization.Entanglement
open Mbl.Probability.Packet
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

universe u v w z

/-- Two energy measurements and a full Hamiltonian differing from
their sum by at most b in operator norm. -/
structure Box (b : ℝ) where
  L : Type u
  R : Type v
  I : Type w
  J : Type z
  [fL : Fintype L]
  [fR : Fintype R]
  [fI : Fintype I]
  [fJ : Fintype J]
  [dL : DecidableEq L]
  [dR : DecidableEq R]
  [nL : Nonempty L]
  [nR : Nonempty R]
  [nJ : Nonempty J]
  P : I → Matrix L L ℂ
  Q : J → Matrix R R ℂ
  m : I → ℝ
  n : J → ℝ
  H : Matrix (L × R) (L × R) ℂ
  hH : H.IsHermitian
  hp : Projective P
  hq : Projective Q
  bound : ‖H - separated P Q m n‖ ≤ b

namespace Box

attribute [instance] fL fR fI fJ dL dR nL nR nJ

variable {b T η a β : ℝ} (X : Box b)

include X in
theorem nonneg : 0 ≤ b := (norm_nonneg _).trans X.bound

/-- Measure the left energy and make no symmetry restriction. -/
def toQuasimodeBox : QuasimodeBox where
  K := X.L × X.R
  I := X.I
  P i := X.P i ⊗ₖ (1 : Matrix X.R X.R ℂ)
  m := X.m
  H := X.H
  Q := 0
  hH := X.hH
  hQ := Matrix.isHermitian_zero
  hc := Commute.zero_right _
  hp := projective_left X.hp
  hP _ := Commute.zero_left _

/-- A positive fraction of good quasimodes gives a lower bound on
the measured transfer probability, including when good columns are
selected after fixing the box. -/
theorem many_lower (hT : 0 < T) (ha : 0 < a) (hη : η ≤ 1) (hw : η*T ≤ a/2)
    (hm : Many X.H a β η) :
    β*a^2/128 ≤ X.toQuasimodeBox.p T (4*(1+b)/√a) := by
  obtain ⟨U,E,S,hU,hβ,he,hs⟩ := hm
  exact le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hβ (sq_nonneg _)) (by norm_num))
      (lower X.hH X.hp X.hq X.m X.n X.bound hU hT ha hη hw S he hs)

theorem largeMean_lower (hT : 0 < T) (ha : 0 < a) (hη : η ≤ 1) (hw : η*T ≤ a)
    (hm : LargeMean X.H a η) :
    a^2/8 ≤ X.toQuasimodeBox.p T (16*(1+b)/a) :=
  mean_lower X.hH X.hp X.hq X.m X.n X.bound hT ha hη hw hm

section Spectral

variable {L : Type u} {R : Type v} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    {A : Matrix L L ℂ} {B : Matrix R R ℂ} {H : Matrix (L × R) (L × R) ℂ}

theorem spectral_charge (hA : A.IsHermitian) :
    charge (Mbl.TraceBasis.partition hA.eigenvectorUnitary id) hA.eigenvalues = A := by
  apply coords_injective hA.eigenvectorUnitary.property
  rw [coords_spectral hA]
  have he (i : L) := partition_coords hA.eigenvectorUnitary.property (id : L → L) i
  simp only [coords] at he
  simp only [charge,coords,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,he]
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.sum_apply,mask,realDiag,Complex.real_smul,smul_ite]
  · simp [Matrix.sum_apply,mask,realDiag,h]

/-- Arbitrary Hermitian subsystem energies give a box by the finite
spectral theorem, including repeated energy readings. -/
def ofHermitian [Nonempty L] [Nonempty R]
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hH : H.IsHermitian)
    (hb : ‖H - (A ⊗ₖ (1 : Matrix R R ℂ) + (1 : Matrix L L ℂ) ⊗ₖ B)‖ ≤ b) :
    Box.{u,v,u,v} b where
  L := L
  R := R
  I := L
  J := R
  P := Mbl.TraceBasis.partition hA.eigenvectorUnitary id
  Q := Mbl.TraceBasis.partition hB.eigenvectorUnitary id
  m := hA.eigenvalues
  n := hB.eigenvalues
  H := H
  hH := hH
  hp := partition_projective hA.eigenvectorUnitary.property _
  hq := partition_projective hB.eigenvectorUnitary.property _
  bound := by rw [separated,spectral_charge hA,spectral_charge hB]; exact hb

end Spectral

end Box

end Mbl.Counting.EnergySchmidt
