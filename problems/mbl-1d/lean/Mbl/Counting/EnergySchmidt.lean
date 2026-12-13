module

public import Mbl.Counting.EnergySchmidtStrip
public import Mbl.Barrier.Perturb

/-!
# A large Schmidt coefficient forces concentration in left energy

A normalized quasimode of the full Hamiltonian has a controlled
residual for the sum of the uncoupled left and right energies.
Restricting the coefficient matrix to a strip in their joint spectrum
bounds its largest singular value by the square root of a left energy
probability. The result needs neither a conserved spin nor simple
eigenvalues on either side.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.EnergySchmidt

open Matrix Finset Mbl.TraceBasis Mbl.Memory Mbl.Localization.Entanglement
open Mbl.Probability.Packet
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

variable {L R I J : Type*} [Fintype L] [Fintype R] [Fintype I] [Fintype J]
    [DecidableEq L] [DecidableEq R]
    {P : I → Matrix L L ℂ} {Q : J → Matrix R R ℂ}
    {H U : Matrix (L × R) (L × R) ℂ} {k : L × R} {E r a b η : ℝ}

/-- The sum of the two energies after deleting the crossing terms. -/
def separated (P : I → Matrix L L ℂ) (Q : J → Matrix R R ℂ)
    (m : I → ℝ) (n : J → ℝ) :=
  charge P m ⊗ₖ (1 : Matrix R R ℂ) + (1 : Matrix L L ℂ) ⊗ₖ charge Q n

/-- The matrix residual uses the transpose of the right energy since
the right degrees of freedom label columns of the coefficient matrix. -/
theorem defect_eq (P : I → Matrix L L ℂ) (Q : J → Matrix R R ℂ)
    (m : I → ℝ) (n : J → ℝ) (E : ℝ) (U : Matrix (L × R) (L × R) ℂ) (k : L × R) :
    frobSq (defect P (fun j => (Q j)ᵀ) m n E (column U k)) =
      size (separated P Q m n *ᵥ U.col k - (E : ℂ) • U.col k)^2 := by
  have hQ : charge (fun j => (Q j)ᵀ) n = (charge Q n)ᵀ := by
    simp only [charge,transpose_sum,transpose_smul]
  rw [defect,hQ,← left_column,← right_column,separated,add_mulVec,size_sq,
    Fintype.sum_prod_type,Complex.coe_smul]
  rfl

variable [Nonempty J]

/-- At any prescribed radius r, some left interval of length 2r
retains at least the squared positive part of the largest singular
value minus the residual divided by r. The energy labels of a
quasimode can be chosen independently for each column. -/
theorem interval (hp : Projective P) (hq : Projective Q)
    (m : I → ℝ) (n : J → ℝ)
    (hb : ‖H - separated P Q m n‖ ≤ b)
    (hu : size (U.col k) = 1)
    (he : size (H *ᵥ U.col k - (E : ℂ) • U.col k) ≤ η) (hr : 0 < r) :
    ∃ z : ℝ, max (‖column U k‖ - (b+η)/r) 0 ^2 ≤
      intervalProb (fun i => P i ⊗ₖ (1 : Matrix R R ℂ)) m U k (2*r) z := by
  let _ : Nonempty R := ⟨k.2⟩
  have ht := Mbl.Barrier.perturb_unit (separated P Q m n) H hu E
  rw [norm_sub_rev] at ht
  have hd := ht.trans (add_le_add hb he)
  refine probability_of_defect hp (transpose_projective hq) m n E U k hr
    ((size_nonneg _).trans hd) ?_
  rw [defect_eq]
  exact pow_le_pow_left₀ (size_nonneg _) hd 2

/-- When the squared largest Schmidt coefficient is at least a,
a spectral residual of at most one gives probability at least a/4
in a left energy interval of length 4(1+b)/√a, independently of
the dimensions of the two systems. -/
theorem quasimode (hp : Projective P) (hq : Projective Q)
    (m : I → ℝ) (n : J → ℝ)
    (hb : ‖H - separated P Q m n‖ ≤ b)
    (hu : size (U.col k) = 1)
    (he : size (H *ᵥ U.col k - (E : ℂ) • U.col k) ≤ 1)
    (ha : 0 < a) (hs : a ≤ ‖column U k‖^2) :
    ∃ z : ℝ, a/4 ≤
      intervalProb (fun i => P i ⊗ₖ (1 : Matrix R R ℂ)) m U k (4*(1+b)/√a) z := by
  have hb₀ := (norm_nonneg _).trans hb
  have hq₀ := Real.sqrt_pos.mpr ha
  have h : 0 < 2*(1+b)/√a := by positivity
  obtain ⟨z,hz⟩ := interval hp hq m n hb hu he h
  rw [show 2*(2*(1+b)/√a) = 4*(1+b)/√a by ring] at hz
  have ha' := Real.sqrt_le_iff.mpr ⟨norm_nonneg _,hs⟩
  have hdiv : (b+1)/(2*(1+b)/√a) = √a/2 := by
    rw [add_comm b]
    field_simp
  rw [hdiv] at hz
  refine ⟨z,le_trans ?_ hz⟩
  rw [show a/4 = (√a/2)^2 by rw [div_pow,Real.sq_sqrt ha.le]; norm_num]
  exact pow_le_pow_left₀ (by positivity) (le_max_of_le_left (by linarith)) 2

end Mbl.Counting.EnergySchmidt
