module

public import Quench.Potts.RowPair
public import Quench.Matrices.PottsHeat

/-!
# Heat evolution and square-lattice propagation in the same basis
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Matrix

variable {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ} {x : I → ℂ} {c : ℂ}

theorem power_eigen (h : A *ᵥ x = c • x) (k : ℕ) : (A^k) *ᵥ x = c^k • x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,← mulVec_mulVec,h,mulVec_smul,ih,smul_smul,pow_succ']

omit [DecidableEq I] in
theorem complex_eigen_iff {W : Matrix I I ℝ} {r : ℝ} :
    W.map Complex.ofReal *ᵥ x = (r:ℂ) • x ↔
      W *ᵥ (fun i => (x i).re) = r • (fun i => (x i).re) ∧
      W *ᵥ (fun i => (x i).im) = r • (fun i => (x i).im) := by
  simp only [funext_iff,Complex.ext_iff,mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,
    Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,Matrix.map_apply,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero,forall_and]

theorem real_exp_eigen [Nonempty I] {W : Matrix I I ℝ} {r : ℝ}
    (h : W.map Complex.ofReal *ᵥ x = (r:ℂ) • x) (t : ℝ) :
    (NormedSpace.exp (t • W)).map Complex.ofReal *ᵥ x = (exp (t*r) : ℂ) • x := by
  rw [complex_eigen_iff] at h ⊢
  exact ⟨Heat.exp_eigen h.1 t,Heat.exp_eigen h.2 t⟩

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n : ℕ} {l : ℝ}
  (Ω : Vacuum (finRotate n) C)

/-- Two normalized diagonal transfers with the shift undone. -/
def pairMatrix (l : ℝ) (z : ℂ) :=
  (shift (finRotate n) (C := C)).map Complex.ofReal *
    ((Ω.line.entireValue l z)⁻¹ ^ 2 • (entireRow C (finRotate n) l z)^2)

namespace RowLine

variable (L : RowLine C (finRotate n))

omit [Nonempty C] in
theorem entire_action (l : ℝ) (z : ℂ) :
    entireRow C (finRotate n) l z *ᵥ L.v = L.entireValue l z • L.v :=
  L.homogeneous_eigen _ _

theorem pair_action (l : ℝ) (z : ℂ) :
    pairMatrix Ω l z *ᵥ L.v = L.pairRow Ω l z • L.v := by
  rw [pairMatrix,← mulVec_mulVec,smul_mulVec,power_eigen (L.entire_action l z),mulVec_smul,
    mulVec_smul,L.shift_eigen,smul_smul,smul_smul,pairRow,div_eq_mul_inv,mul_pow]
  congr 1
  ring

theorem square_action (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2) (k : ℕ) :
    (pairMatrix Ω l (1/2))^k *ᵥ L.v = ((L.square Ω l ^ k : ℝ) : ℂ) • L.v := by
  rw [power_eigen (L.pair_action Ω l (1/2)),L.pairRow_centre Ω hq hl hl',Complex.ofReal_pow]

theorem heat_action (l t : ℝ) :
    (heat (finRotate n) Ω.energy (t / velocity l)).map Complex.ofReal *ᵥ L.v =
      (exp (-(t * L.gap Ω l)) : ℂ) • L.v := by
  have h : (Ω.energy • (1 : Matrix (Fin n → C) (Fin n → C) ℝ) -
      H (finRotate n)).map Complex.ofReal *ᵥ L.v = (↑(Ω.energy-L.energy:ℝ):ℂ) • L.v := by
    have he : (Ω.energy • (1 : Matrix (Fin n → C) (Fin n → C) ℝ) -
        H (finRotate n)).map Complex.ofReal =
        (Ω.energy:ℂ) • (1 : Matrix (Fin n → C) (Fin n → C) ℂ) -
          (H (finRotate n)).map Complex.ofReal := by
      ext i j
      by_cases hi : i = j <;> simp [hi]
    rw [he,sub_mulVec,smul_mulVec,one_mulVec,L.H_action,Complex.ofReal_sub,sub_smul]
  rw [heat,real_exp_eigen h,show t/velocity l*(Ω.energy-L.energy) = -(t*L.gap Ω l)
    by rw [gap];ring]

end RowLine

end Quench.Potts
end
