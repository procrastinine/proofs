module

public import Quench.Potts.Columns.ArcSignal

/-!
# Cancelling the scalar shifts in real and imaginary time
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Spatial.Arcs

open Heat Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] {n m p l k : ℕ} {a b c β : ℝ}
local notation "X" => (Fin n → C)

open Kubo NormedSpace Protocol
open scoped Matrix.Norms.Operator
variable [Nonempty C] {s r F M : ℝ} {u g h : Fin n → C → ℝ}

theorem base_wave (β t : ℝ) (n : ℕ) (C : Type*) [Fintype C] [DecidableEq C]
    [Nonempty C] :
    exp ((Complex.I*t) • base C n β) =
      Complex.exp (Complex.I*t*β*(2*n)) • unitary C n (β*t) := by
  let J := (Fin n → C)
  let z := Complex.I*t*β*(2*n)
  have he : exp (z • (1 : Matrix J J ℂ)) = Complex.exp z • (1 : Matrix J J ℂ) := by
    apply Matrix.mulVec_injective
    funext x
    rw [smul_mulVec,one_mulVec]
    exact complex_exp_eigen (by rw [smul_mulVec,one_mulVec])
  have hh : (Complex.I*t) • base C n β = z • (1 : Matrix J J ℂ) +
      (-Complex.I * ↑(β*t)) • (H (C := C) (finRotate n)).map Complex.ofReal := by
    rw [base,G,map_smul,map_sub,map_smul,map_one,embed_apply,Fintype.card_fin,
      RCLike.real_smul_eq_coe_smul (K := ℂ) β,
      RCLike.real_smul_eq_coe_smul (K := ℂ) ((2:ℝ)*n)]
    change (Complex.I*t) • (β:ℂ) •
      (((((2:ℝ)*n):ℝ):ℂ) • (1 : Matrix J J ℂ) - (H (finRotate n)).map Complex.ofReal) = _
    rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_natCast,
      smul_smul,smul_sub,smul_smul,sub_eq_add_neg,← neg_smul]
    congr 2
    ring
  rw [hh,Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _),he,
    Matrix.smul_mul,one_mul,Kubo.unitary]

theorem base_motion (β t : ℝ) (D : Matrix X X ℂ) :
    motion (base C n β) D (Complex.I*t) = moved (β*t) D := by
  rw [motion,show -(Complex.I*t) = Complex.I*↑(-t) by simp,base_wave,base_wave,Kubo.moved,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← Complex.exp_add,
    Complex.ofReal_neg,show Complex.I*(-(t:ℂ))*β*(2*n)+Complex.I*t*β*(2*n) = 0 by ring,
    Complex.exp_zero,one_smul,mul_neg]

omit [Fintype C] [Nonempty C] in
theorem field_scale (t : ℝ) (g : Fin n → C → ℝ) : spinField (fun i a => t * g i a) =
    t • spinField g := by
  rw [source_matrix,source_matrix]
  ext x y
  by_cases h : x = y <;> simp [h,source,mul_sum]

theorem prepared_shift (β s : ℝ) (g : Fin n → C → ℝ) :
    prepared β (s • spinField g) =
      Real.exp (β*(n*bulkEnergy C-2*n)) •
        segment β (β*s) g := by
  rw [prepared,segment,← Heat.add_identity,G,Fintype.card_fin,
    ← smul_smul β (n*bulkEnergy C-2*n),← smul_smul β s,
    ← smul_add,← smul_add,← add_assoc,sub_smul,sub_add_sub_cancel]

end Quench.Potts.Spatial.Arcs
end
