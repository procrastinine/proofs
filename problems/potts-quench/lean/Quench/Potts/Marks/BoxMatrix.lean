module

public import Quench.Potts.Torus.BoxSymmetry
public import Quench.Potts.Marks.Translation

/-!
# Spectral expansion for an arbitrary local measurement

A matrix element between row eigenstates acquires the same
translation phase for any finite support. Symmetry of the
insertion yields a nonnegative squared amplitude.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.RowSpectrum

open Matrix SpinTorus
variable {C : Type*} [Fintype C] [DecidableEq C]
    {n m j k t s : ℕ} {l : ℝ} {P : Bulk l} {S : RowSpectrum C n}
local notation "X" => (Fin n → C)
local notation "B" => SpinTorus.transfer C n (SpinTorus.scale P) (SpinTorus.bond l)

def element (S : RowSpectrum C n) (M : Matrix X X ℝ) (a b : X) :=
  star (S.line a).v ⬝ᵥ (M.map Complex.ofReal *ᵥ (S.line b).v)

theorem element_sum (S : RowSpectrum C n) (M : Matrix X X ℝ) (a b : X) :
    S.element M a b =
      ∑ x, ∑ y, star ((S.line a).v x) * M x y * (S.line b).v y := by
  simp only [element,dotProduct,mulVec,Finset.mul_sum,Matrix.map_apply,mul_assoc]
  rfl

theorem element_swap (S : RowSpectrum C n) {M : Matrix X X ℝ} (hM : Mᵀ = M) (a b : X) :
    S.element M b a = star (S.element M a b) := by
  rw [element_sum,element_sum,sum_comm]
  simp only [star_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have he : M y x = M x y := congrArg (fun A => A x y) hM
  simp only [he,star_mul,Complex.star_def,Complex.conj_ofReal,starRingEnd_self_apply]
  ring

theorem element_sub (S : RowSpectrum C n) (M N : Matrix X X ℝ) (a b : X) :
    S.element (M-N) a b = S.element M a b - S.element N a b := by
  simp only [element_sum,Matrix.sub_apply,Complex.ofReal_sub,mul_sub,sub_mul,sum_sub_distrib]

theorem element_smul (S : RowSpectrum C n) (M : Matrix X X ℝ) (c : ℝ) (a b : X) :
    S.element (c • M) a b = c * S.element M a b := by
  simp only [element_sum,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_mul,Finset.mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

theorem element_perm (S : RowSpectrum C n) (M : Matrix X X ℝ) (a b : X)
    (u : Equiv.Perm X) {p q : ℂ}
    (hp : ∀ x, (S.line a).v (u.symm x) = p * (S.line a).v x)
    (hq : ∀ x, (S.line b).v (u.symm x) = q * (S.line b).v x) :
    S.element (M.submatrix u u) a b = star p * q * S.element M a b := by
  rw [element_sum,element_sum]
  simp only [Finset.mul_sum]
  refine Fintype.sum_equiv u _ _ fun x => Fintype.sum_equiv u _ _ fun y => ?_
  have h₁ := hp (u x)
  have h₂ := hq (u y)
  rw [Equiv.symm_apply_apply] at h₁ h₂
  rw [submatrix_apply,h₁,h₂,star_mul]
  ring

variable [Nonempty C] (D : Calibrated C P)
include D

theorem Orthonormal.element_power (ho : S.Orthonormal) (a b : X) (t : ℕ) :
    S.element (B ^ t) a b =
      (S.base P b ^ t : ℂ) * (if a=b then 1 else 0) := by
  have he : (B).map Complex.ofReal *ᵥ (S.line b).v =
      (S.base P b : ℂ) • (S.line b).v := SpinTorus.transfer_bare D _
  unfold element
  change _ ⬝ᵥ (((B ^ t).map Complex.ofRealHom) *ᵥ _) = _
  erw [Matrix.map_pow,power_eigen he,dotProduct_smul,ho a b]
  rfl

theorem Orthonormal.pair_expansion (ho : S.Orthonormal)
    (M N : Matrix X X ℝ) (hN : Nᵀ = N) (t s : ℕ) :
    ((trace (M * B^t * (N * B^s)) : ℝ) : ℂ) =
      ∑ a, ∑ b, ((S.base P a^s * S.base P b^t : ℝ) : ℂ) *
        (S.element M a b * star (S.element N a b)) := by
  have he (i : X) :
      (B).map Complex.ofReal *ᵥ (S.line i).v = (S.base P i : ℂ) • (S.line i).v :=
    SpinTorus.transfer_bare D _
  have ht (A : Matrix X X ℝ) : ((trace A : ℝ):ℂ) = trace (A.map Complex.ofRealHom) := by
    simp [Matrix.trace]
  rw [← mul_assoc _ N _,ht,Matrix.map_mul,Matrix.map_mul,Matrix.map_mul,Matrix.map_pow,
    Matrix.map_pow,ho.trace_eq]
  refine sum_congr rfl fun i _ => ?_
  erw [← Matrix.mulVec_mulVec,power_eigen (he i),Matrix.mulVec_smul,
    ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    ← ho.resolve (N.map Complex.ofReal *ᵥ (S.line i).v),
    Matrix.mulVec_sum,Matrix.mulVec_sum,dotProduct_smul,dotProduct_sum,
    smul_eq_mul,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  erw [Matrix.mulVec_smul,power_eigen (he j),Matrix.mulVec_smul,
    Matrix.mulVec_smul,dotProduct_smul,dotProduct_smul,← S.element_swap hN i j]
  simp only [element,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_pow]
  ring_nf
  rfl

end Quench.Potts.RowSpectrum
