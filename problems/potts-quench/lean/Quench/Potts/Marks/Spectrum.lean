module

public import Quench.Potts.Torus.SquareNormalization

/-!
# Matrix elements of a real spin in the simultaneous row basis

One may choose the eigenlines orthonormally, so that the common
eigenbasis of the physical translations, the Hamiltonian and the
transfer matrices gives positive spectral weights.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts

open Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
  {l : ℝ} {P : Bulk l}

namespace RowSpectrum

local notation "X" => (Fin n → C)

def Orthonormal (S : RowSpectrum C n) : Prop :=
  ∀ i j, star (S.line i).v ⬝ᵥ (S.line j).v = if i = j then 1 else 0

theorem exists_orthonormal (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C]
    (n : ℕ) (e : Equiv.Perm C) :
    ∃ S : RowSpectrum C n, S.Orthonormal ∧
      ∀ i, (relabel (Fin n) e).map Complex.ofReal *ᵥ (S.line i).v =
        (S.line i).value ((relabel (Fin n) e).map Complex.ofReal) • (S.line i).v := by
  obtain ⟨b,hb⟩ := row_basis (finRotate n) e
  choose L hL he using hb
  refine ⟨⟨b.toBasis.map (WithLp.linearEquiv 2 ℂ _),L,fun i => by
    rw [Module.Basis.map_apply,OrthonormalBasis.coe_toBasis]
    exact hL i⟩, ?_, he⟩
  intro i j
  change star (L i).v ⬝ᵥ (L j).v = _
  rw [hL i,hL j,dotProduct_comm]
  simpa only [EuclideanSpace.inner_eq_star_dotProduct] using b.inner_eq_ite i j

variable {S : RowSpectrum C n} (h : S.Orthonormal)

include h

theorem Orthonormal.resolve (u : X → ℂ) :
    ∑ i, (star (S.line i).v ⬝ᵥ u) • (S.line i).v = u := by
  have hr := S.basis.sum_repr u
  simp only [← S.vec] at hr
  refine Eq.trans (sum_congr rfl fun i _ => ?_) hr
  congr 1
  conv_lhs => rhs; rw [← hr]
  simp [dotProduct_sum,dotProduct_smul,h _ _]

theorem Orthonormal.identity :
    ∑ i, vecMulVec (S.line i).v (star (S.line i).v) = 1 := by
  apply Matrix.mulVec_injective
  funext x
  rw [Matrix.sum_mulVec, one_mulVec]
  simp only [vecMulVec_mulVec]
  refine (sum_congr rfl fun i _ => ?_).trans (h.resolve x)
  funext a
  simp [mul_comm]

theorem Orthonormal.trace_eq (M : Matrix X X ℂ) :
    trace M = ∑ i, star (S.line i).v ⬝ᵥ (M *ᵥ (S.line i).v) := by
  conv_lhs => rw [← mul_one M, ← h.identity]
  rw [Matrix.mul_sum,Matrix.trace_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,dotProduct_comm]

omit h

def entry (S : RowSpectrum C n) (f : (Fin n → C) → ℝ) (i j : Fin n → C) :=
  star (S.line i).v ⬝ᵥ ((diagonal f).map Complex.ofReal *ᵥ (S.line j).v)

theorem entry_sum (S : RowSpectrum C n) (f : X → ℝ) (i j : X) :
    S.entry f i j = ∑ a, star ((S.line i).v a) * f a * (S.line j).v a := by
  simp [entry, dotProduct, mulVec, diagonal_apply, apply_ite Complex.ofReal, ite_mul,
    mul_assoc]

theorem entry_swap (S : RowSpectrum C n) (f : X → ℝ) (i j : X) :
    S.entry f j i = star (S.entry f i j) := by
  rw [entry_sum,entry_sum,star_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [star_mul,Complex.star_def,Complex.conj_ofReal,starRingEnd_self_apply]
  ring

variable [Nonempty C] (D : Calibrated C P)

def base (S : RowSpectrum C n) (P : Bulk l) (i : Fin n → C) :=
  ‖(S.line i).bare P (1/2)‖^2

omit [Nonempty C] in
theorem base_nonneg (S : RowSpectrum C n) (P : Bulk l) (i : X) :
    0 ≤ S.base P i := sq_nonneg _

include h D

theorem Orthonormal.expansion (f g : X → ℝ) (t s : ℕ) :
    (Heat.spinWord (SpinTorus.transfer C n (SpinTorus.scale P) (SpinTorus.bond l))
        f g t s : ℂ) =
      ∑ i, ∑ j, ((S.base P i^s * S.base P j^t : ℝ) : ℂ) *
        (S.entry f i j * star (S.entry g i j)) := by
  let A := SpinTorus.transfer C n (SpinTorus.scale P) (SpinTorus.bond l)
  have he (i : X) :
      A.map Complex.ofReal *ᵥ (S.line i).v = (S.base P i : ℂ) • (S.line i).v :=
    SpinTorus.transfer_bare D _
  have ht (B : Matrix X X ℝ) : ((trace B : ℝ):ℂ) = trace (B.map Complex.ofRealHom) := by
    simp [Matrix.trace]
  rw [Heat.spinWord,ht,Matrix.map_mul,Matrix.map_mul,Matrix.map_mul,Matrix.map_pow,
    Matrix.map_pow,h.trace_eq]
  refine sum_congr rfl fun i _ => ?_
  erw [← Matrix.mulVec_mulVec,power_eigen (he i),Matrix.mulVec_smul,
    ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    ← h.resolve ((diagonal g).map Complex.ofReal *ᵥ (S.line i).v),
    Matrix.mulVec_sum, Matrix.mulVec_sum, dotProduct_smul, dotProduct_sum,
    smul_eq_mul, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  erw [Matrix.mulVec_smul,power_eigen (he j),Matrix.mulVec_smul,
    Matrix.mulVec_smul,dotProduct_smul,dotProduct_smul,← S.entry_swap g i j]
  simp only [entry,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_pow]
  ring_nf
  rfl

theorem Orthonormal.positive_expansion (f : X → ℝ) (t s : ℕ) :
    Heat.spinWord (SpinTorus.transfer C n (SpinTorus.scale P) (SpinTorus.bond l))
        f f t s =
      ∑ i, ∑ j, S.base P i^s * S.base P j^t * ‖S.entry f i j‖^2 := by
  apply Complex.ofReal_injective
  rw [h.expansion D]
  simp [Complex.mul_conj,Complex.normSq_eq_norm_sq]

end RowSpectrum

end Quench.Potts
