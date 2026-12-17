import Kpz.ThermalCurrent.VertexGenerator
import Kpz.Yangian.Tracial

/-!
# A strict inequality between the site and adjoint Casimirs

The sum of squares of the anticommutators of a fixed generator
with all generators measures the distance to equality. The diagonal
term alone is nonzero. No classification of representations is used.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}


namespace SpinCasimir

variable [Nonempty α] (A : Rep G α)

omit [Nonempty α] in
theorem bracket (b : Fin N) :
    ∑ a, ms (adM (A.T a) (A.T b)) = G.Cadj * A.cT := by
  have he (a : Fin N) : (adM (A.T a) (A.T b))ᴴ = -adM (A.T a) (A.T b) := by
    rw [ad_apply,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,A.herm,A.herm,neg_sub]
  have hn (Y : Matrix α α ℂ) : ntr (-Y) = -ntr Y := by simp [ntr]
  simp only [ms,he,Matrix.neg_mul,hn,ntr_ad,neg_neg,← Complex.re_sum,← ntr_sum,
    ← Finset.mul_sum]
  change (ntr (A.T b * A.cas (A.T b))).re = _
  rw [A.cas_T,mul_smul_comm,ntr_smul,A.trace_orth,ite_eq_left rfl,← Complex.ofReal_mul,
    Complex.ofReal_re]

theorem product (b : Fin N) :
    ∑ a, ms (A.T a * A.T b) = N * A.cT * A.cT := by
  simp only [ms,conjTranspose_mul,A.herm,← Complex.re_sum,← ntr_sum]
  simp_rw [← Matrix.mul_assoc,Matrix.mul_assoc (A.T b) (A.T _)]
  rw [← Finset.sum_mul,← Finset.mul_sum,generator_casimir,mul_smul_comm,
    Matrix.mul_one,smul_mul_assoc,ntr_smul,A.trace_orth,ite_eq_left rfl,
    ← Complex.ofReal_mul,Complex.ofReal_re]

omit [Nonempty α] in
theorem pair (a b : Fin N) :
    ms (adM (A.T a) (A.T b)) + ms (A.T a * A.T b + A.T b * A.T a) =
      4 * ms (A.T a * A.T b) := by
  have h : ms (A.T b * A.T a) = ms (A.T a * A.T b) := by
    simp only [ms,conjTranspose_mul,A.herm]
    rw [ntr_mul_comm]
  rw [ad_apply,ms_sub,ms_add,h]; ring

theorem anticommutator (b : Fin N) :
    ∑ a, ms (A.T a * A.T b + A.T b * A.T a) = (4 * N * A.cT - G.Cadj) * A.cT := by
  have h := Finset.sum_congr (s₁:=univ) rfl (fun a _ => pair A a b)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,bracket,product] at h
  linarith

theorem strict (b : Fin N) (ha : 0 < A.cT) : G.Cadj < 4 * N * A.cT := by
  have h : 0 < ∑ a, ms (A.T a * A.T b + A.T b * A.T a) := by
    refine sum_pos' (fun _ _ => ms_nonneg _) ⟨b,mem_univ _,ms_pos fun he => ?_⟩
    have hn := congrArg ntr he
    rw [ntr_add,A.trace_orth,ite_eq_left rfl,ntr_zero,← Complex.ofReal_add] at hn
    exact (add_pos ha ha).ne' (Complex.ofReal_eq_zero.mp hn)
  rw [anticommutator] at h
  exact sub_pos.mp (pos_of_mul_pos_left h ha.le)

end SpinCasimir
end Kpz.ThermalCurrent
