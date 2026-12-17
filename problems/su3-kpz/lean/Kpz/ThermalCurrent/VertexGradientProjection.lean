import Kpz.ThermalCurrent.VertexGradientScalar

/-!
# Control by the split Casimir

The form associated with the split Casimir has known eigenvalues on
all sectors. Comparing the sector forms first, and summing the
orthogonal projectors afterwards, avoids dividing by differences of
Casimirs of distinct constituents at the same grade.
-/

noncomputable section

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
    {A : Rep S.𝔤 α} {Sec : LaxData.Sectors A.T} {e : Fin (Sec.k+1) → ℝ}

namespace Casimir

namespace Gradient

variable {Z : PairM α (Fin d)} {M : Type} [Fintype M] {s K : ℝ}

variable [Nonempty α] [NeZero d]

omit [Nonempty α] [NeZero d] in
lemma gradient_scalar
    (he : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)
    (i : Fin (Sec.k+1)) (Y : Matrix α α ℂ) :
    form (Xof A) (Sec.P i Y) = ((S.V.cT*e i:ℝ):ℂ) • Sec.P i Y := by
  rw [form_apply,ad_apply,ad_apply,auxHom_apply,trR_double_comm,he,smul_smul,
    Complex.ofReal_mul]

theorem invariant_bound
    (hi : ∀ b, Commute Z (siteL A b + siteR S.V b)) (hz : Zᴴ = Z)
    (he : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)
    (hK : 0 ≤ K) (hg : ∀ i Y, s^2 * (∑ p : α × α, hn (adM (Sec.P i (unit p)) Y)^2) ≤
      K * e i * intensity (A:=A) Sec i * energy A.T Y)
    (Y : Matrix α α ℂ) :
    (Fintype.card α:ℝ)*d * (s^2 * hn (adM Z (auxHom α _ Y))^2) ≤
      4*N*K * hn Z^2 * hn (adM (Xof A) (auxHom α _ Y))^2 := by
  choose w hw using (covariant hi).diagonal Sec
  rw [decompose hz hw,decompose (Xof_herm A) (gradient_scalar he)]
  simp only [Finset.mul_sum,Complex.ofReal_re]
  refine sum_le_sum fun i _ => ?_
  have h := scalar_bound hi hz (hw i) (eigen_nonneg he i) hK (hg i)
  have hb := mul_le_mul_of_nonneg_right h
    (show 0 ≤ (d:ℝ) * hn (Sec.P i Y)^2 by positivity)
  convert hb using 1 <;> ring

omit [Nonempty α] [NeZero d] in
lemma total_rank (P : PairSpectrum A S.V M) :
    ∑ j, hn (P.P j)^2 = (Fintype.card α:ℝ)*d := by
  simpa only [hn_sq,conjTranspose_one,Matrix.one_mul,Matrix.mul_one,trace_one,
    Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Complex.re_ofReal_mul,
    Complex.natCast_re,Complex.mul_re,Complex.natCast_im,zero_mul,sub_zero]
    using sum_left P 1

theorem projection_bound (P : PairSpectrum A S.V M)
    (he : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)
    (hK : 0 ≤ K) (hg : ∀ i Y, s^2 * (∑ p : α × α, hn (adM (Sec.P i (unit p)) Y)^2) ≤
      K * e i * intensity (A:=A) Sec i * energy A.T Y)
    (Y : Matrix α α ℂ) :
    s^2 * (∑ j, hn (adM (P.P j) (auxHom α _ Y))^2) ≤
      4*N*K*hn (adM (Xof A) (auxHom α _ Y))^2 := by
  have h := sum_le_sum (s:=univ) fun j _ =>
    invariant_bound (P.inv j) (P.herm j) he hK hg Y
  rw [← Finset.mul_sum,← Finset.mul_sum,← Finset.sum_mul,← Finset.mul_sum,total_rank] at h
  have hn : 0 < (Fintype.card α:ℝ)*d :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr (NeZero.pos d))
  apply le_of_mul_le_mul_left _ hn
  exact h.trans_eq (by ring)

end Gradient
end Casimir
end Kpz.ThermalRegister
