import Kpz.ThermalCurrent.VertexGradientForm

/-!
# A sector estimate for invariant projectors

When a joint operator is invariant, the derivatives in its auxiliary
indices equal the negatives of the physical derivatives. This bounds
the sector commutator form by the physical Casimir regardless of the
number of auxiliary spins.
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

variable {Z : PairM α (Fin d)} {s K : ℝ}

lemma block_energy (Z : PairM α (Fin d)) (Y : Matrix α α ℂ) :
    hn (adM Z (auxHom α _ Y))^2 =
      ∑ a, ∑ b, hn (adM Y (blkM Z a b))^2 := by
  rw [ad_skew,hn_neg,hn_sq_blkM]
  simp only [ad_apply,auxHom_apply,blkM_sub,blkM_kron_mul,blkM_mul_kron]

lemma energy_blocks (A : Rep S.𝔤 α) (Z : PairM α (Fin d)) :
    energy (siteL A) Z = ∑ a, ∑ b, energy A.T (blkM Z a b) := by
  have he (b : Fin N) : hn (adM (siteL A b) Z)^2 =
      ∑ x, ∑ y, hn (adM (A.T b) (blkM Z x y))^2 := by
    rw [ad_skew,hn_neg]
    exact block_energy Z (A.T b)
  simp only [energy,he]
  exact sum3_rot _

lemma site_energy [Nonempty α] [NeZero d]
    (hi : ∀ b, Commute Z (siteL A b + siteR S.V b)) :
    energy (siteL A) Z ≤ 4*(N*S.V.cT)*hn Z^2 := by
  have he (b : Fin N) : adM (siteL A b) Z = - adM (siteR S.V b) Z := by
    have h : adM (siteL A b + siteR S.V b) Z = 0 := sub_eq_zero.mpr (hi b).symm.eq
    rw [ad_skew,ad_skew (siteR S.V b),neg_inj]
    exact eq_neg_of_add_eq_zero_left (by rw [← map_add,ad_skew,h,neg_zero])
  have hb := energy_bound (right_herm S) (site_square S) Z
  simpa only [energy,he,hn_neg] using hb

variable [Nonempty α] [NeZero d]

lemma scalar_bound {i : Fin (Sec.k+1)} {z : ℂ}
    (hi : ∀ b, Commute Z (siteL A b + siteR S.V b)) (hz : Zᴴ = Z)
    (hd : ∀ Y, form Z (Sec.P i Y) = z • Sec.P i Y)
    (he : 0 ≤ e i) (hK : 0 ≤ K)
    (hg : ∀ Y, s^2 * (∑ p : α × α, hn (adM (Sec.P i (unit p)) Y)^2) ≤
      K * e i * intensity (A:=A) Sec i * energy A.T Y) :
    s^2 * (d * (z.re * Fintype.card α)) ≤ K * e i * (4*(N*S.V.cT)*hn Z^2) := by
  have h (p : α × α) : hn (adM Z (auxHom α _ (Sec.P i (unit p))))^2 =
      ∑ a, ∑ b, hn (adM (Sec.P i (unit p)) (blkM Z a b))^2 :=
    block_energy Z _
  have hh := sum_le_sum (s:=univ) fun a _ =>
    sum_le_sum (s:=univ) fun b _ => hg (blkM Z a b)
  simp only [← Finset.mul_sum] at hh
  rw [← sum3_rot,← energy_blocks] at hh
  simp only [← h,sector_norm hz hd,← Finset.mul_sum,frame_mass,dimension_eq] at hh
  have hp := intensity_pos (A:=A) Sec i
  apply le_of_mul_le_mul_right _ hp
  have hb := mul_le_mul_of_nonneg_left (site_energy hi)
    (show 0 ≤ K * e i * intensity (A:=A) Sec i by positivity)
  convert hh.trans hb using 1 <;> ring

end Gradient
end Casimir
end Kpz.ThermalRegister
