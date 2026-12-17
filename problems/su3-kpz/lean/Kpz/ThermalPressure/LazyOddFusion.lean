import Kpz.ThermalPressure.LazyOddForm
import Kpz.Profile.ScatterPairedGap

/-!
# The normalized split gate identities
-/

noncomputable section

open Matrix Finset Kpz.CurrentBound Kpz.LaxFamily Kpz.Lax
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Gap Kpz.Profile.Casimir
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalPressure.HalfLine

namespace OddCell

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  {M B X Y Z : Matrix α α ℂ} {r D c ε : ℝ}

omit [Nonempty α] in
theorem normal_form {W : Matrix α α ℂ} (hu : Mᴴ*M = 1)
    (hb : Bᴴ = B) (hn : ‖B‖ ≤ 4) (hw : Wᴴ = -W) (ha : B*W = -(W*B))
    {z : ℂ} (hz : star z = -z) (hz' : ‖z‖ ≤ 2) (hc : 1 ≤ c)
    (hm : M = (c:ℂ) • 1 - (1/2:ℂ) • (B*B) + (z • B + W)) : Shape M B := by
  have he : M+Mᴴ = ((2*c:ℝ):ℂ) • 1 - B*B := by
    rw [hm,conjTranspose_add,conjTranspose_add,conjTranspose_smul,hz,hb,hw,
      conjTranspose_sub,conjTranspose_smul,conjTranspose_smul,conjTranspose_one,
      conjTranspose_mul,hb,Complex.star_def,Complex.conj_ofReal,
      map_div₀,map_one,map_ofNat,Complex.ofReal_mul,Complex.ofReal_ofNat]
    module
  refine ⟨hu,hb,hn,⟨2*c,by linarith,he⟩,2*z,?_,?_⟩
  · rw [norm_mul,Complex.norm_ofNat]; linarith
  rw [he,hm,Complex.ofReal_mul,Complex.ofReal_ofNat]
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc,ha]
  module

variable {u t : ℝ}

def scale (r u t : ℝ) := (Real.sqrt (pairDen r u t))⁻¹

lemma scale_sq (r u t : ℝ) : (scale r u t : ℂ) * (scale r u t : ℂ) = (pairDen r u t : ℂ)⁻¹ := by
  have hp : 0 ≤ pairDen r u t := norm_nonneg _
  rw [scale,← Complex.ofReal_mul,← sq,inv_pow,Real.sq_sqrt hp,Complex.ofReal_inv]

lemma scale_bounds (hr : 1 ≤ r) (ht : |t| ≤ 1) (u : ℝ) :
    0 ≤ scale r u t ∧ scale r u t*(r+|u|) ≤ 2 ∧
    1 ≤ (pairDen r u t)⁻¹*(u^2+t^2/4+r^2) := by
  have hp := pairDen_pos hr ht u
  refine ⟨by unfold scale; positivity,?_,?_⟩
  · rw [scale,inv_mul_le_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hp.le]
    nlinarith [sq_abs t,sq_abs u,abs_nonneg t,pairDen_lower r u t,sq_nonneg (r-|u|)]
  rw [le_inv_mul_iff₀ hp,mul_one]
  apply le_of_sq_le_sq _ (by positivity)
  rw [pairDen_sq]
  nlinarith only [sq_nonneg (r*t)]

omit [Nonempty α] in
lemma expanded (X Y : Matrix α α ℂ) (r u t : ℝ) :
    fusionGate X Y r u t =
      (((pairDen r u t)⁻¹*(u^2+t^2/4+r^2):ℝ):ℂ) • 1 -
        (1/2:ℂ) • (((scale r u t):ℂ) • X * (((scale r u t):ℂ) • X)) +
      ((Complex.I * ((u * scale r u t:ℝ):ℂ)) • ((scale r u t:ℂ) • X) +
        (((pairDen r u t:ℂ)⁻¹)*(1/2:ℂ)) • fusionEdge X Y t) := by
  rw [fusionGate,fusionNumerator,fusionEven,fusionOdd,Complex.ofReal_mul,
    Complex.ofReal_inv,Complex.ofReal_mul,← scale_sq]
  simp only [Matrix.mul_smul,Matrix.smul_mul]
  module

omit [Nonempty α] in
theorem fusion_shape (h : X * Y = -(Y * X)) (hx : X.IsHermitian) (hy : Y.IsHermitian)
    (hs : ‖X‖ ≤ 2*r) (hr : 1 ≤ r) (ht : |t| ≤ 1) (u : ℝ)
    (hunit : (fusionGate X Y r u t)ᴴ * fusionGate X Y r u t = 1) :
    Shape (fusionGate X Y r u t) ((scale r u t:ℂ) • X) := by
  obtain ⟨h₀,h₁,h₂⟩ := scale_bounds hr ht u
  refine normal_form hunit ?_ ?_ ?_ ?_ ?_ ?_ h₂ (expanded X Y r u t)
  · rw [conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,hx.eq]
  · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h₀]
    nlinarith [abs_nonneg u]
  · rw [conjTranspose_smul,fusionEdge_skew h hx hy,Complex.star_def,map_mul,
      map_inv₀,Complex.conj_ofReal,map_div₀,map_one,map_ofNat,smul_neg]
  · rw [Matrix.mul_smul, Matrix.smul_mul, fusionEdge_anti h, Matrix.mul_smul, Matrix.smul_mul,
      smul_neg,smul_neg,smul_comm]
  · rw [Complex.star_def,map_mul,Complex.conj_I,Complex.conj_ofReal,neg_mul]
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg h₀]
  nlinarith

open RectangleModule
theorem paired_shape {d a s : ℕ} [NeZero d] (P : RectangleModule α d a s)
    (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s) (u t : ℝ) (ht : |t| ≤ 1) :
    Shape (P.pairedAsGate ha₀ ha hs u t ht).R
      ((scale (halfWidth a s) u t:ℂ) • P.totalSpin) :=
  fusion_shape (P.anticommutation ha.le) (P.total_hermitian ha.le)
    (P.relative_hermitian ha.le) (P.totalSpin_norm ha) (width_ge_one ha₀ hs) ht u
    (P.pairedAsGate ha₀ ha hs u t ht).unit_left

end OddCell

end Kpz.ThermalPressure.HalfLine

