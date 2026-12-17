import Kpz.ModeExclusion.PulseResidual

/-!
# Spatial variance of the pulse residual

Conditioning after the delay uses the same invariant-sector resolvent
for both terms. This gains one power of the small residual in the
variance bound, uniformly in the interval length and the rapidity.
-/
noncomputable section

open Matrix Finset Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Braid
open Kpz.LaxFamily Kpz.Lax Kpz.Profile.Cut.Contact
open scoped Kronecker

namespace Kpz.ModeExclusion.Quantum

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {n d a b s t : ℕ} [NeZero d]
  {S : Kpz.LaxFamily.Setting n d} {R : RectangleModule ι d a s}
  {W : RectangleModule κ d b t} {D : Mat (ι × κ)} {v : ℝ}

open RectangleModule Kpz.Setting Kpz.Fibre Kpz.Profile.Cut
open scoped InnerProductSpace

open Kpz.Profile.Optical
variable {E : Mat (ι × κ)}
  (h : Tangent (frontAxis κ R) (backAxis ι W) v (joint d E) (joint d D))
  (ht : tauA D = 0)
  (hS : IsDefiningSU S) (ha : a < d) (ha₁ : 1 ≤ a) (hb : b < d) (hb₁ : 1 ≤ b)
  (hs : 1 ≤ s) (hu : 1 ≤ t) (hw : 2*halfWidth b t ≤ halfWidth a s)


private lemma lag_sub (x y z : Hs d) (r : ℝ) (m : ℕ) :
    ‖∑ i ∈ range m, ⟪x,Sh i ((2:ℂ)⁻¹ • y - ((r^2:ℝ):ℂ)⁻¹ • z)⟫_ℂ‖ ≤
      2⁻¹ * ‖∑ i ∈ range m, ⟪x,Sh i y⟫_ℂ‖ +
      (r^2)⁻¹ * ‖∑ i ∈ range m, ⟪x,Sh i z⟫_ℂ‖ := by
  simp only [map_sub,map_smul,inner_sub_right,inner_smul_right,
    Finset.sum_sub_distrib,← Finset.mul_sum]
  refine (norm_sub_le _ _).trans_eq ?_
  rw [norm_mul,norm_mul,norm_inv,show ‖(2:ℂ)‖ = 2 by norm_num,norm_inv,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]

private lemma lag_aux {r b γ c L X A B Y Z M : ℝ} (hr : 0 < r)
    (hγ : 0 < γ) (hL : 0 ≤ L) (hX : 0 ≤ X)
    (hA : γ * A ≤ X * (8 * L * Y))
    (hB : γ * B ≤ L * (X * (γ * Z + 4 * M)))
    (hY : Y ≤ c * (8*b/r)) (hZ : Z ≤ c * (r*b)) (hM : M ≤ c * (2*r*b)) :
    γ * (2⁻¹ * A + (r^2)⁻¹ * B) ≤ L * (X * ((γ+40) * c * (b/r))) := by
  have h₁ := hA.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hY (by positivity)) hX)
  have h₂ := hB.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hZ hγ.le)
      (mul_le_mul_of_nonneg_left hM (by norm_num))) hX) hL)
  rw [mul_add γ, mul_left_comm γ, mul_left_comm γ]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2⁻¹))
    (mul_le_mul_of_nonneg_left h₂ (inv_nonneg.mpr (sq_nonneg r)))).trans_eq ?_
  field_simp
  ring

include hS ha ha₁ hb hb₁ hu in
lemma residual_support (j : ℕ) : residual hS R W D ha ha₁ hb hb₁ v j ∈ HL (Set.Iic 0) :=
  Submodule.sub_mem _ (Submodule.smul_mem _ _ (bn_mem _ _)) (Submodule.smul_mem _ _
    (planes_support S R W _ _ (regular_rectangle S W hS hb.le hb₁ hu v) j))
include h ht hS ha ha₁ hb hb₁ hu hw in
lemma Tangent.residual_lag {x : Hs d} (hx : x ∈ HL (Set.Iic 0)) (j m : ℕ) :
    S.V.cT * ‖∑ i ∈ range m, ⟪x,Sh i (residual hS R W D ha ha₁ hb hb₁ v j)⟫_ℂ‖ ≤
      (halfWidth b t^2+v^2) *
        (‖x‖ * ((S.V.cT+40) * pulseScale S * (halfWidth b t / halfWidth a s))) := by
  let G := R.realGate S hS ha.le ha₁ 0
  let H := W.realGate S hS hb.le hb₁ v
  have hp : Product (directed G H) R W v := paired_product hS R W ha.le ha₁ hb.le hb₁ v
  have ha' := (front_radius (κ := κ) R ha.le ha₁).pos
  have hb' := (back_radius (ι := ι) W hb.le hb₁).pos
  have hL : 1 ≤ halfWidth b t^2 + v^2 := by rw [add_comm]; exact rowDenom_ge hb₁ hu v
  have hi : Invariant R W D := h.total
  have hA := hp.window hS ha.le ha₁ hb.le hb₁ hw hi ht hx m
  have hB := plane_window S R W G H hS ha.le ha₁ hb.le hb₁ hw hp
    (regular_rectangle S W hS hb.le hb₁ hu v) hL (rectangle_eigen S W hS hb hb₁ v) hx j m
  have e (i : ℕ) := bn_translate (directed G H) D i
  simp_rw [e] at hA
  have hu' := lag_aux (b := halfWidth b t) (c := pulseScale S) (L := halfWidth b t^2+v^2)
    ha' S.cV_pos (by positivity) (norm_nonneg x) hA hB
    (unscale S (h.bound ht hS ha.le ha₁ hb.le hb₁ hw) (by positivity))
    (amplitude_le S R W ha hb)
    (unscale S (Quantum.mixed_bound S R W hS ha.le ha₁ hb.le hb₁) (by positivity))
  unfold residual pairedRow
  exact (mul_le_mul_of_nonneg_left (lag_sub x ((directed G H).bn D 0)
    (planes S R W G H j) (halfWidth a s) m) S.cV_pos.le).trans hu'

def varianceFactor (S : Kpz.LaxFamily.Setting n d) :=
  2 * (S.V.cT + 40) * (pulseScale S)^2 / S.V.cT

omit [NeZero d] in
lemma varianceFactor_pos (S : Kpz.LaxFamily.Setting n d) : 0 < varianceFactor S := by
  have hp := pulseScale_pos S
  have hγ := S.cV_pos
  unfold varianceFactor
  positivity

include h ht hS ha ha₁ hb hb₁ hs hu hw in
theorem Tangent.variance (j m : ℕ) :
    ‖∑ i ∈ range m, Sh i (residual hS R W D ha ha₁ hb hb₁ v j)‖^2 ≤
      varianceFactor S * m * (halfWidth b t^2 + v^2) * (halfWidth b t / halfWidth a s)^2 *
        smallRate (halfWidth a s) (halfWidth b t) v j := by
  have hp := pulseScale_pos S
  have hγ := S.cV_pos
  have ha' := (front_radius (κ := κ) R ha.le ha₁).pos
  have hb' := (back_radius (ι := ι) W hb.le hb₁).pos
  have hc := h.residual_lag ht hS ha ha₁ hb hb₁ hu hw
    (residual_support (R := R) (W := W) (D := D) (v := v) hS ha ha₁ hb hb₁ hu j) j
  have hn := h.residual_size ht hS ha ha₁ hb hb₁ hs hu hw j
  apply le_of_mul_le_mul_left _ hγ
  refine (translate_bound _ hγ hc m).trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn (by positivity))
      (by positivity)) (by positivity)).trans_eq ?_)
  unfold varianceFactor
  field_simp

end Kpz.ModeExclusion.Quantum
