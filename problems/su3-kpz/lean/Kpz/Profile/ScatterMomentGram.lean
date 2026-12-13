import Kpz.Profile.ScatterMomentFibre

/-!
# The Gram matrix of two charges at opposite rapidities

Both cuts have the same decay rate because the row denominator is
even. Their difference therefore has an explicitly summable covariance,
and the charge balance law translates this covariance into the overlap
of the two transported site charges.
-/

noncomputable section
open Matrix Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate Kpz.Setting
open Kpz.LaxFamily Kpz.Fibre
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Optical
open Scatter Scatter.RectangleModule Cut Cut.Contact Cut.Innovation

variable {n d a s : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d}
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (R : RectangleModule ι d a s) (hS : IsDefiningSU S) (ha₁ : 1 ≤ a) (ha : a < d)
  {q : Matrix (Fin d) (Fin d) ℂ}

lemma rowDenom_neg (a s : ℕ) (u : ℝ) : rowDenom a s (-u) = rowDenom a s u := by
  rw [rowDenom,rowDenom,neg_sq]

lemma charge_transform {χ L W k : ℝ} (hχ : 0 < χ) (hw : 1 ≤ W)
    {X : Hs d} {x : Kf d} (hn : ‖X‖ ^ 2 / 2 / χ = L)
    (h : ∀ m : ℕ, ⟪X,Sh (m:ℤ) X⟫_ℂ =
      ((1-1/W:ℝ):ℂ)^m * ⟪X,X⟫_ℂ)
    (hx : HasFib k (((Real.sqrt χ : ℂ)⁻¹) • (Sh (-1) X - X)) (x : Hs d)) :
    ‖x‖ ^ 2 = Dk k^2 * 2*L*(2*W-1)/(1+W*(W-1)*Dk k^2) := by
  let f (m : ℤ) := (χ:ℂ)⁻¹ * ⟪X,Sh m X⟫_ℂ
  have h₀ : (χ:ℂ)⁻¹ * ⟪X,X⟫_ℂ = ((2*L:ℝ):ℂ) := by
    rw [inner_self_eq_norm_sq_to_K,←hn]
    change (χ:ℂ)⁻¹ * (‖X‖:ℂ)^2 = _
    push_cast
    ring
  have hp (m : ℕ) : f ((m:ℤ)+1) = ((1-1/W:ℝ):ℂ)^m * (((1-1/W)*(2*L):ℝ):ℂ) := by
    rw [show (m:ℤ)+1 = ((m+1:ℕ):ℤ) by push_cast;rfl]
    unfold f
    rw [h,pow_succ,Complex.ofReal_mul,←h₀]
    ring
  have hm (m : ℕ) : f (-((m:ℤ)+1)) = ((1-1/W:ℝ):ℂ)^m * (((1-1/W)*(2*L):ℝ):ℂ) := by
    have he : f (-((m:ℤ)+1)) = conj (f ((m:ℤ)+1)) := by
      unfold f
      rw [map_mul,map_inv₀,Complex.conj_ofReal,inner_conj_symm,Kpz.Fibre.inner_Sh_left]
    rw [he,hp,map_mul,map_pow,Complex.conj_ofReal,Complex.conj_ofReal]
  have hs := charge_fibre_pair hχ hx (two_tails hw hp hm k)
  have hzero : f 0 = ((2*L:ℝ):ℂ) := by unfold f;rw [Sh_zero,h₀]
  rw [hzero,←Complex.ofReal_add,← Complex.ofReal_mul] at hs
  have hre := (norm_sq_eq_re_inner (𝕜 := ℂ) x).trans (congrArg Complex.re hs)
  rw [Complex.ofReal_re] at hre
  rw [hre,rowKernel]
  have hW := zero_lt_one.trans_le hw
  have hW₁ : 0 ≤ W-1 := by linarith
  have hv : 0 < 1+W*(W-1)*Dk k^2 := by positivity
  field_simp
  ring

lemma diff_predict (hh : qᴴ = q) (ht : trace q = 0) (u : ℝ) (m : ℕ) :
    let X := cut R S hS ha₁ ha q (-u) - cut R S hS ha₁ ha q u
    ⟪X,Sh (m:ℤ) X⟫_ℂ = ((1-1/rowDenom a s u:ℝ):ℂ)^m * ⟪X,X⟫_ℂ := by
  intro X
  have hx : X ∈ HL (Set.Iic 0) :=
    Submodule.sub_mem _ (Cut.Innovation.left R S hS ha₁ ha q (-u))
      (Cut.Innovation.left R S hS ha₁ ha q u)
  have h (v : ℝ) : ⟪X,Sh (m:ℤ) (cut R S hS ha₁ ha q v)⟫_ℂ =
      ((1-1/rowDenom a s v:ℝ):ℂ)^m * ⟪X,cut R S hS ha₁ ha q v⟫_ℂ := by
    rw [inner_Sh]
    exact inner_shift_power (row_charge R hS ha₁ ha hh ht v) hx _
  change ⟪X,Sh _ (_ - _)⟫_ℂ = _ * ⟪X,_ - _⟫_ℂ
  rw [map_sub,inner_sub_right,h,h,rowDenom_neg,inner_sub_right,mul_sub]

theorem mixed_site_gram (hs : 1 ≤ s) (hh : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0)
    (u k : ℝ) :
    let T := fun v => (R.realGate S hS ha.le ha₁ v).Tf k
    let W := rowDenom a s u
    let L := rowLoss R hS ha₁ ha q (-u) u
    (⟪T (-u) (ek q k),T u (ek q k)⟫_ℂ).re =
      1-Dk k^2*L*(2*W-1)/(1+W*(W-1)*Dk k^2) := by
  intro T W L
  have he (v : ℝ) : ‖T v (ek q k)‖ = 1 := by
    have hu := (R.realGate_localization S hS ha.le ha₁ hs v).fibre k
    rw [Unitary.mem_iff,ContinuousLinearMap.star_eq_adjoint] at hu
    exact ((ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mpr hu.1 _).trans
      (norm_ek hh h₀ ht k)
  have h := charge_transform (L := L) (chi_pos hh h₀) (rowDenom_ge ha₁ hs u) rfl
    (diff_predict R hS ha₁ ha hh ht u) (diff_fibre R hS ha₁ ha hh ht (-u) u k)
  rw [norm_sub_sq (𝕜 := ℂ),he,he,RCLike.re_to_complex] at h
  change (1:ℝ)^2 - 2*(⟪T (-u) (ek q k),T u (ek q k)⟫_ℂ).re + 1^2 =
    Dk k^2*2*L*(2*W-1)/(1+W*(W-1)*Dk k^2) at h
  linear_combination -h / 2

end Kpz.Profile.Optical
