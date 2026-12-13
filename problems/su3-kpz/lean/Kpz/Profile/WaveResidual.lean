import Kpz.Profile.WaveProjection

/-!
# A finite-block identity for the unexplained variance

Let the projection onto all initial one-site charges be P. On an
initial block B the compressed evolution P U(t) B is convolution by
the charge response. It is even in time. With V = U(t)B − B, expanding
the inner product of V with U(t) P V − P V therefore gives −2‖P V‖².
By the continuity equation V is a difference of two distant transfers,
so translation mixing gives the corresponding identity for a single
transfer without a boundary term.
-/

noncomputable section
open Real Matrix MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Nonlinear

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum Kpz.CurrentBound
open Kpz.Lax Kpz.LaxFamily

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ}

private lemma inner_projection (v w : Hs d) (hw : w ∈ space d) :
    ⟪v,w⟫_ℂ = ⟪projection d v,w⟫_ℂ := by
  have he := Submodule.starProjection_inner_eq_zero v w hw
  rw [inner_sub_left] at he
  exact sub_eq_zero.mp he

private lemma projection_square (t : ℝ) (B : Hs d)
    (he : projection d (U (-t) B) = projection d (U t B)) :
    let v := U t B - B
    ⟪v,U t (projection d v) - projection d v⟫_ℂ =
      -2 * ((‖projection d v‖ ^ 2 : ℝ) : ℂ) := by
  intro v
  set w := projection d v
  have hw : w ∈ space d := projection_mem _
  have h1 : ⟪v,w⟫_ℂ = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_projection _ _ hw,show projection d v = w from rfl,inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have h2 : ⟪U (-t) B - B,w⟫_ℂ = ⟪v,w⟫_ℂ := by
    rw [inner_projection _ _ hw,map_sub,he,inner_projection v _ hw]
    simp only [v,map_sub]
  have h3 : ⟪B,U t w⟫_ℂ = ⟪U (-t) B,w⟫_ℂ := by
    rw [← (swapBond d).inner_U t (U (-t) B),← (swapBond d).U_add,
      add_neg_cancel,(swapBond d).U_zero]
  have h4 : ⟪v,U t w⟫_ℂ = -⟪v,w⟫_ℂ := by
    rw [← h2,show v = U t B - B from rfl,inner_sub_left,inner_sub_left,
        (swapBond d).inner_U,h3]
    ring
  rw [inner_sub_right,h4,h1]
  ring

private lemma block_square (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0)
    (ht : trace q = 0) (t : ℝ) (L : ℕ) :
    let v := Nt q t - Sh (L : ℤ) (Nt q t)
    2 * ‖projection d v‖^2 =
      (⟪v,v - convolution d (ct q t) v⟫_ℂ).re := by
  intro v
  let B := ∑ i ∈ Finset.range L, qv q ((i : ℤ)+1)
  have hB : U t B - B = v := by
    unfold B
    rw [map_sum,← Finset.sum_sub_distrib,sum_U_qv,ShL_apply]
  have hp (u : ℝ) : projection d (U u B) = convolution d (ct q u) B := by
    unfold B
    rw [map_sum,map_sum,map_sum]
    exact Finset.sum_congr rfl fun _ _ => projection_charge hd hH h0 ht _ _
  have hstat : projection d B = B := by
    apply Submodule.starProjection_eq_self_iff.mpr
    exact Submodule.sum_mem _ fun _ _ => qv_mem_space hH ht _
  have he : projection d (U (-t) B) = projection d (U t B) := by
    rw [hp,hp,show ct q (-t) = ct q t from funext (ct_neg t)]
  have ht' : U t (projection d v) - projection d v =
      -(v - convolution d (ct q t) v) := by
    rw [← hB,map_sub (projection d),hp t,hstat,map_sub,map_sub (convolution d (ct q t)),
      convolution_commute (summable_response hH h0 ht t) (U t)
        (fun n w => (swapBond d).U_Sh t n w) B]
    abel
  have hs := projection_square t B he
  dsimp only at hs
  rw [hB,ht',inner_neg_right] at hs
  have hr := congrArg Complex.re hs
  simp only [Complex.neg_re,Complex.re_mul_ofReal,Complex.re_ofNat] at hr
  linarith

private lemma norm_difference {v : Hs d} (hv : v ∈ H0) :
    Tendsto (fun L : ℕ => ‖v - Sh (L:ℤ) v‖^2) atTop (𝓝 (2*‖v‖^2)) := by
  have hh := (Complex.continuous_re.tendsto 0).comp (tendsto_inner_Sh hv)
  have hl : Tendsto (fun L : ℕ => ‖v‖^2 - 2*(⟪v,Sh (L:ℤ) v⟫_ℂ).re + ‖v‖^2)
      atTop (𝓝 (‖v‖^2 - 2*(0:ℂ).re + ‖v‖^2)) :=
    (tendsto_const_nhds.sub (hh.const_mul 2)).add tendsto_const_nhds
  rw [show ‖v‖^2 - 2*(0:ℂ).re + ‖v‖^2 = 2*‖v‖^2 by simp;ring] at hl
  refine hl.congr fun L => ?_
  rw [norm_sub_sq (𝕜 := ℂ),LinearIsometryEquiv.norm_map]
  change _ = ‖v‖ ^ 2 - 2 * (⟪v,Sh (L:ℤ) v⟫_ℂ).re + ‖v‖ ^ 2
  rfl

private lemma mixed_difference {v w : Hs d} (hv : v ∈ H0) (hw : w ∈ H0) :
    Tendsto (fun L : ℕ =>
      (⟪v-Sh (L:ℤ) v,w-Sh (L:ℤ) w⟫_ℂ).re) atTop (𝓝 (2*(⟪v,w⟫_ℂ).re)) := by
  have hl := (((norm_difference hv).add (norm_difference hw)).sub
    (norm_difference (H0.sub_mem hv hw))).div_const 2
  have he (v w : Hs d) :
      ‖v-w‖^2 = ‖v‖^2 - 2*(⟪v,w⟫_ℂ).re + ‖w‖^2 :=
    norm_sub_sq (𝕜 := ℂ) v w
  rw [show (2*‖v‖^2 + 2*‖w‖^2 - 2*‖v-w‖^2) / 2 = 2*(⟪v,w⟫_ℂ).re by rw [he];ring] at hl
  refine hl.congr fun L => ?_
  rw [show v-w-Sh (L:ℤ) (v-w) = (v-Sh (L:ℤ) v)-(w-Sh (L:ℤ) w) by rw [map_sub];abel,
    he (v-Sh (L:ℤ) v)]
  ring

/-- The part of a transfer explained by initial linear observables
is half the drop in its covariance under convolution with the charge
response. -/
theorem projection_norm (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0)
    (ht : trace q = 0) (t : ℝ) :
    2*‖projection d (Nt q t)‖^2 =
      ‖Nt q t‖^2 - (⟪Nt q t,convolution d (ct q t) (Nt q t)⟫_ℂ).re := by
  have hv : Nt q t ∈ H0 := Nt_mem_H0 t
  have hs := summable_response hH h0 ht t
  have hp := (norm_difference (in_H0 (projection_mem (Nt q t)))).const_mul 2
  have hi := mixed_difference hv (H0.sub_mem hv (convolution_H0 hs hv))
  have he := tendsto_nhds_unique (hp.congr (f₂ := fun L : ℕ =>
      (⟪Nt q t-Sh (L:ℤ) (Nt q t), Nt q t - convolution d (ct q t) (Nt q t) -
        Sh (L:ℤ) (Nt q t - convolution d (ct q t) (Nt q t))⟫_ℂ).re) (by
    intro L
    have hb := block_square hd hH h0 ht t L
    dsimp only at hb
    rw [map_sub (projection d),projection_shift,map_sub (convolution d (ct q t)),
      convolution_shift hs] at hb
    rw [hb,map_sub,sub_sub_sub_comm])) hi
  rw [inner_sub_right,Complex.sub_re,show (⟪Nt q t,Nt q t⟫_ℂ).re =
    ‖Nt q t‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) _] at he
  linarith

/-- The variance unexplained by all initial one-site charges, expressed
as a transfer covariance. -/
theorem residual_norm (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0)
    (ht : trace q = 0) (t : ℝ) :
    2*‖Nt q t - projection d (Nt q t)‖^2 =
      ‖Nt q t‖^2 + (⟪Nt q t,convolution d (ct q t) (Nt q t)⟫_ℂ).re := by
  have he := Submodule.norm_sq_eq_add_norm_sq_starProjection (Nt q t) (space d)
  rw [Submodule.starProjection_orthogonal_val] at he
  change ‖Nt q t‖^2 = ‖projection d (Nt q t)‖^2 + ‖Nt q t - projection d (Nt q t)‖^2 at he
  linarith only [he,projection_norm hd hH h0 ht t]

end Kpz.Profile.Nonlinear
