import Kpz.Profile.WaveContactTensor
import Kpz.Profile.WaveCutExact
import Kpz.Profile.WaveInnovationKernel

/-!
# Distances between real cut charges

A common register represents the two rows even when their widths
differ. Charge absorption identifies the mixed finite trace with
their scalar product, so the auxiliary discrepancy gives the exact
distance between the two transported charges.
-/

noncomputable section

open Matrix Kpz.CurrentBound Kpz.Lax Kpz.Rows.Gate
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.Cut.Contact


open Scatter RectangleModule

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ] {d : ℕ} [NeZero d]
    {a s t : ℕ} {q : Matrix (Fin d) (Fin d) ℂ}


open Kpz.LaxFamily Kpz.Rows Kpz.Setting
open scoped InnerProductSpace

variable {n : ℕ} (L : Kpz.LaxFamily.Setting n d) (hL : IsDefiningSU L)
    {u v : ℝ} (R : RectangleModule ι d a s) (S : RectangleModule κ d a t)
    (ha₀ : 1 ≤ a) (ha : a < d)


include ha₀ ha in
lemma cut_norm (hh : q.IsHermitian) (ht : trace q = 0) (u : ℝ) :
    ‖Innovation.cut R L hL ha₀ ha q u‖ = normalizedHS (R.action q) := by
  have h := (rectangle_boundary L hL R ha.le ha₀ u hh ht
    (auxHom ι ι) conjTranspose_auxHom).self
  rw [← map_mul,trace_auxiliary] at h
  apply (sq_eq_sq₀ (norm_nonneg _) (normalizedHS_nonneg _)).mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),Innovation.cut,h,normalizedHS_sq,
    R.action_herm hh,RCLike.re_to_complex]

include ha₀ ha in
lemma cut_variance (hh : q.IsHermitian) (ht : trace q = 0) (hs : 1 ≤ s) (u : ℝ) :
    ‖Innovation.cut R L hL ha₀ ha q u‖^2 ≤
      (2 * |(trace (q*q)).re|) * (u^2+halfWidth a s^2) := by
  rw [cut_norm L hL R ha₀ ha hh ht,normalizedHS_sq,R.action_herm hh]
  change (ntr (R.action q * R.action q)).re ≤ _
  rw [R.ntr_action ha.le L.two_le ht,Complex.re_ofReal_mul]
  have h := traceFactor_nonneg L.two_le ha.le s
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have he : traceFactor d a s ≤ 2 * (u^2 + halfWidth a s^2) := by
    refine (traceFactor_le L.two_le ha.le le_rfl hs').trans ?_
    unfold halfWidth
    nlinarith [sq_nonneg u,sq_nonneg (a:ℝ),show (0:ℝ) ≤ s*a by positivity]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) h).trans
    ((mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans_eq (by ring))

omit [Nonempty κ] in
include ha₀ ha in
lemma extend_real (f : Matrix ι ι ℂ →ₐ[ℂ] Matrix κ κ ℂ) (u : ℝ) :
    extend (Fin d) f (R.realGate L hL ha.le ha₀ u).R =
      ((Real.sqrt (u^2+halfWidth a s^2))⁻¹ : ℂ) • factor (flatten (f.mapMatrix R.centered)) u 0 := by
  rw [R.realGate_R,R.rof,map_smul,extend_flatten,← factor_flatten]
  simp only [spectralFactor,map_add,map_smul,map_one]

lemma mixed_exchange {U : unitaryGroup (ι × κ) ℂ}
    (he : (R.evaluation ha.le).Exchanges (S.evaluation ha.le) u v U) :
    let D := auxHom (ι × κ) (Fin d) U.val
    let A := extend (Fin d) (auxHom ι κ) (R.realGate L hL ha.le ha₀ u).R
    let B := extend (Fin d) (siteHom ι κ) (S.realGate L hL ha.le ha₀ v).R
    D * (A * B) = (B * A) * D := by
  dsimp only
  rw [extend_real L hL R ha₀ ha,extend_real L hL S ha₀ ha,smul_mul_smul_comm,smul_mul_smul_comm,
    Matrix.mul_smul,Matrix.smul_mul,mul_comm]
  exact congrArg (fun X => _ • X) (exchange_flatten he.2 0)

theorem cut_exact (hh : q.IsHermitian) (ht : trace q = 0) {U : unitaryGroup (ι × κ) ℂ}
    (he : (R.evaluation ha.le).Exchanges (S.evaluation ha.le) u v U) :
    ‖Innovation.cut R L hL ha₀ ha q u - Innovation.cut S L hL ha₀ ha q v‖ =
      normalizedHS (U.valᴴ * auxHom ι κ (R.action q) * U.val - siteHom ι κ (S.action q)) := by
  have hu : U.valᴴ * U.val = 1 := UnitaryGroup.star_mul_self U
  have hU := rectangle_boundary L hL R ha.le ha₀ u hh ht (auxHom ι κ) conjTranspose_auxHom
  have hV := rectangle_boundary L hL S ha.le ha₀ v hh ht (siteHom ι κ) conjTranspose_siteHom
  have h := hU.mixed hV hu
    (rowLift_commutes (auxHom ι κ) (siteHom ι κ) (fun A B => aux_site_comm A B) _ _)
    (rowLift_commutes (siteHom ι κ) (auxHom ι κ) (fun A B => (aux_site_comm B A).symm) _ _)
    (rowLift_exchange _ _ _ (mixed_exchange L hL R S ha₀ ha he))
  exact norm_cut_of_overlap hu (R.action_herm hh) (cut_norm L hL R ha₀ ha hh ht u)
    (cut_norm L hL S ha₀ ha hh ht v) h

end Kpz.Profile.Cut.Contact
