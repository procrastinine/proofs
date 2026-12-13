import Kpz.Profile.WaveLagChannel
import Kpz.Profile.ScatterChargeKernel

/-!
# Recovering an auxiliary charge from a single isometric vector

A row can act isometrically on a site charge without being known to
act isometrically on every tracial vector. Orthogonality to the cut
then follows by projecting onto finite intervals. Conservation turns
this into an identity for the loss of norm under projection.
-/

noncomputable section

open Filter Topology Matrix Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Cut

variable {α β : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype β] [DecidableEq β] [Nonempty β] {d : ℕ} [NeZero d]

variable {G : Gate α d} {Q : Matrix α α ℂ} {x : Hs d}


open Scatter

variable {P : Matrix α α ℂ} {q : Matrix (Fin d) (Fin d) ℂ}

lemma projected_bn (G : Gate α d) (x : Hs d) (P : Matrix α α ℂ) (r : ℕ) :
    tauA ((project α r x)ᴴ * (G.Ugᴴ * auxHom α (Cfg d r) P * G.Ug)) =
      ⟪EL (Iv (1-r) r) x,EL (Iv (1-r) r) (G.bn P 0)⟫_ℂ := by
  rw [← project_pair (α := α),project,project,cutMat_bn_any,conjTranspose_siteHom,
    ← map_mul,trace_site,tauA,tauA,Kpz.Rows.Finite.trace_mul_ptrA,
    Fintype.card_prod,Nat.cast_mul,mul_inv]
  ring

theorem inner_row_bn_zero (hx : x ∈ HL (Set.Iic 0)) (hi : ‖G.Trow x‖ = ‖x‖)
    (hP : tauA P = 0) : ⟪G.Trow x,G.bn P 0⟫_ℂ = 0 := by
  have ha : Approaches (fun n => G.Ugᴴ * project α n x * G.Ug) (G.Trow x) := by
    refine ⟨G.Trow_mem_Iic hx,?_⟩
    have h := (((tendsto_EL hx).norm.pow 2).sub
      ((tendsto_EL (G.Trow_mem_Iic hx)).norm.pow 2)).sqrt
    rw [hi,sub_self,Real.sqrt_zero] at h
    exact h.congr fun n => by
      rw [← projection_gap G hx n,Real.sqrt_sq (normalizedHS_nonneg _)]
  apply norm_eq_zero.mp
  apply tendsto_nhds_unique ((tendsto_EL ha.support).inner
    (tendsto_EL (G.bn_mem (Q := P) 0))).norm
  have h := ha.estimate.mul_const (normalizedHS P)
  rw [zero_mul] at h
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ h
  intro r
  have hu := G.Ug_unitary (r := r)
  let U := G.Ug (r := r)
  let X := Uᴴ * project α r x * U
  let Y := Uᴴ * auxHom α (Cfg d r) P * U
  have he : tauA (Xᴴ * Y) = 0 := by
    rw [show tauA (Xᴴ * Y) = _ from conjugate_pair hu.1 _ _,project,conjTranspose_siteHom,
      ← trace_partial,ptrS_site_aux,tauA_smul,hP,mul_zero]
  rw [← projected_bn]
  have hn : normalizedHS Y = normalizedHS P := by
    unfold Y
    rw [normalizedHS_conj hu.2,norm_auxiliary]
  have h' := norm_tauA_mul_le ((X - project α r (G.Trow x))ᴴ) Y
  rw [hn,conjTranspose_sub,Matrix.sub_mul,tauA_sub,he,zero_sub,norm_neg] at h'
  have ha' (A : Matrix (α × Cfg d r) (α × Cfg d r) ℂ) :
      normalizedHS Aᴴ = normalizedHS A := by rw [normalizedHS,normalizedHS,hn_adjoint]
  rw [← conjTranspose_sub,ha'] at h'
  exact h'

lemma charge_channel (hc : Commute G.R (auxHom α (Fin d) Q + siteHom α (Fin d) q))
    (hh : qᴴ = q) (ht : trace q = 0) (P : Matrix α α ℂ) :
    ⟪qv q 0,G.bn P 0⟫_ℂ = tauA (Q * P) - tauA (Q * G.Phi P 1 1) := by
  let A := auxHom α (Fin d) Q
  let B := siteHom α (Fin d) q
  let Y := auxHom α (Fin d) P
  let Z := G.Rᴴ * Y * G.R
  have hs : tauA ((A+B) * Z) = tauA ((A+B) * Y) := by
    have hu : G.Rᴴ * (A+B) * G.R = A+B := by
      rw [Matrix.mul_assoc,← hc.eq,← Matrix.mul_assoc,G.unit_left,Matrix.one_mul]
    exact (show tauA ((A+B) * Z) = tauA (G.Rᴴ * ((A+B) * Y) * G.R) by
      have : (A+B) * Z = G.Rᴴ * ((A+B) * Y) * G.R := by
        conv_lhs => lhs; rw [← hu]
        unfold Z
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc G.R,G.unit_right,Matrix.one_mul]
      rw [this]).trans (trace_conjugate G.unit_left _)
  have ha : tauA (A * Z) = tauA (Q * G.Phi P 1 1) := by
    rw [← trace_partial,partial_aux_mul,Kpz.Rows.Gate.Phi,map_one,Matrix.one_mul,Matrix.mul_one]
  have hb : tauA (B * Y) = 0 := by
    rw [← trace_partial,ptrS_site_aux,ht,mul_zero,zero_smul,tauA,trace_zero,mul_zero]
  have hy : tauA (A * Y) = tauA (Q * P) := by
    rw [show A * Y = auxHom α (Fin d) (Q * P) by rw [map_mul],trace_auxiliary]
  rw [Matrix.add_mul,Matrix.add_mul,tauA_add,tauA_add,ha,hy,hb,add_zero] at hs
  have he : toMat 0 1 (G.bn P 0) = G.Tb P 1 := by
    have e := cutMat_bn_any G P 1
    rw [cutMat,Nat.cast_one,sub_self] at e
    rw [e,Tb,map_one,Matrix.mul_one]
  rw [qv,inner_emb_left,he,inner_emb,G.tauA_Phi_eq,hh,Kpz.Rows.Gate.Phi,map_one,
    Matrix.mul_one,trace_partial]
  exact eq_sub_of_add_eq (by rw [add_comm];exact hs)

def residual (G : Gate α d) (Q P : Matrix α α ℂ) : ℂ :=
  tauA (Q * P) - ⟪G.bn Q 0,G.bn P 0⟫_ℂ

lemma residual_step (hc : Commute G.R (auxHom α (Fin d) Q + siteHom α (Fin d) q))
    (hh : qᴴ = q) (ht : trace q = 0)
    (hi : ‖G.Trow (qv q 0)‖ = ‖qv q 0‖) (hP : tauA P = 0) :
    residual G Q (averageChannel G P) = residual G Q P := by
  have hx : qv q 0 ∈ HL (Set.Iic 0) :=
    HL_mono ((Iv_subset_Iic 0 1).trans (Set.Iic_subset_Iic.2 (by norm_num))) (qv_mem 0)
  have h := inner_row_bn_zero hx hi hP
  rw [G.Trow_qv_of_comm hc,zero_sub,bn_translate G Q (-1),inner_sub_left,inner_add_left,
    charge_channel hc hh ht,inner_shift_bn _ _ (G.bn_mem _)] at h
  unfold residual averageChannel
  rw [Matrix.mul_smul,Matrix.mul_add,tauA_smul,tauA_add,bn_smul,bn_add,
    inner_smul_right,inner_add_right]
  linear_combination -(1/2:ℂ) * h

lemma residual_limit (G : Gate α d) (Q : Matrix α α ℂ) {A : ℕ → Matrix α α ℂ}
    (h : Tendsto (fun l => normalizedHS (A l)) atTop (𝓝 0)) :
    Tendsto (fun l => residual G Q (A l)) atTop (𝓝 0) := by
  have h' := h.const_mul (normalizedHS Q + ‖G.bn Q 0‖)
  rw [mul_zero] at h'
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ h'
  intro l
  rw [add_mul]
  refine (norm_sub_le _ _).trans (add_le_add (norm_tauA_mul_le _ _) ?_)
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (G.norm_bn_le 0) (norm_nonneg _))

theorem norm_bn_exact (hc : Commute G.R (auxHom α (Fin d) Q + siteHom α (Fin d) q))
    (hh : qᴴ = q) (ht : trace q = 0) (hQ : Qᴴ = Q) (hT : trace Q = 0)
    (hi : ‖G.Trow (qv q 0)‖ = ‖qv q 0‖)
    (hg : Tendsto (fun l => normalizedHS ((averageChannel G)^[l] Q)) atTop (𝓝 0)) :
    ‖G.bn Q 0‖ = normalizedHS Q := by
  have hl (l : ℕ) : tauA ((averageChannel G)^[l] Q) = 0 ∧
      residual G Q ((averageChannel G)^[l] Q) = residual G Q Q := by
    induction l with
    | zero => exact ⟨by rw [Function.iterate_zero_apply,tauA,hT,mul_zero],rfl⟩
    | succ l ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨?_, (residual_step hc hh ht hi ih.1).trans ih.2⟩
      rw [averageChannel,tauA_smul,tauA_add,G.tauA_Phi_one,ih.1,add_zero,mul_zero]
  have h : residual G Q Q = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr (fun l => (hl l).2.symm)) (residual_limit G Q hg)
  apply (sq_eq_sq₀ (norm_nonneg _) (normalizedHS_nonneg _)).mp
  rw [normalizedHS_sq,hQ,sub_eq_zero.mp h]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) (G.bn Q 0)).symm

end Kpz.Profile.Cut
