import Kpz.Profile.WaveLagResidual
import Kpz.Profile.WaveLagCross

/-!
# A mixed trace identity for two isometric charge vectors

When each row preserves the norm of the site charge and its averaged
channel relaxes the auxiliary charge, the transported vectors retain
their full norms. A single local interchange then evaluates their
overlap exactly, even if the rows act only by contractions elsewhere.
-/

noncomputable section

open Filter Topology Matrix Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Cut

variable {α β : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype β] [DecidableEq β] [Nonempty β] {d : ℕ} [NeZero d]

variable {G : Gate α d} {Q : Matrix α α ℂ} {x : Hs d}


open Scatter

lemma charge_approaches_of_norm (h : ‖G.bn Q 0‖ = normalizedHS Q) :
    Approaches (fun n => G.Ugᴴ * auxHom α (Cfg d n) Q * G.Ug) (G.bn Q 0) := by
  refine ⟨G.bn_mem _,?_⟩
  have hl := ((tendsto_EL (G.bn_mem (Q := Q) 0)).norm.pow 2)
  have ht := (hl.const_sub (normalizedHS Q ^ 2)).sqrt
  rw [h,sub_self,Real.sqrt_zero] at ht
  refine ht.congr fun n => ?_
  have hu := G.Ug_unitary (r := n)
  let X := G.Ugᴴ * auxHom α (Cfg d n) Q * G.Ug
  have he : normalizedHS X = normalizedHS Q := by
    unfold X
    rw [normalizedHS_conj hu.2,norm_auxiliary]
  have hx : normalizedHS X ^ 2 =
      normalizedHS (X - project α n (G.bn Q 0)) ^ 2 +
      normalizedHS (project α n (G.bn Q 0)) ^ 2 := by
    rw [project,cutMat_bn_any]
    simp only [normalizedHS,div_pow,hn_sq_pyth X,add_div]
    rfl
  rw [he,norm_project] at hx
  rw [hx,add_sub_cancel_right,Real.sqrt_sq (normalizedHS_nonneg _)]

variable {H : Gate α d} {P : Matrix α α ℂ} {W : Matrix (α × α) (α × α) ℂ}

set_option maxHeartbeats 800000 in
theorem cut_pair_of_norm (hw : Wᴴ * W = 1) (hc : LocalExchange G H W)
    (hh : Qᴴ = Q) (hQ : ‖G.bn Q 0‖ = normalizedHS Q) (hP : ‖H.bn P 0‖ = normalizedHS P) :
    ⟪G.bn Q 0,H.bn P 0⟫_ℂ =
      tauA (Wᴴ * auxHom α α Q * W * siteHom α α P) := by
  have h := (charge_approaches_of_norm hQ).extend (auxHom α α) conjTranspose_auxHom
  have h' := (charge_approaches_of_norm hP).extend (siteHom α α) conjTranspose_siteHom
  simp only [map_mul,extend_auxHom,← extend_adj _ conjTranspose_auxHom] at h
  simp only [map_mul,extend_auxHom,← extend_adj _ conjTranspose_siteHom] at h'
  apply tendsto_nhds_unique ((h.auxiliary_conjugation hw).pair_limit h')
  refine tendsto_const_nhds.congr fun r => ?_
  have hu := rowLift_unitary (auxHom α α) conjTranspose_auxHom G r
  have hv := rowLift_unitary (siteHom α α) conjTranspose_siteHom H r
  have hva := rowLift_commutes (siteHom α α) (auxHom α α)
    (fun A B => (aux_site_comm B A).symm) H Q r
  have hub := rowLift_commutes (auxHom α α) (siteHom α α)
    (fun A B => aux_site_comm A B) G P r
  have ha : (auxHom (α × α) (Cfg d r) (auxHom α α Q))ᴴ =
      auxHom (α × α) (Cfg d r) (auxHom α α Q) := by
    rw [conjTranspose_auxHom,conjTranspose_auxHom,hh]
  have he := crossed_trace hu hv (rowLift_exchange G H W hc r) ha hva hub
  conv_rhs at he => rw [conjTranspose_auxHom,← map_mul,← map_mul,← map_mul,trace_auxiliary]
  exact he.symm

end Kpz.Profile.Cut
