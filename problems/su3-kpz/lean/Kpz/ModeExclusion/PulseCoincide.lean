import Kpz.ModeExclusion.PulseFeed
import Kpz.ThermalCurrent.VertexSpectator

/-!
# Coincident register observations

The zero-delay product is a single observation of the stacked gate.
Consequently its prediction is governed by the same transfer operator as
the exact scalar cut.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Rows Kpz.Setting Kpz.Lax Kpz.ThermalState
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Braid Kpz.Profile.Cut
open scoped Matrix.Norms.L2Operator InnerProductSpace
namespace Kpz.ModeExclusion.Quantum
variable {d L m : ℕ} [NeZero d] {x y z : Hs d} {K : ℝ}
open Kpz.CurrentBound Kpz.Rows.Gate Kpz.Rows.Finite Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalCurrent (norm_spin norm_register)
open Kpz.ThermalTransport (sweep_norm sweep_op)
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (G : Gate ι d)
open Kpz.Profile.Cut.Contact
open scoped Kronecker
variable {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
  (H : Gate κ d) (Q : Mat ι) (P : Mat κ)

lemma stacked_cut (n : ℕ) :
    cutMat n ((directed G H).bn (auxHom ι κ Q * siteHom ι κ P) 0) =
      H.Tb P (cutMat n (G.bn Q 0)) := by
  rw [cutMat_bn_any,cutMat_bn_any,←trace_cut H,directed_interval,conjTranspose_mul,
    aux_site_comm,map_mul,map_mul,map_mul,eA2_aux,←eA2_conjTranspose,eB2_aux]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (eA2 κ G.Ugᴴ) (auxHom _ _ (siteHom _ _ _)),
    (Kpz.ThermalCurrent.commute_eA2 G.Ugᴴ P).eq]
  simp only [Matrix.mul_assoc]

theorem feed_zero (hu : Regular H.Trow) :
    feed H P (G.bn Q 0) = (directed G H).bn (auxHom ι κ Q * siteHom ι κ P) 0 := by
  apply tendsto_nhds_unique (feed_limit H P (Past.cut G Q) hu)
  apply (tendsto_EL ((directed G H).bn_mem _)).congr
  intro n
  rw [fedAt,←stacked_cut,cutMat,emb_toMat]

lemma delayed_pair (hu : Regular H.Trow) (j : ℕ) :
    observe d (feed H P (G.bn Q (-(j:ℤ)))) =
      pair d (H.bn P 0) (H.Trow (G.bn Q (-(j:ℤ)))) := observe_feed _ _ (Past.delay G Q j) hu

lemma delayed_change (hu : Regular H.Trow) (j : ℕ) :
    ‖feed H P (G.bn Q (-(j:ℤ))) - (directed G H).bn (auxHom ι κ Q * siteHom ι κ P) 0‖ ≤
      normalizedHS P * ‖G.bn Q (-(j:ℤ)) - G.bn Q 0‖ := by
  rw [←feed_zero G H Q P hu]
  exact feed_difference H P (Past.delay G Q j) (Past.cut G Q) hu

end Kpz.ModeExclusion.Quantum
