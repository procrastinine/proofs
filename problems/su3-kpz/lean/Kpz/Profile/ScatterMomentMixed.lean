import Kpz.Profile.WaveLagGram
import Kpz.Profile.ScatterLocalCrossing
import Kpz.Profile.LimitCollapse

/-!
# Pairing a transformed local observable with a cut

The exchange relation moves the auxiliary unitary to the end of
the second row. The result is a single cut with a conjugated charge
on the enlarged register. The formula applies to every physical
observable supported to the left of the common cut.
-/

noncomputable section
open Matrix Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate Kpz.Setting
open Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Cut
open Scatter

variable {α β : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] {d : ℕ} [NeZero d]

lemma crossed_site_trace {U V W A B : Matrix α α ℂ} (hu : Uᴴ*U = 1) (hw : Wᴴ*W = 1)
    (he : W*(U*V) = (V*U)*W) (hb : Commute U B) :
    tauA ((Wᴴ * (Uᴴ*A*U) * W)ᴴ * (Vᴴ*B*V)) =
      tauA (Aᴴ * (Vᴴ * (W*B*Wᴴ) * V)) := by
  have h (X Y Z : Matrix α α ℂ) :
      (X*Y)ᴴ * Z * (X*Y) = Yᴴ * (Xᴴ * Z * X) * Y := by
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hx : (U*W)ᴴ * (U*W) = 1 := by rw [conjTranspose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc Uᴴ,hu,Matrix.one_mul,hw]
  have hy : (U*W)ᴴ * (Vᴴ * (W*B*Wᴴ) * V) * (U*W) = Vᴴ*B*V := by
    rw [← h,← Matrix.mul_assoc V,← he,h]
    have hz : Wᴴ*(W*B*Wᴴ)*W = B := by
      rw [←Matrix.mul_assoc,←Matrix.mul_assoc,hw,Matrix.one_mul,Matrix.mul_assoc,hw,Matrix.mul_one]
    rw [hz,h,Matrix.mul_assoc Uᴴ,← hb.eq,← Matrix.mul_assoc Uᴴ,hu,Matrix.one_mul]
  rw [← h,← hy,conjugate_pair hx]

variable [Nonempty α]

omit [Nonempty α] in
lemma tau_project_ptrA (B : Matrix β β ℂ) (X : Matrix (α × β) (α × β) ℂ) :
    tauA ((siteHom α β B)ᴴ*X) = tauA (Bᴴ*ptrA X) := by
  rw [tauA,tauA,conjTranspose_siteHom,Kpz.Rows.Finite.trace_mul_ptrA,
    Fintype.card_prod,Nat.cast_mul,mul_inv]
  ring

lemma trace_cut_pair (G : Gate α d) (P : Matrix α α ℂ) (v : Hs d) (n : ℕ) :
    tauA ((project α n v)ᴴ * (G.Ugᴴ * auxHom α (Cfg d n) P * G.Ug)) =
      ⟪EL (Iv (1-(n:ℤ)) n) v, EL (Iv (1-(n:ℤ)) n) (G.bn P 0)⟫_ℂ := by
  rw [← project_pair (α := α),project,project,tau_project_ptrA,
    conjTranspose_siteHom,←map_mul,trace_site,cutMat_bn_any]

variable {G H : Gate α d} {Q P : Matrix α α ℂ}
  {q : Matrix (Fin d) (Fin d) ℂ} {W : Matrix (α × α) (α × α) ℂ}

/-- The transformed cut with both auxiliary spaces present. -/
def mixedCut (H : Gate α d) (P : Matrix α α ℂ) (W : Matrix (α × α) (α × α) ℂ) :=
  (lastGate H).bn (W*siteHom α α P*Wᴴ) 0

theorem site_cut_pair
    (hG : Boundary q G.Trow (G.bn Q 0) (auxHom α α Q) (rowLift (auxHom α α) G))
    (hH : Boundary q H.Trow (H.bn P 0) (siteHom α α P) (rowLift (siteHom α α) H))
    (hw : Wᴴ * W = 1) (he : LocalExchange G H W) {v : Hs d} (hv : v ∈ HL (Set.Iic 0)) :
    ⟪G.Trow v,H.bn P 0⟫_ℂ = ⟪v,mixedCut H P W⟫_ℂ := by
  have h := ((hG.site v hv).auxiliary_conjugation hw).pair_limit hH.charge
  have hp : mixedCut H P W ∈ HL (Set.Iic 0) := Gate.bn_mem _ _
  apply tendsto_nhds_unique h
  refine ((tendsto_EL hv).inner (tendsto_EL hp)).congr fun n => ?_
  have hb := rowLift_commutes (auxHom α α) (siteHom α α)
    (fun A B => aux_site_comm A B) G P n
  have hW : (auxHom (α × α) (Cfg d n) W)ᴴ * auxHom (α × α) (Cfg d n) W = 1 := by
    rw [conjTranspose_auxHom,←map_mul,hw,map_one]
  rw [mixedCut,← trace_cut_pair,lastGate,spectatorGate_Ug,
    crossed_site_trace (hG.unit n) hW (rowLift_exchange G H W he n) hb,
    map_mul,map_mul,←conjTranspose_auxHom]
  rfl

end Kpz.Profile.Cut
