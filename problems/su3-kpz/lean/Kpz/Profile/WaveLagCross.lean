import Kpz.Profile.WaveLagChannel
import Kpz.Profile.ScatterAnalyticCut
import Kpz.Rows.Finite.Commute

/-!
# Comparing transported charges without a mixing assumption

For two unitary rows sharing a Yang–Baxter exchange, partial trace
contracts the difference of the transported charges. Only the
commutation with the spectator register is used, so this estimate
applies after the two charges evolve by different auxiliary channels.
-/

noncomputable section

open Filter Topology Matrix Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Cut

variable {α β : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype β] [DecidableEq β] [Nonempty β] {d : ℕ} [NeZero d]

variable {G : Gate α d} {Q : Matrix α α ℂ} {x : Hs d}


open Scatter Kpz.LaxFamily

omit [Nonempty α] in
lemma crossed_difference {U V W A B : Matrix α α ℂ} (hu : Uᴴ * U = 1)
    (hv : Vᴴ * V = 1) (he : W * (U * V) = (V * U) * W)
    (hva : Commute V A) (hub : Commute U B) :
    Wᴴ * (Uᴴ * A * U) * W - Vᴴ * B * V =
      (U*V)ᴴ * (Wᴴ * A * W - B) * (U*V) := by
  have ha : Vᴴ * A * V = A := by
    rw [Matrix.mul_assoc,← hva.eq,← Matrix.mul_assoc,hv,Matrix.one_mul]
  have hb : Uᴴ * B * U = B := by
    rw [Matrix.mul_assoc,← hub.eq,← Matrix.mul_assoc,hu,Matrix.one_mul]
  have h (X Y Z : Matrix α α ℂ) :
      (X*Y)ᴴ * Z * (X*Y) = Yᴴ * (Xᴴ * Z * X) * Y := by
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [Matrix.mul_sub,Matrix.sub_mul,← h W (U*V),he,h (V*U) W,h V U,ha,h U V,hb]

omit [Nonempty α] [Nonempty β] in
lemma ptrA_conjugate {W : Matrix α α ℂ} (hw : Wᴴ * W = 1)
    (M : Matrix (α × β) (α × β) ℂ) :
    ptrA ((auxHom α β W)ᴴ * M * auxHom α β W) = ptrA M := by
  rw [Matrix.mul_assoc,conjTranspose_auxHom,Kpz.Rows.Finite.ptrA_aux_mul,
    Matrix.mul_assoc,← map_mul,mul_eq_one_comm.mp hw,map_one,Matrix.mul_one]

lemma ptrA_extend (f : Matrix α α ℂ →ₐ[ℂ] Matrix β β ℂ)
    {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix (α × ι) (α × ι) ℂ) :
    ptrA (extend ι f M) = ptrA M := by
  ext i j
  exact trace_representation f (blkM M i j)

omit [NeZero d] in
lemma normalizedHS_ptrA {r : ℕ}
    (A : Matrix (α × Cfg d r) (α × Cfg d r) ℂ) :
    normalizedHS (ptrA A) ≤ normalizedHS A := by
  rw [← norm_site (α := α),normalizedHS,normalizedHS,hn_siteHom]
  exact div_le_div_of_nonneg_right (hn_ptrA_le _) (Real.sqrt_nonneg _)

lemma ptrA_rowLift (f : Matrix α α ℂ →ₐ[ℂ] Matrix (α × α) (α × α) ℂ)
    (hf : ∀ A, (f A)ᴴ = f Aᴴ) (G : Gate α d) (Q : Matrix α α ℂ) (r : ℕ) :
    ptrA ((rowLift f G r)ᴴ * auxHom (α × α) (Cfg d r) (f Q) * rowLift f G r) =
      cutMat r (G.bn Q 0) := by
  rw [cutMat_bn_any,← ptrA_extend f,map_mul,map_mul,extend_auxHom,rowLift,extend_adj _ hf]

omit [Nonempty α] [NeZero d] in
lemma rowLift_unitary (f : Matrix α α ℂ →ₐ[ℂ] Matrix (α × α) (α × α) ℂ)
    (hf : ∀ A, (f A)ᴴ = f Aᴴ) (G : Gate α d) (r : ℕ) :
    (rowLift f G r)ᴴ * rowLift f G r = 1 := by
  rw [rowLift,extend_adj _ hf,← map_mul,G.Ug_unitary.1,map_one]

def discrepancy (W Q P : Matrix α α ℂ) := Wᴴ * Q * W - P

variable {H : Gate α d} {W : Matrix (α × α) (α × α) ℂ}

def LocalExchange (G H : Gate α d) (W : Matrix (α × α) (α × α) ℂ) : Prop :=
  let D := auxHom (α × α) (Fin d) W
  let A := extend (Fin d) (auxHom α α) G.R
  let B := extend (Fin d) (siteHom α α) H.R
  D * (A * B) = (B * A) * D

lemma crossed_cut_finite (hw : Wᴴ * W = 1) (h : LocalExchange G H W)
    (Q P : Matrix α α ℂ) (r : ℕ) :
    let M := rowLift (auxHom α α) G r * rowLift (siteHom α α) H r
    let X := discrepancy W (auxHom α α Q) (siteHom α α P)
    cutMat r (G.bn Q 0 - H.bn P 0) = ptrA (Mᴴ * auxHom (α × α) (Cfg d r) X * M) := by
  have hu := rowLift_unitary (auxHom α α) conjTranspose_auxHom G r
  have hv := rowLift_unitary (siteHom α α) conjTranspose_siteHom H r
  have hva := rowLift_commutes (siteHom α α) (auxHom α α)
    (fun A B => (aux_site_comm B A).symm) H Q r
  have hub := rowLift_commutes (auxHom α α) (siteHom α α) (fun A B => aux_site_comm A B) G P r
  have he := crossed_difference hu hv (rowLift_exchange G H W h r) hva hub
  intro M X
  unfold X discrepancy M
  rw [map_sub,map_mul,map_mul,← conjTranspose_auxHom,← he,
    Kpz.Rows.Finite.ptrA_sub',ptrA_conjugate hw,
    ptrA_rowLift _ conjTranspose_auxHom,ptrA_rowLift _ conjTranspose_siteHom,cutMat,toMat_sub]
  rfl

theorem norm_cut_difference (hw : Wᴴ * W = 1) (h : LocalExchange G H W)
    (Q P : Matrix α α ℂ) :
    ‖G.bn Q 0 - H.bn P 0‖ ≤ normalizedHS (discrepancy W (auxHom α α Q) (siteHom α α P)) := by
  have hz : G.bn Q 0 - H.bn P 0 ∈ HL (Set.Iic 0) :=
    Submodule.sub_mem _ (G.bn_mem 0) (H.bn_mem 0)
  refine le_of_tendsto (tendsto_EL hz).norm (.of_forall fun r => ?_)
  have he := crossed_cut_finite hw h Q P r
  have hu := rowLift_unitary (auxHom α α) conjTranspose_auxHom G r
  have hv := rowLift_unitary (siteHom α α) conjTranspose_siteHom H r
  let U := rowLift (auxHom α α) G r
  let V := rowLift (siteHom α α) H r
  have hm : (U*V) * (U*V)ᴴ = 1 := by
    apply mul_eq_one_comm.mp
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,hu,Matrix.one_mul,hv]
  have hn : ‖EL (Iv (1-(r:ℤ)) r) (G.bn Q 0 - H.bn P 0)‖ =
      normalizedHS (cutMat r (G.bn Q 0 - H.bn P 0)) := by
    rw [cutMat,normalizedHS_eq_nrmA,← norm_emb (1-(r:ℤ)),emb_toMat]
  rw [hn,he]
  refine (normalizedHS_ptrA _).trans_eq ?_
  rw [normalizedHS_conj hm,norm_auxiliary]

end Kpz.Profile.Cut
