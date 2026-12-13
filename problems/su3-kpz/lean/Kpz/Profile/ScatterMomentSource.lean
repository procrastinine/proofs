import Kpz.Profile.ScatterMomentMixed
import Kpz.LaxFamily.SectorChain

/-!
# Moving a cut pairing to the auxiliary register

A local current paired with a cut can be evaluated in the opposite
order. First conjugate the local current by the finite row and trace
out the physical sites. Tensoring in a spectator register commutes
with this operation.
-/

noncomputable section
open Matrix Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.LaxFamily
open scoped Kronecker InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Cut
open Scatter

variable {α β ι : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
  {d : ℕ} [NeZero d] {n : ℕ}

lemma trR_blocks (X : Matrix (α × ι) (α × ι) ℂ) :
    trR X = ((Fintype.card ι : ℂ)⁻¹) • ∑ i, blkM X i i := by
  ext i j
  rw [trR_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply]
  rfl

lemma trR_extend (f : Matrix α α ℂ →ₐ[ℂ] Matrix β β ℂ) (X : Matrix (α × ι) (α × ι) ℂ) :
    trR (extend ι f X) = f (trR X) := by
  have he (i : ι) : blkM (extend ι f X) i i = f (blkM X i i) := rfl
  rw [trR_blocks,trR_blocks,map_smul,map_sum]
  simp only [he]

def source (G : Gate α d) (J : Matrix (Cfg d n) (Cfg d n) ℂ) :=
  trR (G.Ug * siteHom α (Cfg d n) J * G.Ugᴴ)

variable [Nonempty α]

lemma source_spectator [Nonempty β] (G : Gate α d)
    (f : Matrix α α ℂ →ₐ[ℂ] Matrix β β ℂ) (hf : ∀ A, (f A)ᴴ = f Aᴴ)
    (J : Matrix (Cfg d n) (Cfg d n) ℂ) :
    source (spectatorGate f hf G) J = f (source G J) := by
  rw [source,source,spectatorGate_Ug,extend_adj _ hf,←extend_siteHom f,←map_mul,←map_mul,trR_extend]

lemma trace_source (G : Gate α d) (P : Matrix α α ℂ)
    (J : Matrix (Cfg d n) (Cfg d n) ℂ) :
    tauA (J * G.Tb P 1) = tauA (P * source G J) := by
  have hc : (Fintype.card (Cfg d n) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [tauA,tauA,Tb,map_one,Matrix.mul_one,Kpz.Rows.Finite.trace_mul_ptrA,source,
    ← Matrix.mul_assoc,←Matrix.mul_assoc,Matrix.trace_mul_comm,←Matrix.mul_assoc,
    Matrix.trace_mul_comm _ (auxHom _ _ P)]
  rw [auxHom_apply,←Matrix.mul_assoc G.Ug,trace_kron_mul]
  field_simp

lemma source_characterization (G : Gate α d) {J : Matrix (Cfg d n) (Cfg d n) ℂ}
    {Y : Matrix α α ℂ} (h : ∀ P, tauA (J * G.Tb P 1) = tauA (P * Y)) : source G J = Y := by
  ext i j
  have he := h (Matrix.single j i 1)
  rw [trace_source,tauA,tauA,Matrix.trace_single_mul,Matrix.trace_single_mul,one_smul,one_smul] at he
  exact mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) he

lemma edge_pair (G : Gate α d) (P : Matrix α α ℂ)
    (J : Matrix (Cfg d 2) (Cfg d 2) ℂ) :
    ⟪emb (-1) 2 J,G.bn P 0⟫_ℂ = tauA (P*source G Jᴴ) := by
  have he := cutMat_bn_any G P 2
  have hm : toMat (-1) 2 (G.bn P 0) = G.Tb P 1 := by
    rw [Tb,map_one,Matrix.mul_one]
    unfold cutMat at he
    norm_num at he
    exact he
  rw [inner_emb_left,hm,inner_emb,←trace_source,tauA]
  simp only [Cfg,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]

lemma mixed_edge_pair {G H : Gate α d} {Q P : Matrix α α ℂ}
    {q : Matrix (Fin d) (Fin d) ℂ} {W : Matrix (α × α) (α × α) ℂ}
    (hG : Boundary q G.Trow (G.bn Q 0) (auxHom α α Q) (rowLift (auxHom α α) G))
    (hH : Boundary q H.Trow (H.bn P 0) (siteHom α α P) (rowLift (siteHom α α) H))
    (hw : Wᴴ * W = 1) (he : LocalExchange G H W)
    (J : Matrix (Cfg d 2) (Cfg d 2) ℂ) :
    ⟪G.Trow (emb (-1) 2 J),H.bn P 0⟫_ℂ =
      tauA (W * siteHom α α P * Wᴴ * siteHom α α (source H Jᴴ)) := by
  have hv : emb (-1) 2 J ∈ HL (Set.Iic 0) := by
    simpa using emb_mem_Iic (-1) 2 J
  rw [site_cut_pair hG hH hw he hv,mixedCut,edge_pair,lastGate,source_spectator]

end Kpz.Profile.Cut
