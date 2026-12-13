import Kpz.Profile.WaveLagGram

/-!
# Exact distance from the mixed trace

When both transported charge vectors preserve their full norms,
the discrepancy of their auxiliary matrices agrees with their
distance in the tracial Hilbert space.
-/

noncomputable section

open Filter Topology Matrix Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Cut

variable {α β : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype β] [DecidableEq β] [Nonempty β] {d : ℕ} [NeZero d]

variable {G : Gate α d} {Q : Matrix α α ℂ} {x : Hs d}


open Scatter

omit [Nonempty α] [DecidableEq α] in
lemma normalizedHS_sub_rev (A B : Matrix α α ℂ) :
    normalizedHS (A-B) = normalizedHS (B-A) := by
  rw [normalizedHS,normalizedHS,hn,hn,map_sub,map_sub,norm_sub_rev]

lemma norm_cut_of_overlap {P : Matrix β β ℂ} {W : Matrix (α × β) (α × β) ℂ}
    {y : Hs d} (hw : Wᴴ * W = 1) (hh : Qᴴ = Q)
    (hQ : ‖x‖ = normalizedHS Q) (hP : ‖y‖ = normalizedHS P)
    (h : ⟪x,y⟫_ℂ = tauA (Wᴴ * auxHom α β Q * W * siteHom α β P)) :
    ‖x-y‖ = normalizedHS (discrepancy W (auxHom α β Q) (siteHom α β P)) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (normalizedHS_nonneg _)).mp
  rw [norm_sub_sq (𝕜 := ℂ),hQ,hP,h,RCLike.re_to_complex,discrepancy,
    normalizedHS_sub_rev,normalizedHS_sub_sq,normalizedHS_conj (mul_eq_one_comm.mp hw),
    norm_auxiliary,norm_site,conjTranspose_mul,conjTranspose_mul,conjTranspose_auxHom,
    conjTranspose_conjTranspose,hh]
  simp only [Matrix.mul_assoc]
  ring

theorem norm_cut_eq {H : Gate α d} {P : Matrix α α ℂ} {W : Matrix (α × α) (α × α) ℂ}
    (hw : Wᴴ * W = 1) (hc : LocalExchange G H W)
    (hh : Qᴴ = Q) (hQ : ‖G.bn Q 0‖ = normalizedHS Q) (hP : ‖H.bn P 0‖ = normalizedHS P) :
    ‖G.bn Q 0 - H.bn P 0‖ = normalizedHS (discrepancy W (auxHom α α Q) (siteHom α α P)) :=
  norm_cut_of_overlap hw hh hQ hP (cut_pair_of_norm hw hc hh hQ hP)

end Kpz.Profile.Cut
