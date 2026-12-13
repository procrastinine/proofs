import Kpz.Profile.ScatterGapContraction
import Kpz.Profile.ScatterPairEstimate

/-!
# From block discrepancies to probe discrepancies

Taking the physical trace against a fixed probe costs only a constant
depending on the defining dimension and the probe. For a traceless
probe the identity in the centered spin makes no contribution.
-/

noncomputable section

open Matrix Kpz.CurrentBound Kpz.Lax Kpz.Rows.Gate
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.Cut.Contact


open Scatter RectangleModule

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ] {d : ℕ} [NeZero d]
    {a s t : ℕ} {q : Matrix (Fin d) (Fin d) ℂ}


def contractionCost (q : Matrix (Fin d) (Fin d) ℂ) :=
  (d:ℝ)^2 * ‖q‖ * Real.sqrt d

omit [NeZero d] in
lemma contractionCost_nonneg (q : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ contractionCost q := by
  unfold contractionCost
  positivity

lemma contraction (q : Matrix (Fin d) (Fin d) ℂ) (X : Gap.Tensor ι d) :
    normalizedHS (contract q X) ≤ contractionCost q * normalizedHS (flatten X) := by
  have h := Gap.hn_contract q X
  rw [← Gap.flatten_energy,Real.sqrt_sq (hn_nonneg _)] at h
  unfold normalizedHS contractionCost
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Real.sqrt_mul (by positivity)]
  refine (div_le_div_of_nonneg_right h (Real.sqrt_nonneg _)).trans_eq ?_
  have hd : Real.sqrt (d:ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.mpr (NeZero.pos d))).ne'
  field_simp

omit [Nonempty ι] [NeZero d] in
lemma centered_contract (R : RectangleModule ι d a s) (ht : trace q = 0) :
    contract q R.centered = R.action q := by
  rw [centered,contract_sub,contract_smul,contract_one,ht,zero_smul,smul_zero,sub_zero]
  rfl

lemma probe_change (R : RectangleModule ι d a s) (S : RectangleModule κ d a t)
    (ht : trace q = 0) (U : Matrix (ι × κ) (ι × κ) ℂ) :
    let A := flatten ((auxHom ι κ).mapMatrix R.centered)
    let B := flatten ((siteHom ι κ).mapMatrix S.centered)
    let W := auxHom (ι × κ) (Fin d) U
    normalizedHS (Uᴴ * auxHom ι κ (R.action q) * U - siteHom ι κ (S.action q)) ≤
      contractionCost q * normalizedHS (Wᴴ*A*W - B) := by
  have h := contraction q
    (conjugatedBlock Uᴴ U ((auxHom ι κ).mapMatrix R.centered) -
      (siteHom ι κ).mapMatrix S.centered)
  rw [contract_sub,conjugatedBlock_contract,contract_map,contract_map,
    centered_contract R ht,centered_contract S ht,map_sub,conjugatedBlock_flatten,
    ← conjTranspose_auxHom] at h
  exact h

end Kpz.Profile.Cut.Contact
