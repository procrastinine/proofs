import Kpz.Profile.ScatterFlatten

/-!
# Symmetric-power interchange at arbitrary rapidity

The two-space operator is the spectral sum used in the Pieri construction.
Taking one matrix entry in the third tensor factor recovers unitarity
of the two-space operator. The same sum at zero rapidity is the
interchange already used for the permutation chain.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily Kpz.Inputs Kpz.Rows.Finite
open scoped Kronecker

namespace Kpz.Profile.Scatter

variable (d s t : ℕ) (δ : ℝ)

def pieriMatrix : Matrix (SAB d s t) (SAB d s t) ℂ :=
  RdI (icS s t) (omC s t) (icOm (LA2 d s t).g (LB2 d s t).g) (s + t) δ

lemma pieriMatrix_zero : pieriMatrix d s t 0 = Ric d s t := rfl

lemma pieriMatrix_emb :
    emb12 (κ' := Fin d) (pieriMatrix d s t δ) =
      RdI (icS s t) (omC s t) (icOm (LAt d s t).g (LBt d s t).g) (s + t) δ := by
  rw [pieriMatrix, ← emb12Hom_apply, RdI_map, icOm_map]
  congr 2
  · funext a b
    rw [LAt_g, emb12Hom_apply]
  · funext a b
    rw [LBt_g, emb12Hom_apply]

lemma pieriMatrix_unitary [NeZero d] :
    pieriMatrix d s t δ * (pieriMatrix d s t δ)ᴴ = 1 := by
  have h := (Rd3_unitary (d := d) (s := s) (t := t) (r := 0) δ).2
  rw [Rd3_eq, conjTranspose_auxHom, ← map_mul] at h
  change auxHom (SAB d s t) (Cfg d 0) (pieriMatrix d s t δ * (pieriMatrix d s t δ)ᴴ) = _ at h
  let v : Cfg d 0 := Fin.elim0
  ext x y
  have he := congrArg (fun A => A (x, v) (y, v)) h
  simpa [auxHom_apply, Matrix.one_apply] using he

def pieriUnitary [NeZero d] : unitaryGroup (SAB d s t) ℂ :=
  ⟨pieriMatrix d s t δ, Matrix.mem_unitaryGroup_iff.mpr (pieriMatrix_unitary d s t δ)⟩

lemma pieri_ZA :
    Zop (LAt d s t) (Ut d s t) =
      emb13 (κ := SymIdx d t) (Zop (symL d s) (symU d s)) :=
  Zop_map _ _ _

lemma pieri_ZB :
    Zop (LBt d s t) (Ut d s t) =
      emb23 (ι := SymIdx d s) (Zop (symL d t) (symU d t)) := by
  let f := emb23Hom (SymIdx d s) (SymIdx d t) (Fin d)
  have hU : ∀ a b, (Ut d s t).E a b = ((symU d t).map f).E a b := by
    intro a b
    rw [Ut_E, MU.map_E]
    rfl
  change Zop (LBt d s t) (Ut d s t) = f (Zop (symL d t) (symU d t))
  rw [← Zop_map]
  unfold Zop
  rw [Xop_congr hU]

end Kpz.Profile.Scatter
