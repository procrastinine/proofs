import Kpz.Profile.ScatterScaled
import Kpz.Profile.ScatterCollision

/-!
# Exact exchange of the scaled rectangular rows

The normalized unitary of the two evaluation representations works for
the rows at length scale N after multiplying both rapidities and the
common spectral argument by N.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.Lax Kpz.CurrentBound

namespace Kpz.Profile.Scatter.RectangleModule

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ]
  {d a b : ℕ} [NeZero d] {N : ℝ} {l m : RowLabel}
  (R : RectangleModule ι d a (width N l))
  (S : RectangleModule κ d b (width N m)) (ha : a ≤ d) (hb : b ≤ d)

def scaledGate : unitaryGroup (ι × κ) ℂ :=
  (R.evaluation ha).interchange (S.evaluation hb) (N * l.v) (N * m.v)

lemma scaledGate_fixed :
    (R.scaledGate S ha hb).val *ᵥ pairVector R.ξ S.ξ = pairVector R.ξ S.ξ :=
  ((R.evaluation ha).interchange_spec (S.evaluation hb) (N * l.v) (N * m.v)).1

lemma scaledGate_intertwines (hN : 0 < N) (z : ℂ) :
    let L := (R.scaled ha).extend (auxHom ι κ) conjTranspose_auxHom
    let M := (S.scaled hb).extend (siteHom ι κ) conjTranspose_siteHom
    Intertwines (R.scaledGate S ha hb).val (L.factor z * M.factor z) (M.factor z * L.factor z) := by
  have h := ((R.evaluation ha).interchange_spec (S.evaluation hb)
    (N * l.v) (N * m.v)).2 ((N : ℂ) * z)
  simp only [Rectangle.extend_factor, R.scaled_factor ha hN, S.scaled_factor hb hN,
    spectralFactor, map_add, map_smul, map_one, smul_mul_smul_comm]
  exact h.smul _

lemma scaledGate_RLL (hN : 0 < N) :
    RLL (R.scaledGate S ha hb).val
      ((R.scaled ha).extend (auxHom ι κ) conjTranspose_auxHom)
      ((S.scaled hb).extend (siteHom ι κ) conjTranspose_siteHom) where
  zero := R.scaledGate_intertwines S ha hb hN 0
  one := R.scaledGate_intertwines S ha hb hN 1

end Kpz.Profile.Scatter.RectangleModule
