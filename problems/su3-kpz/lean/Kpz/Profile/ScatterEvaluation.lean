import Kpz.Profile.ScatterTensor

/-!
# Highest-weight evaluation spaces

Only properties of the individual spaces are needed. Independent
operators on the product have a joint cyclic vector and commute across
the two factors. Hence the abstract real-rapidity interchange produces
the two-row unitary directly from these one-space data.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound

namespace Kpz.Profile.Scatter

variable {ι κ d : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype d] [LinearOrder d] [Nonempty d]

structure Evaluation (ι d : Type) [Fintype ι] [DecidableEq ι] [Fintype d] [LinearOrder d]
    (radius : ℝ) where
  Z : Matrix d d (Matrix ι ι ℂ)
  ξ : ι → ℂ
  weight : d → ℝ
  quadratic : TwoPoint Z radius
  bracket : Brackets Z Z
  unit : star ξ ⬝ᵥ ξ = 1
  highest : Extremal Z ξ (fun i => (weight i : ℂ))
  cyclic : Cyclic Z ξ

lemma Extremal.pairLeft {X : Matrix d d (Matrix ι ι ℂ)} {ξ : ι → ℂ} {a : d → ℂ}
    (h : Extremal X ξ a) (η : κ → ℂ) :
    Extremal ((auxHom ι κ).mapMatrix X) (pairVector ξ η) a := by
  constructor
  · intro i
    change auxHom ι κ (X i i) *ᵥ pairVector ξ η = _
    rw [pairVector_aux, h.diag]
    exact (tensorLeft η).map_smul _ _
  intro i j hij
  change auxHom ι κ (X i j) *ᵥ pairVector ξ η = _
  rw [pairVector_aux, h.kill i j hij]
  exact (tensorLeft η).map_zero

lemma Extremal.pairRight {Y : Matrix d d (Matrix κ κ ℂ)} {η : κ → ℂ} {b : d → ℂ}
    (h : Extremal Y η b) (ξ : ι → ℂ) :
    Extremal ((siteHom ι κ).mapMatrix Y) (pairVector ξ η) b := by
  constructor
  · intro i
    change siteHom ι κ (Y i i) *ᵥ pairVector ξ η = _
    rw [pairVector_site, h.diag]
    exact (tensorRight ξ).map_smul _ _
  intro i j hij
  change siteHom ι κ (Y i j) *ᵥ pairVector ξ η = _
  rw [pairVector_site, h.kill i j hij]
  exact (tensorRight ξ).map_zero

namespace Evaluation

variable {s t : ℝ} (A : Evaluation ι d s) (B : Evaluation κ d t)

theorem exchange {u v : ℝ} (h : u ≠ v) :
    ∃ U : unitaryGroup (ι × κ) ℂ, U.val *ᵥ pairVector A.ξ B.ξ = pairVector A.ξ B.ξ ∧
      ∀ z : ℂ,
        Intertwines U.val
          (spectralFactor ((auxHom ι κ).mapMatrix A.Z) u z *
            spectralFactor ((siteHom ι κ).mapMatrix B.Z) v z)
          (spectralFactor ((siteHom ι κ).mapMatrix B.Z) v z *
            spectralFactor ((auxHom ι κ).mapMatrix A.Z) u z) := by
  apply real_interchange
    (extend_quadratic A.quadratic (auxHom ι κ) conjTranspose_auxHom)
    (extend_quadratic B.quadratic (siteHom ι κ) conjTranspose_siteHom)
    (A.bracket.extend _) (B.bracket.extend _) _ _
    (A.highest.pairLeft B.ξ) (B.highest.pairRight A.ξ) (A.cyclic.pair B.cyclic) h
  · intro i j k l
    exact aux_site_comm (A.Z i j) (B.Z k l)
  rw [pairVector_norm, A.unit, B.unit, one_mul]

end Evaluation

end Kpz.Profile.Scatter
