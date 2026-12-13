module

public import Mbl.Localization.Across
public import Mbl.Localization.CofactorDecay
public import Mbl.Localization.Baths

/-!
# An exchange barrier at fixed disorder

The exceptional event concerns only the random fields in the segment.
Consequently the same event works for every choice of external
systems, even if their interactions are chosen after seeing the fields.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Finset Matrix MeasureTheory
open scoped ENNReal

open Mbl.Probability

namespace Bridge

variable {I : Type*} [Fintype I] [DecidableEq I] {p : I → ℤ} {L R : Finset I}
    {a b : ℤ} {q : ℝ} {H A : Matrix I I ℝ} {M t ρ β s r : ℝ} {x : I → ℝ}

theorem Profile.cross {U : Modes H} (hf : Profile p L R U q) (hg : Gap p L R a b)
    (hq : 0 ≤ q) (hq' : q ≤ 1) : U.Cross L R (2 * q ^ (b - a).toNat) := by
  intro i hi j hj
  refine (hf i hi j hj).trans ?_
  apply pow_le_pow_left₀ (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq hq'
    (by rw [hg.dist hi hj]; omega)) (by norm_num)

variable {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ]

/-- All choices of external systems can be made on a single event
obtained from the fields in the segment. The prefactor in the current
bound grows polynomially with the segment length. -/
theorem random_split (hμ : ∀ k, ConditionalBound μ k (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hsβ : s < β)
    (hp : Function.Injective p) (ha : PathMatrix p A) (hh : A.IsHermitian)
    (he : Ends p L R) (hg : Gap p L R a b)
    (ht : 0 < t) (ht' : t ≤ 1) (h : Hopping A (t ^ 2))
    (hr : 0 ≤ r) (hr' : r < 1) (hb : failureRate ρ β s t ≤ r ^ 2)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hd : decayRate M t ≤ q ^ 4)
    (hM : 0 ≤ M) (hm : ∀ᵐ x ∂μ, DiagonalBound A x M) :
    let d := (b - a).toNat
    let δ := 2 * q ^ d
    μ {x | ¬ HasSplit L R (Spin.exchange (A + diagonal x))
        (capacity (Fintype.card I) (M + 1) δ) (transmission (Fintype.card I) (M + 1) δ)} ≤
      ENNReal.ofReal (across r d) := by
  refine (measure_mono_ae ?_).trans
    (profile_failure hμ hρ hs hsβ hp ha hg ht ht' h hr hr' hb hq hq' hd)
  refine hm.mono fun x hx hn => ⟨hx, modeBasis hh x, fun hf => hn ?_⟩
  exact split_of_cross hp he (Spin.path_diagonal ha x) (hh.add (Matrix.isHermitian_diagonal _))
    (hf.cross hg hq hq') (by positivity) (Extension.energy_bound h (pow_le_one₀ ht.le ht') hx _) (by positivity)

end Bridge

end Mbl.Localization
