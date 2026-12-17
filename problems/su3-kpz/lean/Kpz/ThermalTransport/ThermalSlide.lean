import Kpz.ThermalTransport.Train
import Kpz.ThermalTransport.Deviation

/-!
# Exact transport of Gibbs variance through the finite row

With the endpoint coupling included, the unitary sweep transports
the whole Gibbs state. Its standard deviation on a swept local test
therefore converges to the standard deviation of the original test in
the infinite system.
-/

noncomputable section
open Matrix Filter Kpz.Lax Kpz.Setting Kpz.Rows Kpz.CurrentBound Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Topology

namespace Kpz.ThermalTransport

namespace Auxiliary

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {H K U : Matrix ι ι ℂ} (β : ℝ) (A : Matrix ι ι ℂ)

theorem slide_weight (hs : SemiconjBy U H K) :
    SemiconjBy U (weight H β) (weight K β) := by
  let +nondep : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℂ _
  apply SemiconjBy.exp_right
  rw [SemiconjBy,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_neg,Matrix.neg_mul,hs.eq]

theorem slide_gibbs (hl : Uᴴ * U = 1) (hr : U * Uᴴ = 1) (hs : SemiconjBy U H K) :
    gibbs H β (Uᴴ * A * U) = gibbs K β A := by
  have h := (slide_weight β hs).eq
  have hp : partition H β = partition K β := by
    have he := congrArg (fun M => trace (Uᴴ * M)) h
    simp only [← Matrix.mul_assoc,hl,Matrix.one_mul] at he
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,hr,Matrix.one_mul] at he
    exact he
  rw [gibbs,gibbs,hp,← Matrix.mul_assoc _ _ U,Matrix.trace_mul_comm _ U,
    ← Matrix.mul_assoc U,h,Matrix.mul_assoc,← Matrix.mul_assoc U,hr,Matrix.one_mul]

theorem slide_deviation (hl : Uᴴ * U = 1) (hr : U * Uᴴ = 1) (hs : SemiconjBy U H K) :
    deviation H β (Uᴴ * A * U) = deviation K β A := by
  have he : (Uᴴ * A * U)ᴴ = Uᴴ * Aᴴ * U := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hm : Uᴴ * Aᴴ * U * (Uᴴ * A * U) = Uᴴ * (Aᴴ*A) * U := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ,hr,Matrix.one_mul]
  rw [deviation,deviation,covariance,covariance,connected,connected,he,hm,
    slide_gibbs β _ hl hr hs,slide_gibbs β _ hl hr hs,slide_gibbs β _ hl hr hs]

end Auxiliary

open Auxiliary

variable {α : Type} [Fintype α] [DecidableEq α]
    {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {R : Gate α d}

/-- A sweep in the open chain, with its register retained. -/
def fullSweep (R : Gate α d) (v : Loc d) (n : ℕ) :=
  R.Ugᴴ * siteBox α n v * R.Ug

namespace Train

variable (T : Train η R)

def energy (b : Bool) (n : ℕ) := free η α (edges n) + T.C (edges n) b

theorem energy_herm (b : Bool) (n : ℕ) : (T.energy b n)ᴴ = T.energy b n :=
  (T.local_term _ b).hermitian η

theorem full_deviation (β : ℝ) (n : ℕ) (v : Loc d) :
    deviation (T.energy false n) β (fullSweep R v n) =
      deviation (T.energy true n) β (siteBox α n v) :=
  slide_deviation β _ R.Ug_unitary.1 R.Ug_unitary.2 (T.slide (edges n))

variable [Nonempty α]

theorem tendsto_deviation (G : GibbsLimit η β) (b : Bool) (v : Loc d) :
    Tendsto (fun n => deviation (T.energy b n) β (siteBox α n v)) atTop
      (𝓝 ‖G.form.embed v‖) := by
  have h := (G.perturbed_variance b (X := fun n => T.C (edges n) b)
    (fun n => T.local_term _ b) v).sqrt
  rw [Real.sqrt_sq (norm_nonneg _)] at h
  exact h

theorem tendsto_full (G : GibbsLimit η β) (v : Loc d) :
    Tendsto (fun n => deviation (T.energy false n) β (fullSweep R v n)) atTop
      (𝓝 ‖G.form.embed v‖) := by
  simp_rw [T.full_deviation]
  exact T.tendsto_deviation G true v

end Train
end Kpz.ThermalTransport
