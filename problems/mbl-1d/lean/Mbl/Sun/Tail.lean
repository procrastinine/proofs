module

public import Mbl.Sun.Follow

/-!
# A summable tail of spin deficits

Under the square-root threshold the square roots of the worst losses
are almost surely summable over the sites. The supremum is taken
separately at each site and includes all later volumes.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun.Sequence.Chain

open Matrix MeasureTheory Mbl.Memory Filter
open scoped Matrix.Norms.L2Operator Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (C : Chain ι)

def through (k n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  (C.follow k (k+1+n)).peak (take (k+1+n) ω)

def tailLoss (k : ℕ) (ω : ℕ → ℝ) : ℝ := ⨆ n, C.through k n ω

lemma through_bdd (k : ℕ) (ω : ℕ → ℝ) :
    BddAbove (Set.range fun n => C.through k n ω) :=
  ⟨2, by rintro _ ⟨n,rfl⟩; exact ((C.follow _ _).bounded _).2⟩

lemma through_mono (k : ℕ) (ω : ℕ → ℝ) : Monotone fun n => C.through k n ω := by
  refine monotone_nat_of_le_succ fun n => ?_
  unfold through
  rw [show k+1+n.succ = (k+1+n)+1 by rfl, C.follow_step (show k+1+n ≠ k by omega)]
  exact le_max_left _ _

lemma through_measurable (k n : ℕ) : Measurable (C.through k n) :=
  (C.follow _ _).measurable_peak.comp (take_measurable _)

theorem tailLoss_mem (k : ℕ) (ω : ℕ → ℝ) : C.tailLoss k ω ∈ Set.Icc (0 : ℝ) 2 :=
  ⟨(((C.follow k (k+1+0)).bounded _).1).trans (le_ciSup (C.through_bdd k ω) 0),
    ciSup_le fun _ => ((C.follow _ _).bounded _).2⟩

theorem tailLoss_integrable (μ : Measure (ℕ → ℝ)) [IsFiniteMeasure μ] (k : ℕ) :
    Integrable (C.tailLoss k) μ :=
  Integrable.of_bound (Measurable.iSup (C.through_measurable k)).aestronglyMeasurable 2
    (Eventually.of_forall fun ω => (Real.norm_of_nonneg (C.tailLoss_mem k ω).1).trans_le
      (C.tailLoss_mem k ω).2)

theorem tailLoss_bound {k n : ℕ} (hk : k < n) (ω : ℕ → ℝ) (t : ℝ) :
    1 - corr ((C.run n).H (take n ω)) (C.follow k n).Z t ≤ C.tailLoss k ω := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [← C.follow_H k]
  exact ((C.follow k _).deficit_le_peak _ _).trans (le_ciSup (C.through_bdd k ω) l)

variable {ν : ℕ → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)] {b : ℕ} {α G ρ : ℝ}

theorem tailLoss_mean (hN : (Fintype.card ι : ℝ) ≤ 2^b)
    (hν : ∀ j, BoundedDensity (ν j) ρ)
    (hG : 0 ≤ G) (hα : 0 < α) (hcrit : α < 1 / Real.sqrt 2)
    (hb : C.Moments ν (fun j => G * (α^(b+(j+1)))^2)) (k : ℕ) :
    (∫ ω, C.tailLoss k ω ∂Measure.infinitePi ν) ≤
      8 * ρ * (Real.pi * G + 1) * (Real.sqrt 2 * α)^(b+(k+1)+1) /
        (1 - Real.sqrt (Real.sqrt 2 * α))^2 := by
  have ht := tendsto_integral_of_dominated_convergence
    (μ := Measure.infinitePi ν) (f := C.tailLoss k) (F := C.through k) (fun _ => 2)
    (fun n => (C.through_measurable k n).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun ω => by
      have h := (C.follow k (k+1+n)).bounded (take (k+1+n) ω)
      exact (Real.norm_of_nonneg h.1).trans_le h.2)
    (Eventually.of_forall fun ω => tendsto_atTop_ciSup (C.through_mono k ω) (C.through_bdd k ω))
  refine le_of_tendsto ht (Eventually.of_forall fun n => ?_)
  unfold through
  rw [← integral_map (take_measurable (k+1+n)).aemeasurable
    (C.follow k (k+1+n)).measurable_peak.aestronglyMeasurable, take_law]
  exact Path.quantum_sun_memory (hν 0).1 hG hα hcrit (C.geometric_path hN hν hb k n)

theorem tailLoss_summable (hN : (Fintype.card ι : ℝ) ≤ 2^b)
    (hν : ∀ j, BoundedDensity (ν j) ρ)
    (hG : 0 ≤ G) (hα : 0 < α) (hcrit : α < 1 / Real.sqrt 2)
    (hb : C.Moments ν (fun j => G * (α^(b+(j+1)))^2)) :
    ∀ᵐ ω ∂Measure.infinitePi ν, Summable (fun k => Real.sqrt (C.tailLoss k ω)) := by
  refine summable_sqrt_ae (fun k ω => (C.tailLoss_mem k ω).1)
    (C.tailLoss_integrable _) (C.tailLoss_mean hN hν hG hα hcrit hb) ?_
  let q := Real.sqrt 2 * α
  let d := 8 * ρ * (Real.pi * G + 1) * q^(b+2) / (1 - Real.sqrt q)^2
  have hρ := (hν 0).1
  have hq : 0 < q := by unfold q; positivity
  have h1 : q < 1 := by
    rw [lt_div_iff₀ (by positivity), mul_comm] at hcrit
    exact hcrit
  have hd : 0 ≤ d := by unfold d; positivity
  have hs : Real.sqrt q < 1 := by nlinarith [Real.sq_sqrt hq.le]
  refine ((summable_geometric_of_lt_one (Real.sqrt_nonneg q) hs).mul_left
    (Real.sqrt d)).congr fun k => ?_
  have e : 8 * ρ * (Real.pi * G + 1) * q^(b+(k+1)+1) / (1 - Real.sqrt q)^2 =
      d * q^k := by
    rw [show b+(k+1)+1 = b+2+k by omega, pow_add _ (b+2)]
    unfold d
    ring
  have hp : (Real.sqrt q ^ k)^2 = q^k := by
    rw [← pow_mul, mul_comm k, pow_mul, Real.sq_sqrt hq.le]
  rw [e, Real.sqrt_mul hd, ← hp, Real.sqrt_sq (by positivity)]

end Mbl.Sun.Sequence.Chain
