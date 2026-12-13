module

public import Mbl.Jacobi.ComplexBonds
public import Mbl.Jacobi.MobileRandom

/-!
# Random complex exchange, scalar shifts and onsite fields

Each conserved sector can have its own paths and a different number of
mobile spins. The complex hopping, the scalar offset and every coefficient
in the affine potential may be arbitrary measurable functions of the
auxiliary data. Only the selected longitudinal coordinates must satisfy
conditional interval bounds.
-/

@[expose] public section
noncomputable section

open Function Matrix MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal

namespace Mbl.Jacobi

open Probability Memory Memory.Ising Mbl.Localization

/-- Coefficients of the exchange Hamiltonian after fixing the auxiliary
data y. Different sectors can use different path orderings. -/
structure RandomPath (I Ω Y : Type*) where
  m : Ω → ℕ
  bond : Y → Ω → ℕ → ℂ
  offset : Y → Ω → ℝ
  shift : Y → ∀ τ, Fin (m τ) → ℝ
  base : Y → Ω → I → ℝ
  gain : Y → ∀ τ, I → Fin (m τ) → ℝ

namespace RandomPath

variable {I Ω Y : Type*} (P : RandomPath I Ω Y)

/-- The coefficients specify the microscopic spin terms in each sector. -/
def frozen (y : Y) (τ : Ω) :=
  Mobile.path (P.m τ) (P.bond y τ) (P.offset y τ) (P.shift y τ) (P.base y τ) (P.gain y τ)

/-- The physical Hilbert space is fixed as the disorder varies. -/
abbrev Basis := Σ τ, Bits (Fin (P.m τ))

variable [MeasurableSpace Y]

structure MeasurableData : Prop where
  bond : ∀ τ k, Measurable (fun y => P.bond y τ k)
  offset : ∀ τ, Measurable (fun y => P.offset y τ)
  shift : ∀ τ j, Measurable (fun y => P.shift y τ j)
  base : ∀ τ i, Measurable (fun y => P.base y τ i)
  gain : ∀ τ i j, Measurable (fun y => P.gain y τ i j)

variable [Fintype I]

def onsite (y : Y) (x : I → ℝ) (τ : Ω) (j : Fin (P.m τ)) :=
  P.shift y τ j + ∑ i, x i * P.gain y τ i j

/-- Entry bounds on the one-particle matrices. -/
def Entries (M : ℝ) (y : Y) (x : I → ℝ) : Prop :=
  ∀ τ, (∀ k : Fin (P.m τ), 0 < k.val → ‖P.bond y τ k.val‖ ≤ M) ∧
    ∀ j, |P.onsite y x τ j| ≤ M

variable {P}

lemma MeasurableData.onsite (h : P.MeasurableData) (τ : Ω) (j : Fin (P.m τ)) :
    Measurable (fun p : Y × (I → ℝ) => P.onsite p.1 p.2 τ j) := by
  refine ((h.shift τ j).comp measurable_fst).add (Finset.measurable_fun_sum _ fun i _ => ?_)
  exact ((measurable_pi_apply i).comp measurable_snd).mul ((h.gain τ i j).comp measurable_fst)

omit [Fintype I] in
lemma MeasurableData.bond_entry (h : P.MeasurableData) (τ : Ω) (i j : Fin (P.m τ)) :
    Measurable (fun y => Bond.hopping (P.bond y τ) (P.m τ) i j) := by
  simp only [Bond.hopping,of_apply]
  by_cases he : site i = j.val <;> by_cases he' : site j = i.val <;>
    simp only [he,he',ite_true,ite_false,zero_add,add_zero]
  · exact (h.bond τ _).add (continuous_star.measurable.comp (h.bond τ _))
  · exact h.bond τ _
  · exact continuous_star.measurable.comp (h.bond τ _)
  · exact measurable_const

variable [Fintype Ω] [DecidableEq Ω] [DecidableEq I]

omit [DecidableEq Ω] [DecidableEq I] in
lemma MeasurableData.entries (h : P.MeasurableData) (M : ℝ) :
    MeasurableSet {p : Y × (I → ℝ) | P.Entries M p.1 p.2} := by
  simp only [Entries, Set.ofPred_forall, Set.ofPred_and]
  refine MeasurableSet.iInter fun τ => MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_le ((h.bond τ _).comp measurable_fst).norm measurable_const
  · exact MeasurableSet.iInter fun j => measurableSet_le (continuous_abs.measurable.comp (h.onsite τ j)) measurable_const

variable (P)

/-- The entire physical spin space, before observing the mobile fields. -/
def block (y : Y) : SpectralBlock I P.Basis :=
  Sectors.direct fun τ => (P.frozen y τ).block

omit [MeasurableSpace Y] in
theorem sector_formula (y : Y) (x : I → ℝ) (τ : Ω) (a b : Bits (Fin (P.m τ))) :
    (P.block y).H x ⟨τ,a⟩ ⟨τ,b⟩ =
      (∑ i, ∑ j, Bond.hopping (P.bond y τ) (P.m τ) i j •
        (star (Spin.lower i) * Spin.lower j)) a b +
        realDiag (fun p => Spin.energy (P.onsite y x τ) p +
          (P.offset y τ + ∑ i, x i * P.base y τ i)) a b := by
  refine (blockDiagonal'_apply_eq (fun π => (P.frozen y π).hamiltonian x) τ a b).trans ?_
  exact congrArg (fun A : Spin.Operator (Fin (P.m τ)) => A a b)
    (Mobile.path_hamiltonian (P.m τ) (P.bond y τ) (P.offset y τ) (P.shift y τ)
      (P.base y τ) (P.gain y τ) x)

variable {P}

theorem MeasurableData.matrix (h : P.MeasurableData) :
    Measurable (fun p : Y × (I → ℝ) => (P.block p.1).H p.2) := by
  refine Measurable.of_eval_matrix _ ?_
  rintro ⟨τ,a⟩ ⟨π,b⟩
  by_cases he : τ = π
  · subst π
    simp only [sector_formula, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Measurable.add (Finset.measurable_fun_sum _ fun i _ =>
      Finset.measurable_fun_sum _ fun j _ => ?_) ?_
    · exact ((h.bond_entry τ i j).comp measurable_fst).mul measurable_const
    · by_cases hab : a = b
      · subst b
        simp only [realDiag, diagonal_apply_eq, Spin.energy]
        refine Complex.continuous_ofReal.measurable.comp (Measurable.add ?_
          (((h.offset τ).comp measurable_fst).add ?_))
        · refine Finset.measurable_fun_sum _ fun j _ => ?_
          by_cases hj : a j = true
          · simp only [hj,ite_true]
            exact h.onsite τ j
          · simp only [hj]
            exact measurable_const
        · exact Finset.measurable_fun_sum _ fun i _ =>
            ((measurable_pi_apply i).comp measurable_snd).mul ((h.base τ i).comp measurable_fst)
      · simp only [realDiag,diagonal_apply_ne _ hab]
        exact measurable_const
  · have hz (p : Y × (I → ℝ)) :
        (P.block p.1).H p.2 ⟨τ,a⟩ ⟨π,b⟩ = 0 :=
      blockDiagonal'_apply_ne (fun π => (P.frozen p.1 π).hamiltonian p.2) _ _ he
    simp_rw [hz]
    exact measurable_const

omit [MeasurableSpace Y] [Fintype Ω] [DecidableEq Ω] [DecidableEq I] in
lemma Entries.cutoff {y : Y} {x : I → ℝ} {M : ℝ} (h : P.Entries M y x) (hM : 1 ≤ M) :
    Mobile.Cutoff (P.frozen y) M x :=
  fun τ => Mobile.path_bounded _ _ _ _ _ _ x hM
    (fun i hi hn => (h τ).1 ⟨i,hn⟩ hi) (h τ).2

variable {D : Type*} [DecidableEq D] {μ : Measure (D → ℝ)} [IsProbabilityMeasure μ]
    {U : (D → ℝ) → Y} {F K κ η ρ β M s w : ℝ} {n : ℕ} (σ : I ↪ D)

omit [DecidableEq Ω] [DecidableEq I] [DecidableEq D] in
lemma MeasurableData.conditioned_bound (h : P.MeasurableData) (hu : Measurable U)
    (hM : 1 ≤ M) (he : ∀ᵐ x ∂μ, P.Entries M (U x) (x ∘ σ)) :
    ∀ᵐ y ∂μ.map U, ∀ᵐ x ∂condDistrib (fun z => z ∘ σ) U μ y, Mobile.Cutoff (P.frozen y) M x := by
  have hf : Measurable (fun x : D → ℝ => x ∘ σ) :=
    Measurable.of_eval fun i => measurable_pi_apply (σ i)
  have hb := ae_conditioned (P := P.Entries M) hu hf (h.entries M) he
  exact hb.mono fun _ hy => hy.mono fun _ hx => hx.cutoff hM

/-- Joint spacing and derivative bound on every pair of levels of the
original spin system. The derivatives are in the selected fields, at
fixed auxiliary data. -/
theorem spacing (h : P.MeasurableData)
    (hu : Measurable U) (hfix : ∀ x i t, U (update x (σ i) t) = U x)
    (hn : 0 < n) (hm : ∀ τ, P.m τ ≤ n)
    (hF : 0 ≤ F) (hi : (Fintype.card I : ℝ) ≤ F ^ n)
    (hK : 1 ≤ K) (hS : (Fintype.card Ω : ℝ) ≤ K ^ n)
    (hμ : ∀ i, ConditionalBound μ (σ i) (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 < s) (hsβ : s < β) (hβ : β ≤ 1)
    (hκ : 0 < κ) (ha : ∀ᵐ y ∂μ.map U, ∀ τ, (P.frozen y τ).Active κ)
    (hη : 0 < η)
    (hg : ∀ᵐ y ∂μ.map U, ∀ τ π, τ ≠ π → (P.frozen y τ).Separated (P.frozen y π) η)
    (hM : 1 ≤ M) (he : ∀ᵐ x ∂μ, P.Entries M (U x) (x ∘ σ)) (hw : 0 < w) :
    μ {x | PhysicalTest (P.block (U x)).hermitian w w (x ∘ σ)} ≤
      powerLaw (Mobile.uniformBase F K M ρ κ η β s ^ n) (spacingExponent β s) w :=
  Mobile.random_spacing P.frozen P.block σ hu hfix
    (Eventually.of_forall fun y => Mobile.realizes_direct (P.frozen y)) h.matrix hn
    (Eventually.of_forall fun _ => hm) hF hi hK hS hμ hρ hs hsβ hβ hκ ha hη hg
    hM (h.conditioned_bound σ hu hM he) hw

/-- The almost sure assertion holds even for unbounded random hopping,
field terms and offsets. -/
theorem regular_ae (h : P.MeasurableData)
    (hu : Measurable U) (hfix : ∀ x i t, U (update x (σ i) t) = U x)
    (hμ : ∀ i, ConditionalBound μ (σ i) (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hb : 0 < β) (hβ : β ≤ 1)
    (hκ : 0 < κ) (ha : ∀ᵐ y ∂μ.map U, ∀ τ, (P.frozen y τ).Active κ)
    (hη : 0 < η)
    (hg : ∀ᵐ y ∂μ.map U, ∀ τ π, τ ≠ π → (P.frozen y τ).Separated (P.frozen y π) η) :
    ∀ᵐ x ∂μ, ¬ SmallGap ((P.block (U x)).H (x ∘ σ)) 0 ∧
      RegularSpectrum (fun z => ((P.block (U x)).hermitian z).eigenvalues) (x ∘ σ) :=
  Mobile.random_ae P.frozen P.block σ hu hfix
    (Eventually.of_forall fun y => Mobile.realizes_direct (P.frozen y)) h.matrix
    hμ hρ hb hβ hκ ha hη hg

end RandomPath

end Mbl.Jacobi
