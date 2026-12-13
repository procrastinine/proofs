module

public import Kpz.Profile.WaveSquareLiftRotation
public import Kpz.Profile.WaveSquareEdge
public import Mathlib.Analysis.Matrix.Normed

/-!
# Independent rotation of an incoming edge

If the law of the first edge is invariant under constant conjugation,
independence keeps the joint input law unchanged. Uniqueness of
factorization transports this rotation to the entire square.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Set

namespace Kpz.Profile.UniformColour.Certificate.Square.Disk.Table

variable {n : ℕ} {μ : Measure (Table n)}

def spin (U : MatrixAt n) : Edge n → Edge n :=
  bundle (fun B z => U * value B z * Uᴴ)
    ((continuous_const.matrix_mul value_continuous).matrix_mul continuous_const)

lemma spin_continuous (U : MatrixAt n) : Continuous (spin U) := continuous_bundle _ _

lemma spin_value (U : MatrixAt n) (B : Edge n) (z : ℂ) :
    value (spin U B) z = U * value B z * Uᴴ := rfl

lemma spin_inverse {U : MatrixAt n} (h : Uᴴ * U = 1) (B : Edge n) :
    spin Uᴴ (spin U B) = B := by
  apply edge_ext
  intro z
  rw [spin_value,spin_value,conjTranspose_conjTranspose,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,h,Matrix.one_mul,Matrix.mul_assoc,h,Matrix.mul_one]

def rotation (U : unitaryGroup (Fin n) ℂ) : Edge n ≃ᵐ Edge n where
  toFun := spin U.val
  invFun := spin U.valᴴ
  left_inv := spin_inverse (mem_unitaryGroup_iff'.mp U.property)
  right_inv := by
    intro B
    have h : U.valᴴᴴ * U.valᴴ = 1 := by
      rw [conjTranspose_conjTranspose]
      exact mem_unitaryGroup_iff.mp U.property
    simpa only [conjTranspose_conjTranspose] using spin_inverse h B
  measurable_toFun := (spin_continuous _).measurable
  measurable_invFun := (spin_continuous _).measurable

def pair (A : Table n) := (edge false false A,edge true false A)

lemma pair_measurable : Measurable (pair (n := n)) :=
  ((edge_continuous _ _).prodMk (edge_continuous _ _)).measurable

lemma pair_injective : InjOn (pair (n := n)) {A | A.Factorization} := by
  intro A hA B hB he
  change A.Factorization at hA
  change B.Factorization at hB
  exact hA.unique hB (congrArg value (congrArg Prod.fst he))
    (congrArg value (congrArg Prod.snd he))

lemma turn_lift [IsProbabilityMeasure μ] (hf : ∀ᵐ A ∂μ, A.Factorization)
    (hi : Starts μ) (U : unitaryGroup (Fin n) ℂ)
    (hr : MeasurePreserving (spin U.val) (μ.map (edge false false)) (μ.map (edge false false))) :
    ∃ σ : Table n ≃ᵐ Table n, MeasurePreserving σ μ μ ∧
      ∀ᵐ A ∂μ, edge false false (σ A) = spin U.val (edge false false A) ∧
        edge true false (σ A) = edge true false A := by
  let r := MeasurableEquiv.prodCongr (rotation U) (MeasurableEquiv.refl (Edge n))
  have he : μ.map pair = (μ.map (edge false false)).prod (μ.map (edge true false)) :=
    hi.map_prod_eq_prod_map_map (edge_continuous _ _).aemeasurable
      (edge_continuous _ _).aemeasurable
  have hpres : MeasurePreserving r (μ.map pair) (μ.map pair) := by
    rw [he]
    exact hr.prod (MeasurePreserving.id _)
  have : StandardBorelSpace (Table n) := standardBorel_of_polish
  obtain ⟨σ,hσ,h⟩ := lift_rotation (X:=Table n) (p:=pair)
    pair_measurable closed.measurableSet hf pair_injective hpres
  exact ⟨σ,hσ,h.mono fun _ hh => ⟨congrArg Prod.fst hh,congrArg Prod.snd hh⟩⟩

end Kpz.Profile.UniformColour.Certificate.Square.Disk.Table
