import Kpz.ThermalCurrent.VertexGradeTable

/-!
# Detecting a single constituent at each grade

Two Levi highest vectors with the same grade are enough to test
simplicity. If a root operator or its adjoint kills both for every
positive root, their pairing is nonzero. This forces both uniqueness
of the label and multiplicity one.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Filter Reduction Kpz.ThermalVertex Kpz.ThermalRegister

variable {I I₀ L J : Type} [Fintype I] [Fintype I₀] [Fintype L] [Fintype J]
    {m s t : ℕ} {ω ρ : L → ℝ} {ν : Fin (m+1) → L → ℝ}
    {Γ : LongRoots I L} {Γ₀ : LongRoots I₀ L}
    {U : RootBasis V L J} {W : Rep G (Fin n)} {R : RootBasis W L J}

open Extreme
open scoped ComplexOrder

namespace SiteRay

variable {η ξ μ : L → ℝ} {X Y : One d}
    {x : Matrix (Fin d) Unit ℂ} {z w : Matrix Unit (Fin d) ℂ}


structure LeviMatrix (U : RootBasis V L J) (ω η : L → ℝ) (X : One d) : Prop where
  ne : X ≠ 0
  weight : U.HasWeight X η
  killed : ∀ j, U.values ω j = 0 → U.E j * X = 0

/-- A choice between each root operator and its adjoint for any
two highest matrices in the same grade. -/
def CommonSigns (U : RootBasis V L J) (ω : L → ℝ) : Prop :=
  ∀ ⦃η ξ X Y⦄, LeviMatrix U ω η X → LeviMatrix U ω ξ Y →
    ω ⬝ᵥ η = ω ⬝ᵥ ξ → ∀ j,
      (U.E j * X = 0 ∧ U.E j * Y = 0) ∨ (U.F j * X = 0 ∧ U.F j * Y = 0)

lemma self_cartan (U : RootBasis V L J) (hV : V.cT ≠ 0) :
    cartan U V = U.H := by
  funext a
  obtain ⟨z,hz⟩ := U.cartan a
  rw [cartan,← hz,send_lc hV]

lemma self_raise (U : RootBasis V L J) (hV : V.cT ≠ 0) :
    raiseOp U V = U.E := by
  funext a
  obtain ⟨z,hz⟩ := U.root a
  rw [raiseOp,← hz,send_lc hV]

lemma self_column (hV : V.cT ≠ 0) (hz : z ∈ U.leviHighest U.H U.E ω η) (hne : z ≠ 0) :
    Column U V ω η zᵀ :=
  Column.of_row (by rw [self_cartan U hV,self_raise U hV]; exact hz) hne

lemma square_column (hV : V.cT ≠ 0) (hx : Column U V ω η x) :
    LeviMatrix U ω η (x*xᴴ) := by
  refine ⟨fun he => hx.ne (Matrix.self_mul_conjTranspose_eq_zero.mp he),fun a => ?_,
    fun i hi => ?_⟩
  · have he := hx.weight a
    rw [self_cartan U hV] at he
    rw [← Matrix.mul_assoc,he,Matrix.smul_mul]
  have he := hx.killed i hi
  rw [self_raise U hV] at he
  rw [← Matrix.mul_assoc,he,Matrix.zero_mul]

private lemma annihilates {M : One d} (he : M * (x*xᴴ) = 0) : M * x = 0 := by
  apply Matrix.self_mul_conjTranspose_eq_zero.mp
  rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc M x,he,Matrix.zero_mul]

lemma CommonSigns.pair (h : CommonSigns U ω) (hV : V.cT ≠ 0)
    (hz : z ∈ U.leviHighest U.H U.E ω η) (h₁ : z ≠ 0)
    (hw : w ∈ U.leviHighest U.H U.E ω ξ) (h₂ : w ≠ 0)
    (he : ω ⬝ᵥ η = ω ⬝ᵥ ξ) : zᵀᴴ * wᵀ ≠ 0 ∧ η = ξ := by
  have hx := self_column hV hz h₁
  have hy := self_column hV hw h₂
  apply hx.pair hy hV
  intro j
  rw [self_raise U hV]
  rcases h (square_column hV hx) (square_column hV hy) he j with ⟨a,b⟩ | ⟨a,b⟩
  · exact Or.inl ⟨annihilates a,annihilates b⟩
  exact Or.inr ⟨annihilates a,annihilates b⟩

lemma CommonSigns.simple (h : CommonSigns U ω) (hV : V.cT ≠ 0) (η : L → ℝ) :
    Module.finrank ℂ (U.leviHighest U.H U.E ω η) ≤ 1 := by
  rcases eq_or_ne (U.leviHighest U.H U.E ω η) ⊥ with hz | hn
  · rw [hz,finrank_bot]; exact Nat.zero_le _
  obtain ⟨z,hz,h₁⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  refine Branching.small (zᵀᴴ)ᵀ fun w hw he => ?_
  by_contra h₂
  exact (h.pair hV hz h₁ hw h₂ rfl).1 (by
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_zero]
      using congrArg Matrix.transpose he)

lemma CommonSigns.unique (h : CommonSigns U ω) (hV : V.cT ≠ 0)
    (hη : 0 < Module.finrank ℂ (U.leviHighest U.H U.E ω η))
    (hξ : 0 < Module.finrank ℂ (U.leviHighest U.H U.E ω ξ))
    (he : ω ⬝ᵥ η = ω ⬝ᵥ ξ) : η = ξ := by
  obtain ⟨z,hz,h₁⟩ := Branching.nonzero hη
  obtain ⟨w,hw,h₂⟩ := Branching.nonzero hξ
  exact (h.pair hV hz h₁ hw h₂ he).2

theorem of_signs (h : RootFrame U ρ) (hx : U.HighestColumn μ x)
    (hw : Casimir.FullRank U.rootWeight)
    (hg : ∀ j, ω ⬝ᵥ U.rootWeight j = 0 ∨ ω ⬝ᵥ U.rootWeight j = 1)
    (hl : ∃ j, ω ⬝ᵥ U.rootWeight j = 1 ∧ U.rootWeight j ⬝ᵥ U.rootWeight j = 2)
    (hs : CommonSigns U ω) :
    ∃ m : ℕ, ∃ ν : Fin (m+1) → L → ℝ, SiteRay U ω ρ ν := by
  obtain ⟨j,hj,he⟩ := hl
  have : Nonempty J := ⟨j⟩
  obtain ⟨m,ν,hν,hg',ht⟩ := table_of_unique h.positive.ne' hx hg ⟨j,hj⟩
    (fun _ _ => hs.unique h.positive.ne')
  exact ⟨m,ν,h,⟨x,hν.symm ▸ hx⟩,hw,hg,⟨j,hj,he⟩,hν.symm ▸ hg',
    hs.simple h.positive.ne',ht⟩

end SiteRay
end Kpz.ThermalCurrent
