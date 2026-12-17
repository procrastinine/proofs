import Kpz.ThermalRegister.LeviCorners

/-!
# Levi branching from a single-factor highest-weight table

The three scalar identities for a Levi branch follow from the
Cartan and two quadratic operators on a highest vector. The sole
table used to label the summands is the list of allowed highest
weights in the restriction of the original representation.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.ThermalCurrent Kpz.CurrentBound
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister.Casimir

variable {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin n)} {S : Setting N d}
variable {L J : Type} [Fintype L] [Fintype J] {R : RootBasis V L J}
  {ρ ω η : L → ℝ} {x : Fin N → ℝ} {s : ℝ} {X : Matrix (Fin n) Unit ℂ}
variable [NeZero d] {B : Rep S.𝔤 (Fin N)} {A : Rep S.𝔤 (Fin n)}
  {U : RootBasis A L J} {M : One N} {v : Fin N → ℂ}

open Kpz.ThermalCurrent.Reduction

variable [Nonempty J] {P : One n} {I : Type} [Fintype I]
  {Γ : LongRoots I L} {r : ℕ}

lemma levi_block_eigen (H : RootFrame U ρ) (hw : FullRank U.rootWeight)
    (hx : A.act x = U.linearH ω)
    (hc : ∀ j, ω ⬝ᵥ U.rootWeight j = 0 ∨ ω ⬝ᵥ U.rootWeight j = 1)
    (hb : IsAdjoint B) (D : Block (leviGen A B x) P)
    (ht : ∀ η, 0 < Module.finrank ℂ (U.leviHighest U.H U.E ω η) →
      ∃ y : I → ℕ, η = branchWeight Γ ω r y) :
    ∃ y : I → ℕ,
      A.act x * P = ((ω ⬝ᵥ branchWeight Γ ω r y:ℝ):ℂ) • P ∧
      quadratic A (zeroMetric B x) * P =
        (rootCasimir (gradeHalf U.rootWeight ω) (branchWeight Γ ω r y):ℂ) • P ∧
      quadratic A (zeroKilling B x) * P =
        (leviCasimir (gradeRoots U.rootWeight ω 0) (gradeHalf U.rootWeight ω)
          (branchWeight Γ ω r y):ℂ) • P := by
  obtain ⟨η,X,hp,hn,he,hr⟩ := levi_highest_column H hb hx D
  obtain ⟨y,hy⟩ := ht η (levi_weight_occurs hn he hr)
  have hp' := grade_polynomial H hx hc hb
  have hf := metric_form hb hp'
  have hk := killing_form hb hp'
  refine ⟨y,?_⟩
  rw [← hy]
  refine ⟨block_eigen D (leviGen_herm hb A x) (leviGen_grade hp' hb A) hp hn ?_,
    block_eigen D (leviGen_herm hb A x)
      (fun a => hf.commutes hb A (leviGen_fixed hp' a)) hp hn
      (levi_metric_eigen hb H hw hx hc hr he),
    block_eigen D (leviGen_herm hb A x)
      (fun a => hk.commutes hb A (leviGen_fixed hp' a)) hp hn
      (levi_killing_eigen hb H hx hc hr he)⟩
  rw [hx,RootBasis.linearH,Matrix.sum_mul,dotProduct,Complex.ofReal_sum,Finset.sum_smul]
  exact sum_congr rfl fun a _ => by rw [Matrix.smul_mul,he,smul_smul,Complex.ofReal_mul]

theorem levi_branch (H : RootFrame U ρ) (hw : FullRank U.rootWeight)
    (hx : A.act x = U.linearH ω)
    (hc : ∀ j, ω ⬝ᵥ U.rootWeight j = 0 ∨ ω ⬝ᵥ U.rootWeight j = 1)
    (hb : IsAdjoint B)
    (ht : ∀ η, 0 < Module.finrank ℂ (U.leviHighest U.H U.E ω η) →
      ∃ y : I → ℕ, η = branchWeight Γ ω r y) :
    ∃ (F : Type) (_ : Fintype F), Nonempty (LeviBranch A B x r Γ
      (gradeRoots U.rootWeight ω 0) ω (gradeHalf U.rootWeight ω) F) := by
  obtain ⟨F,inst,P,hD,_,hs⟩ := decompose (leviGen A B x) (leviGen_herm hb A x)
  choose y hg hm hk using fun j => levi_block_eigen H hw hx hc hb (hD j) ht
  exact ⟨F,inst,⟨⟨y,P,fun j => (hD j).herm,fun j => (hD j).idem,hs,hg,hm,hk⟩⟩⟩

theorem levi_branch_of_table {w : J → L → ℝ} (H : RootFrame U ρ)
    (hs : U.rootWeight = w) (hw : FullRank w) (hx : A.act x = U.linearH ω)
    (hc : ∀ j, ω ⬝ᵥ w j = 0 ∨ ω ⬝ᵥ w j = 1)
    (hb : IsAdjoint B)
    (ht : ∀ η, 0 < Module.finrank ℂ (U.leviHighest U.H U.E ω η) →
      ∃ y : I → ℕ, (∀ i, y i ≤ r) ∧ η = (r:ℝ) • ω - Γ.lower (fun i => y i)) :
    ∃ (F : Type) (_ : Fintype F), Nonempty (LeviBranch A B x r Γ
      (gradeRoots w ω 0) ω (gradeHalf w ω) F) := by
  subst w
  apply levi_branch H hw hx hc hb
  intro η hη
  obtain ⟨y,_,hy⟩ := ht η hη
  exact ⟨y,hy⟩

end Kpz.ThermalRegister.Casimir
