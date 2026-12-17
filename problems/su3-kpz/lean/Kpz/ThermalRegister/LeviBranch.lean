import Kpz.ThermalRegister.LeviWeights
import Kpz.ThermalRegister.SpinLevi

/-!
# Branching data at the grade zero algebra

The scalar identities below are ordinary quadratic Casimir identities
on the Levi summands of the register. The projection labels need
only be nonnegative displacements along orthogonal long roots.
Neither an ordering nor multiplicity one is needed.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}

namespace Casimir

variable {e : Fin (Sec.k+1) → ℝ} {R : Gate α d}
  {J : Fin N → Matrix ι ι ℂ} {X : Matrix ι ι ℂ} {c : ℝ}

variable [Nonempty α] [NeZero d] {B : Rep S.𝔤 (Fin N)}

variable {s : ℝ} {x : Fin N → ℝ} {H : Matrix α α ℂ} {p : One N}

variable {I J K L R : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype R]
  {Γ : LongRoots I L} {δ : J → L → ℝ} {β : K → L → ℝ}
  {ω ρ ρ₀ : L → ℝ}

/-- Root identities for the invariant metric and the grading weight. -/
structure GradingRoots (Γ : LongRoots I L) (δ : J → L → ℝ) (β : K → L → ℝ)
    (ω ρ ρ₀ : L → ℝ) (a : ℝ) : Prop where
  ray : DominantRay ω ρ
  perp : ρ₀ ⬝ᵥ ω = 0
  long : ∀ i, Γ.γ i ⬝ᵥ ω = 1
  levi : ∀ j, δ j ⬝ᵥ ω = 0
  positive : ∀ j, β j ⬝ᵥ ω = 1
  integral : ∀ i j, ∃ n : ℕ, Γ.γ i ⬝ᵥ β j = n
  contained : ∀ i, ∃ j, β j = Γ.γ i
  killing : ∀ u v, a*(u ⬝ᵥ v) = leviKilling δ u v + 2*∑ j, (β j ⬝ᵥ u)*(β j ⬝ᵥ v)

def branchWeight (Γ : LongRoots I L) (ω : L → ℝ) (s : ℝ) (m : I → ℕ) :=
  leviWeight Γ ω s (fun i => m i)

/-- Each projection has the stated grade and Levi Casimir eigenvalues.
The last Casimir uses the Levi Killing form on the weight space. -/
structure LeviBranch (A : Rep S.𝔤 α) (B : Rep S.𝔤 (Fin N)) (x : Fin N → ℝ)
    (s : ℝ) (Γ : LongRoots I L) (δ : J → L → ℝ) (ω ρ₀ : L → ℝ)
    (R : Type) [Fintype R] where
  m : R → I → ℕ
  P : R → Matrix α α ℂ
  herm : ∀ j, (P j)ᴴ=P j
  idem : ∀ j, P j*P j=P j
  total : ∑ j, P j=1
  grade : ∀ j, A.act x*P j = ((ω ⬝ᵥ branchWeight Γ ω s (m j):ℝ):ℂ) • P j
  metric : ∀ j, quadratic A (zeroMetric B x)*P j =
    (rootCasimir ρ₀ (branchWeight Γ ω s (m j)):ℂ) • P j
  killing : ∀ j, quadratic A (zeroKilling B x)*P j =
    (leviCasimir δ ρ₀ (branchWeight Γ ω s (m j)):ℂ) • P j

namespace LeviBranch

variable (D : LeviBranch A B x s Γ δ ω ρ₀ R)

lemma mass (U : Matrix α α ℂ) : ∑ j, hn (D.P j * U)^2 = hn U^2 := by
  have ht (j : R) : hn (D.P j * U)^2 = ip U (D.P j * U) := by
    rw [← ip_self,ip_left,D.herm,← Matrix.mul_assoc,D.idem]
  simp_rw [ht]
  rw [← ip_sum',← Finset.sum_mul,D.total,Matrix.one_mul,ip_self]

lemma diagonal {Z : Matrix α α ℂ} {f : R → ℝ} (hf : ∀ j, Z * D.P j = (f j:ℂ) • D.P j)
    (U : Matrix α α ℂ) :
    ip U (Z*U) = ∑ j, f j * hn (D.P j * U)^2 := by
  have he : Z*U = ∑ j, Z*D.P j*U := by
    rw [← Finset.sum_mul,← Finset.mul_sum,D.total,Matrix.mul_one]
  rw [he,ip_sum']
  refine sum_congr rfl fun j _ => ?_
  rw [hf,smul_mul_assoc,ip_scale',← ip_self,ip_left,D.herm,← Matrix.mul_assoc,D.idem]

lemma eigen (hb : IsAdjoint B) (hw : B.act x*B.act x*B.act x=B.act x)
    (ha : N*A.cT = rootCasimir ρ (s • ω)) (j : R) :
    slice A B (negGrade (B.act x)) s * D.P j =
      (testValue δ ω ρ ρ₀ S.𝔤.Cadj s (branchWeight Γ ω s (D.m j)):ℂ) • D.P j := by
  rw [slice_levi hb A hw,ha,testValue]
  simp only [add_mul,sub_mul,smul_mul_assoc,Matrix.one_mul,D.grade,D.metric,D.killing]
  push_cast
  module

lemma degree_square (hω : x ⬝ᵥ x = ω ⬝ᵥ ω) (hg : ∀ i, Γ.γ i ⬝ᵥ ω = 1)
    (j : R) :
    (degree A s x)ᴴ * degree A s x * D.P j =
      (((∑ i, (D.m j i:ℝ))^2:ℝ):ℂ) • D.P j := by
  have hh : (degree A s x)ᴴ = degree A s x := by
    simp [degree,A.act_herm]
  have ht : degree A s x * D.P j = ((∑ i, (D.m j i:ℝ) : ℝ):ℂ) • D.P j := by
    rw [degree,sub_mul,smul_mul_assoc,Matrix.one_mul,D.grade,branchWeight,
      weight_pair hg,hω,← sub_smul,← Complex.ofReal_sub,sub_sub_cancel]
  rw [hh,Matrix.mul_assoc,ht,mul_smul_comm,ht,smul_smul,Complex.ofReal_pow,sq]

end LeviBranch



def leviRank (_Γ : LongRoots I L) : ℝ := (Fintype.card I + 1:ℝ)

lemma leviRank_pos (Γ : LongRoots I L) : 0 < leviRank Γ := by unfold leviRank; positivity

def leviCost (Γ : LongRoots I L) (δ : J → L → ℝ) (ρ₀ : L → ℝ) (a : ℝ) :=
  leviRank Γ * correctionCost δ Γ ρ₀ a

lemma leviCost_nonneg (Γ : LongRoots I L) (δ : J → L → ℝ) (ρ₀ : L → ℝ) (a : ℝ) :
    0 ≤ leviCost Γ δ ρ₀ a :=
  mul_nonneg (leviRank_pos _).le (sum_nonneg fun _ _ => sq_nonneg _)

theorem levi_lower (G : GradingRoots Γ δ β ω ρ ρ₀ S.𝔤.Cadj)
    (D : LeviBranch A B x s Γ δ ω ρ₀ R) (hb : IsAdjoint B)
    (hw : B.act x*B.act x*B.act x=B.act x)
    (ha : N*A.cT = rootCasimir ρ (s • ω)) (hω : x ⬝ᵥ x = ω ⬝ᵥ ω)
    (hs : 1 ≤ s) (U : Matrix α α ℂ) :
    hn (degree A s x * U)^2 ≤
      leviRank Γ * ip U (slice A B (negGrade (B.act x)) s * U) +
        leviCost Γ δ ρ₀ S.𝔤.Cadj * s * hn U^2 := by
  classical
  rw [← ip_self,ip_left,← Matrix.mul_assoc,D.diagonal (D.degree_square hω G.long),
    D.diagonal (D.eigen hb hw ha),← D.mass U,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have ht := test_lower G.long G.levi G.perp G.ray
    (leviKilling_bound Γ δ β ω S.𝔤.Cadj G.long G.levi G.positive G.integral G.contained G.killing)
    S.𝔤.Cadj_pos hs (fun i => (D.m j i:ℝ)) (fun _ => Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_right ht (sq_nonneg (hn (D.P j * U)))).trans_eq ?_
  unfold leviCost leviRank branchWeight
  ring

end Casimir

end Kpz.ThermalRegister
