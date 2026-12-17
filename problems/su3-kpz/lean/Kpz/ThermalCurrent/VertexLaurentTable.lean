import Kpz.ThermalCurrent.VertexLaurentJet

/-!
# Matrices of register coefficients

Products over a fixed physical interval are handled as matrices over
register operators. Entrywise estimates remain uniform because the
physical interval is fixed.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Profile
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent.Laurent

universe u

variable {I : Type u} {α β : I → Type}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] [∀ i, Nonempty (β i)]
    {d N k l n m p : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Lax Kpz.ThermalTransport.Auxiliary

variable {B : ∀ i, Series (α i) d} {M : Exchange α β}
    {X Y Z : Family (Pair α β)} {ε : Scale I}

variable {τ : Scale I} {J : Noise τ β N} {P Q : Data α N}

abbrev Table (α : I → Type) (ι : Type) := Matrix ι ι (Family α)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {A D L : Table α ι} {R S T : Table β ι}
    {U W H : Table (Pair α β) ι}

abbrev earlierTable (β : I → Type) [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] :
    Table α ι →ₐ[ℂ] Table (Pair α β) ι := (left β).mapMatrix

abbrev freshTable (α : I → Type) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] :
    Table β ι →ₐ[ℂ] Table (Pair α β) ι := (right α).mapMatrix

abbrev average : Table (Pair α β) ι →ₗ[ℂ] Table (Pair α β) ι := expect.mapMatrix

lemma earlier_apply (A : Table α ι) (i j : ι) :
    earlierTable β A i j = left β (A i j) := rfl

lemma fresh_apply (R : Table β ι) (i j : ι) :
    freshTable α R i j = right α (R i j) := rfl

lemma average_apply (U : Table (Pair α β) ι) (i j : ι) :
    average U i j = expect (U i j) := rfl

lemma star_apply (R : Table β ι) (i j : ι) : star R i j = dagger (R j i) := rfl

lemma earlier_star (A : Table α ι) : earlierTable β (star A) = star (earlierTable β A) := by
  ext i j : 1
  exact (left_star (A j i)).symm

lemma fresh_star (R : Table β ι) : freshTable α (star R) = star (freshTable α R) := by
  ext i j : 1
  exact (right_star (R j i)).symm

lemma earlier_scale (z : I → ℂ) (A : Table α ι) :
    earlierTable β (z • A) = z • earlierTable β A := by
  ext i j : 1
  exact funext fun t => map_smul (auxHom (α t) (β t)) (z t) (A i j t)

lemma fresh_scale (z : I → ℂ) (R : Table β ι) :
    freshTable α (z • R) = z • freshTable α R := by
  ext i j : 1
  exact funext fun t => map_smul (siteHom (α t) (β t)) (z t) (R i j t)

lemma average_scale (z : I → ℂ) (U : Table (Pair α β) ι) :
    average (z • U) = z • average U := by
  ext i j : 1
  exact expect_scale z (U i j)

lemma average_earlier (A : Table α ι) : average (earlierTable β A) = earlierTable β A := by
  ext i j : 1
  exact expect_old (A i j)

lemma average_left (A : Table α ι) (U : Table (Pair α β) ι) :
    average (earlierTable β A * U) = earlierTable β A * average U := by
  ext i j : 1
  simp only [average_apply,Matrix.mul_apply,earlier_apply,map_sum,expect_left]

lemma average_right (U : Table (Pair α β) ι) (A : Table α ι) :
    average (U * earlierTable β A) = average U * earlierTable β A := by
  ext i j : 1
  simp only [average_apply,Matrix.mul_apply,earlier_apply,map_sum,expect_right]

def TableBound (τ : Scale I) (n : ℕ) (R : Table β ι) := ∀ i j, Bound τ n (R i j)

def Fine (B : ∀ i, Series (α i) d) (τ : Scale I) (k n : ℕ)
    (U : Table (Pair α β) ι) := ∀ i j, Homogeneous B τ k n (U i j)

namespace TableBound

lemma zero : TableBound τ k (0:Table β ι) := fun _ _ => .zero

lemma one : TableBound τ 0 (1:Table β ι) := by
  intro i j
  rw [Matrix.one_apply]
  split
  · exact .one
  exact .zero

lemma add (hr : TableBound τ n R) (hs : TableBound τ n S) : TableBound τ n (R+S) :=
  fun i j => (hr i j).add (hs i j)

lemma sub (hr : TableBound τ n R) (hs : TableBound τ n S) : TableBound τ n (R-S) :=
  fun i j => (hr i j).sub (hs i j)

lemma neg (hr : TableBound τ n R) : TableBound τ n (-R) :=
  fun i j => (hr i j).neg

lemma adj (hr : TableBound τ n R) : TableBound τ n (star R) :=
  fun i j => (hr j i).star

lemma mul (hr : TableBound τ n R) (hs : TableBound τ m S) : TableBound τ (n+m) (R*S) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Bound.sum fun a _ => (hr i a).mul (hs a j)

lemma mono (hr : TableBound τ n R) (hm : m ≤ n) : TableBound τ m R :=
  fun i j => (hr i j).mono hm

lemma scale {z : I → ℂ} (hz : Bound τ m z) (hr : TableBound τ n R) :
    TableBound τ (m+n) (z • R) :=
  fun i j => hz.smul (hr i j)

lemma fresh (hr : TableBound τ n R) : Fine B τ 0 n (freshTable α R) :=
  fun i j => .fresh (hr i j) rfl

end TableBound

namespace Fine

lemma add (hu : Fine B τ k n U) (hw : Fine B τ k n W) : Fine B τ k n (U+W) :=
  fun i j => (hu i j).add (hw i j)

lemma sub (hu : Fine B τ k n U) (hw : Fine B τ k n W) : Fine B τ k n (U-W) :=
  fun i j => (hu i j).sub (hw i j)

lemma neg (hu : Fine B τ k n U) : Fine B τ k n (-U) :=
  fun i j => (hu i j).neg

lemma adj (hu : Fine B τ k n U) : Fine B τ k n (star U) :=
  fun i j => (hu j i).star

lemma mul (hu : Fine B τ k n U) (hw : Fine B τ l m W) : Fine B τ (k+l) (n+m) (U*W) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Expansion.sum fun a _ => (hu i a).product (hw a j)

lemma mono (hu : Fine B τ k n U) (hm : m ≤ n) : Fine B τ k m U :=
  fun i j => (hu i j).weaken hm

lemma avg (hu : Fine B τ k n U) : Fine B τ k n (average U) :=
  fun i j => (hu i j).expectation

lemma scale {z : I → ℂ} (hz : Bound τ m z) (hu : Fine B τ k n U) :
    Fine B τ k (m+n) (z • U) :=
  fun i j => Expansion.scale hz (hu i j)

lemma const (z : ℂ) (hu : Fine B τ k n U) : Fine B τ k n (z • U) := by
  have h : (fun _ : I => z) • U = z • U := rfl
  rw [←h]
  exact (hu.scale (Bound.const z)).mono (by omega)

end Fine
end Kpz.ThermalCurrent.Laurent
