module

public import Kpz.Profile.WaveSquareCauchyMultiplier
public import Kpz.Profile.WaveSquareTrace
public import Kpz.Profile.WaveSquareObservables

/-!
# Partial trace of a conjugated sign operator

The colour trace of the conjugation has a scalar kernel. Its regular
part is the divided difference of the trace of the relative loop.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.Circle

open Schur Square.Cauchy
open Kernels

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

namespace Symbol

variable {n : ℕ}

abbrev Table (n : ℕ) := Colours n Symbol

def applyMatrix : Table n →ₐ[ℂ] Colours n (Op Space) := multiplier.mapMatrix

def value (x : Point) : Table n →ₐ[ℂ] Disk.MatrixAt n :=
  (ContinuousMap.evalAlgHom ℂ ℂ x).mapMatrix

lemma value_apply (x : Point) (A : Table n) (i j : Fin n) :
    value x A i j = A i j x := rfl

lemma applyMatrix_apply (A : Table n) (i j : Fin n) : applyMatrix A i j = multiplier (A i j) := rfl

lemma ext_value {A B : Table n} (h : ∀ x, value x A = value x B) : A = B := by
  ext i j x
  exact congrArg (fun M => M i j) (h x)

variable {K₀ : Op Space} (hk : ∀ i : ℤ, K₀ (basis i) = if 0 ≤ i then basis i else -(basis i))
  {F G : Table n} {g : ℂ × ℂ → ℂ}

def aggregate (G : Table n) (a : Colours n Kernels) : Kernels :=
  (n:ℂ)⁻¹ • ∑ i, ∑ j, output (G i j) (a j i)

lemma aggregate_value (a : Colours n Kernels)
    (ha : ∀ i j x y, (mode 1 y - mode 1 x) * a i j (x,y) =
      2 * mode 1 y * (F i j y - F i j x))
    (h : DifferentiableOn ℂ g nonzero)
    (hg : ∀ x y, g (mode 1 x,mode 1 y) = normalized (value x G * value y F)) :
    aggregate G a = correction h := by
  apply Kernels.unique
  intro x y
  rw [correction_value,hg,hg]
  simp only [aggregate,ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.sum_apply,output,
    ContinuousMap.coe_mk,normalized,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,value_apply]
  rw [← mul_sub,← Finset.sum_sub_distrib,mul_left_comm _ (n:ℂ)⁻¹,mul_left_comm _ (n:ℂ)⁻¹]
  congr 1
  simp only [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm,ha,← mul_sub,mul_left_comm]

include hk

lemma oblique [NeZero n] (hgf : G * F = 1)
    (hF : ∀ i j, ∃ f : ℂ × ℂ → ℂ, DifferentiableOn ℂ f nonzero ∧
      ∀ x y, f (mode 1 x,mode 1 y) = F i j y)
    (h : DifferentiableOn ℂ g nonzero)
    (hg : ∀ x y, g (mode 1 x,mode 1 y) = normalized (value x G * value y F)) :
    av (applyMatrix G * block n K₀ * applyMatrix F) = K₀ + operator (correction h) := by
  choose f hf he using hF
  let a : Colours n Kernels := Matrix.of fun i j => correction (hf i j)
  have ha (i j : Fin n) (x y : Point) :
      (mode 1 y - mode 1 x) * a i j (x,y) =
        2 * mode 1 y * (F i j y - F i j x) := by
    simp only [a,of_apply,correction_value,he]
  rw [← aggregate_value a ha h hg,← sub_eq_iff_eq_add',← av_block (d:=n) K₀]
  have hs : applyMatrix G * block n K₀ * applyMatrix F - block n K₀ =
      applyMatrix G * bracket (block n K₀) (applyMatrix F) := by
    rw [bracket,mul_sub,← mul_assoc,← mul_assoc,← map_mul,hgf,map_one,one_mul]
  have heq (i j : Fin n) : bracket (block n K₀) (applyMatrix F) i j = operator (a i j) := by
    rw [bracket,Matrix.sub_apply,block_left,block_right,applyMatrix_apply]
    exact commutator hk _ _ (ha i j)
  rw [← map_sub,av_block,hs]
  simp only [av_apply,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,heq,applyMatrix_apply,aggregate,
    map_smul,map_sum,operator_output]

end Symbol

end Kpz.Profile.UniformColour.Certificate.Square.Circle
