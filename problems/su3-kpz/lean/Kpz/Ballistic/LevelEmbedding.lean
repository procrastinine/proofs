import Kpz.Ballistic.LevelPath
import Kpz.Ballistic.Generators
import Kpz.ThermalCurrent.VertexQuadraticAssembly

/-!
# Spectra of the full register and its levels

The canonical inclusions intertwine each spin and therefore each field.
Every simultaneous eigenvalue pair occurs on some level, and a pair
on any level is also present in the whole register.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

open Kpz.Yangian Kpz.ThermalOrder Kpz.ThermalCurrent.Reduction

variable {N d m : ℕ} {𝔤 : LieAlg N} {V : Rep 𝔤 (Fin d)}
    {D : Rep 𝔤 (Fin m)} {p q : Fin N → ℝ}

namespace Gaps
open Kpz.ThermalCurrent.ShortRoot

variable {h c C : ℝ} (T : Ladder V h) {s j : ℕ}

lemma put_combination (s j : ℕ) (p : Fin N → ℝ) :
    combination (T.register s).T p * (T.slices s).put j =
      (T.slices s).put j * (T.A j).act p := by
  rw [combination,Matrix.sum_mul,Rep.act,Matrix.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.smul_mul,Matrix.mul_smul]
  exact congrArg ((p a:ℂ) • ·) ((T.slices s).total_put T.A a j)

def allLevels (s : ℕ) : Generators 𝔤 (T.Carrier s) where
  T := (T.register s).T
  herm := (T.register s).hermT
  bracket := by
    intro a v
    apply (T.slices s).ext_right
    intro j _
    rw [Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc (combination _ v),
      put_combination,put_combination,← Matrix.mul_assoc,← Matrix.mul_assoc (combination _ v),
      put_combination,put_combination,Matrix.mul_assoc,Matrix.mul_assoc _ ((T.A j).act v),
      ← Matrix.mul_sub,act_bracket,Matrix.smul_mul,put_combination,Matrix.mul_smul]

lemma put (s j : ℕ) (p : Fin N → ℝ) :
    (allLevels T s).act p * (T.slices s).put j =
      (T.slices s).put j * (T.A j).act p := put_combination T s j p

lemma take (s j : ℕ) (p : Fin N → ℝ) :
    ((T.slices s).put j)ᴴ * (allLevels T s).act p =
      (T.A j).act p * ((T.slices s).put j)ᴴ := by
  simpa only [conjTranspose_mul,Generators.act_herm,Rep.act_herm] using
    congrArg Matrix.conjTranspose (put T s j p)

variable {I : ℕ → Type} [∀ j, Fintype (I j)]
    (R : ∀ j, Resolution (two ((T.A j).act p) ((T.A j).act q)) (I j))
variable {J : Type} [Fintype J]
    (S : Resolution (two ((allLevels T s).act p) ((allLevels T s).act q)) J)

lemma some_level (u : J) :
    ∃ j ≤ s, ∃ k : I j, ∀ b, S.value u b = (R j).value k b := by
  have hu : ∃ j ≤ s, ((T.slices s).put j)ᴴ * S.P u ≠ 0 := by
    by_contra! hh
    apply (S.block u).nonzero
    apply (T.slices s).ext_left
    exact fun j hj => by rw [hh j hj,Matrix.mul_zero]
  obtain ⟨j,hj,he⟩ := hu
  obtain ⟨k,hk⟩ := hit (R j) he
  refine ⟨j,hj,k,fun b => (identify (R j) k b ?_ hk).symm⟩
  cases b
  · simp only [two,Bool.false_eq_true,↓reduceIte]
    rw [← Matrix.mul_assoc,← take,Matrix.mul_assoc,show (allLevels T s).act p * S.P u = _ from S.eigen u false,Matrix.mul_smul]
  · simp only [two,↓reduceIte]
    rw [← Matrix.mul_assoc,← take,Matrix.mul_assoc,show (allLevels T s).act q * S.P u = _ from S.eigen u true,Matrix.mul_smul]

lemma on_level (hjs : j ≤ s) (i : I j) :
    ∃ u : J, ∀ b, S.value u b = (R j).value i b := by
  have hu : (T.slices s).put j * (R j).P i ≠ 0 := by
    intro hz
    have he := congrArg (fun Y : Matrix (T.Carrier s) (T.base j) ℂ =>
      ((T.slices s).put j)ᴴ * Y) hz
    rw [← Matrix.mul_assoc,(T.slices s).iso j hjs,Matrix.one_mul,Matrix.mul_zero] at he
    exact ((R j).block i).nonzero he
  obtain ⟨u,he⟩ := hit S hu
  refine ⟨u,fun b => identify S u b ?_ he⟩
  cases b
  · simp only [two,Bool.false_eq_true,↓reduceIte]
    rw [← Matrix.mul_assoc,put,Matrix.mul_assoc,show (T.A j).act p * (R j).P i = _ from (R j).eigen i false,Matrix.mul_smul]
  · simp only [two,↓reduceIte]
    rw [← Matrix.mul_assoc,put,Matrix.mul_assoc,show (T.A j).act q * (R j).P i = _ from (R j).eigen i true,Matrix.mul_smul]

end Gaps

end Kpz.Ballistic
