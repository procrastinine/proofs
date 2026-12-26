import Kpz.Ballistic.LevelChange
import Kpz.ThermalCurrent.VertexQuadraticWeights

/-!
# Paths between levels in a quadratic register

Every weight in a higher level can be joined to one in any lower
level. Both the field and the charge change by at most a constant
per step.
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

def height (p : Fin N → ℝ) (j : ℕ) := peak ((T.A j).act p)

def Separated (p : Fin N → ℝ) (c : ℝ) (s : ℕ) :=
  ∀ j ≤ s, c * ((s:ℝ) - j) ≤ height T p s - height T p j

variable {I : ℕ → Type} [∀ j, Fintype (I j)]
    (R : ∀ j, Resolution (two ((T.A j).act p) ((T.A j).act q)) (I j))

lemma descend (hjs : j ≤ s) (i : I s) :
    ∃ k : I j, |(R s).value i false - (R j).value k false| ≤ changeBound 𝔤 p * (s-j:ℝ) ∧
      |(R s).value i true - (R j).value k true| ≤ changeBound 𝔤 q * (s-j:ℝ) := by
  induction s, hjs using Nat.le_induction with
  | base => exact ⟨i,by simp⟩
  | succ s _ ih =>
    obtain ⟨l,hp,hq⟩ := connect (T.step s) (R s) (R (s+1)) i
    obtain ⟨k,hp',hq'⟩ := ih l
    refine ⟨k,?_,?_⟩
    · refine (abs_sub_le _ ((R s).value l false) _).trans ((add_le_add hp hp').trans_eq ?_)
      push_cast
      ring
    · refine (abs_sub_le _ ((R s).value l true) _).trans ((add_le_add hq hq').trans_eq ?_)
      push_cast
      ring

lemma tower_deficit (hc : 0 < c) (hC : 0 < C) (hs : Splits 𝔤 p q C)
    (hh : Separated T p c s) (i : I s) (hi : (R s).value i false = height T p s)
    (hjs : j ≤ s) (k : I j) :
    |(R j).value k true - (R s).value i true| ≤
      ((changeBound 𝔤 q + C * changeBound 𝔤 p) / c + C) *
        (height T p s - (R j).value k false) := by
  obtain ⟨l,hp,hq⟩ := descend T R hjs i
  obtain ⟨u,hu⟩ := at_peak (R j)
  have hm : ∀ v, (R j).value v false ≤ (R j).value u false := by
    rw [hu]; exact le_peak (R j)
  have hk := deficit (R j) hs u hm k
  have hl := deficit (R j) hs u hm l
  change (R j).value u false = height T p j at hu
  rw [hu] at hk hl
  have hj := hh j hjs
  have hw : height T p j ≤ height T p s :=
    sub_nonneg.mp ((mul_nonneg hc.le (sub_nonneg.mpr (by exact_mod_cast hjs))).trans hj)
  have hv : (R j).value k false ≤ height T p j := le_peak (R j) k
  have hf := (le_abs_self _).trans hp
  rw [hi] at hf
  rw [add_mul]
  have hd : (changeBound 𝔤 q + C * changeBound 𝔤 p) * (s-j:ℝ) ≤
      (changeBound 𝔤 q + C * changeBound 𝔤 p) / c *
        (height T p s - (R j).value k false) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc,mul_assoc,mul_comm _ c]
    exact mul_le_mul_of_nonneg_left (by linarith)
      (add_nonneg (changeBound_nonneg _ _) (mul_nonneg hC.le (changeBound_nonneg _ _)))
  refine (abs_sub_le _ ((R j).value u true) _).trans ?_
  rw [abs_sub_comm ((R j).value u true)]
  refine (add_le_add hk ((abs_sub_le _ ((R j).value l true) _).trans
    (add_le_add hq hl))).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hw hC.le,mul_le_mul_of_nonneg_left hf hC.le]

end Gaps

end Kpz.Ballistic
