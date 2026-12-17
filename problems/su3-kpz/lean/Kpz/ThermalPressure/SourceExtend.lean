import Kpz.ThermalPressure.WeakSource
import Kpz.Profile.JetKernel

/-!
# Poisson extension of the rational source and its single contact term
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open Jet.Cauchy

lemma strip_atom (x : ℝ) (c : ℂ) {k : ℤ} (hk : 1 ≤ k) :
    Integrable (fun u => Jet.strip (x-u) * (c * edgePair k (1/2) u).re) ∧
    (c * pairPhase ((k:ℝ)/2) x).re =
      (∫ u : ℝ, Jet.strip (x-u) * (c * edgePair k (1/2) u).re) +
      if k = 1 then c.re * (2*π*Jet.strip x) else 0 := by
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have he (u : ℝ) : (c * edgePair k (1/2) u).re =
      c.re * (2*π) * (law (k-1) u + law (k+1) u) := by
    rw [edge_pair u (by linarith) (by linarith),show (2*(1/2):ℝ) = 1 by norm_num,
      ←Complex.ofReal_add,← Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re]
    ring
  have hs := component_step (b:=(k:ℝ)-1) 0 x (by linarith)
  have ht := component_step (b:=(k:ℝ)+1) 0 x (by linarith)
  have hh := relation 0 hk' x
  simp only [component,ite_true,Jet.initial,show (k:ℝ)=1 ↔ k=1 by norm_cast] at hh hs ht
  simp only [he,mul_left_comm (Jet.strip _) (c.re * (2*π)),mul_add (Jet.strip _)]
  refine ⟨(hs.add ht).const_mul _,?_⟩
  rw [phase_law _ _ (by linarith), ←Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,integral_const_mul,integral_add hs ht,hh]
  simp only [Jet.extend,component,ite_true]
  split <;> ring

end Kpz.ThermalPressure
