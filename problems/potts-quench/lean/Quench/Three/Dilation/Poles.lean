module

public import Quench.Three.Dilation.Projection
public import Quench.Three.Dilation.Factors

/-!
# Vacuum and charged exponents

The central polynomial depends on the translation phase. Its roots
in the vacuum component and the lightest charged component differ.
Here the logarithms of their roots are fixed modulo four.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic.Dilation

open Complex FourPhase
open scoped Real

private theorem inv_phase (k : ℤ) : (Modular.phase k)⁻¹ = Modular.phase (-k) := by
  rw [Modular.phase,Modular.phase,Int.cast_neg,neg_div,neg_mul,exp_neg]

private theorem neg_phase (k : ℤ) : -Modular.phase k = Modular.phase (15+k) := by
  rw [Modular.phase_add,Modular.phase_half,neg_one_mul]

private theorem fit {k : ℤ} {b : ℝ} (n : ℤ)
    (h : b*15 = -2*((k:ℝ)-30*n)) : Modular.phase k = phase b := by
  have e := Modular.phase_eq.mpr (by use n; ring : ∃ j : ℤ, k = k-30*n+30*j)
  rw [e,Modular.phase,phase]
  push_cast
  have h' := congrArg Complex.ofReal h
  push_cast at h'
  congr 1
  linear_combination π*I/30 * h'

private theorem z_eq (i : Index) : Modular.phases.z i = Modular.phase (Modular.number i) := rfl

theorem vacuum_roots :
    Central.roots Modular.phases 0 1 2 3 =
      [0,2,-16/15,4/15,16/15,2,2,-6/5,4/5].map phase := by
  simp only [Central.roots,z_eq,inv_phase,← Modular.phase_add,Modular.phase_pow,neg_phase,
    List.map_cons,List.map_nil,List.cons.injEq,and_true]
  rw [← Modular.phase_half,← Modular.phase_zero]
  refine ⟨fit 0 ?_,fit 1 ?_,fit (-1) ?_,fit 0 ?_,fit (-1) ?_,
    fit 2 ?_,fit 1 ?_,fit 2 ?_,fit 0 ?_⟩ <;> norm_num [Modular.number]

theorem charged_roots :
    Central.roots Modular.phases 2 0 1 3 =
      [0,2,-4/15,-16/15,16/15,2,6/5,2,-4/5].map phase := by
  simp only [Central.roots,z_eq,inv_phase,← Modular.phase_add,Modular.phase_pow,neg_phase,
    List.map_cons,List.map_nil,List.cons.injEq,and_true]
  rw [← Modular.phase_half,← Modular.phase_zero]
  refine ⟨fit 0 ?_,fit 1 ?_,fit 0 ?_,fit (-1) ?_,fit (-1) ?_,
    fit 1 ?_,fit 2 ?_,fit 3 ?_,fit 0 ?_⟩ <;> norm_num [Modular.number]

theorem Equations.vacuum (H : Equations) (z w : Temp) :
    shifts [0,2,-16/15,4/15,16/15,2,2,-6/5,4/5] (fun r => H.part 0 r z w) = 0 :=
  H.annihilated w z (by decide : Four 0 1 2 3) vacuum_roots

theorem Equations.charged (H : Equations) (z w : Temp) :
    shifts [0,2,-4/15,-16/15,16/15,2,6/5,2,-4/5] (fun r => H.part 2 r z w) = 0 :=
  H.annihilated w z (by decide : Four 2 0 1 3) charged_roots

end Quench.Potts.Three.Magnetic.Dilation
