import Kpz.ThermalRegister.CutPrimitiveWindow
import Kpz.ThermalTransport.Density

/-!
# A primitive for the difference between the averaged and physical currents

As the open intervals grow, the first weighted averages converge in
the graph norm of the thermal generator. On each exterior bond only
the difference with the previous radius contributes, and this tends
to zero by convergence of the averages themselves.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace GibbsLimit

open Kpz.Singlet Filter
open scoped Topology

variable [NeZero d] {η : Bond d} {β : ℝ} (G : GibbsLimit η β)

lemma primitive_limit (J : Obs d 2) :
    Tendsto (fun n => G.form.embed (primitiveBox η β J n)) atTop
      (𝓝 ((-(β:ℂ)) • G.sourceLimit J UnitWeight.first)) := by
  simp only [primitiveBox,map_smul]
  exact (G.source_limit J UnitWeight.first).const_smul _

lemma primitive_ends (J : Obs d 2) :
    Tendsto (fun n => G.form.embed (Boundary.ends η (n+1) (primitiveBox η β J (n+1))))
      atTop (𝓝 0) := by
  have h := G.primitive_limit J
  have he := G.ends_tendsto_zero (fun n => primitiveBox η β J (n+1) - primitiveBox η β J n)
    (by simpa only [Function.comp_def,map_sub,sub_self] using
      (h.comp (tendsto_add_atTop_nat 1)).sub h)
  have hz (n : ℕ) : Boundary.ends η (n+1) (primitiveBox η β J n) = 0 :=
    ends_inner η ((source_support η β J firstWeight n).smul _)
  simpa only [map_sub,hz,sub_zero] using he

theorem source_primitive (J : Obs d 2) :
    IsGen G.form.U ((-(β:ℂ)) • G.sourceLimit J UnitWeight.first)
      (G.sourceLimit J UnitWeight.one - G.form.embed (pairVector J)) := by
  refine IsGen.of_tendsto G.form.group G.form.dense_gen
    (fun n => G.form.isGen (primitiveBox η β J (n+1)))
    ((G.primitive_limit J).comp (tendsto_add_atTop_nat 1)) ?_
  simp only [primitive_derivation η β J (Nat.succ_pos _),map_add,map_sub]
  simpa only [Function.comp_def,add_zero] using
    (((G.source_limit J UnitWeight.one).comp (tendsto_add_atTop_nat 1)).sub_const
      (G.form.embed (pairVector J))).add (G.primitive_ends J)

theorem current_primitive (q : One d) :
    IsGen G.form.U (G.currentPrimitive q)
      (G.averagedCurrent q - G.form.embed (spinCurrent η q)) :=
  G.source_primitive (η.jcur2 q)

end GibbsLimit
end Kpz.ThermalTransport
