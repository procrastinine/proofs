import Kpz.ThermalPressure.Reproduces
import Kpz.ThermalPressure.GreenEstimate
import Kpz.ThermalPressure.WeakCharge

/-!
# A Poisson equation on the real rapidity axis for all rectangles
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


variable {site : RowIndex d} {F G L M : Family d} {D E : ℝ → ℝ}

open ThermalState.Fusion (realPart)

/-- The horizontal contribution comes from F−G, and the vertical one from G.
The contact term is retained exactly at one physical rectangle. -/
def PoissonGreen (site : RowIndex d) (F G : Family d) (D : ℝ → ℝ) : Prop :=
  ∀ i, Reproduces (realPart F i) (realPart (hor (F-G)+ver G) i) (if i = site then D else 0)

namespace PoissonGreen

lemma real_add (F G : Family d) (i : RowIndex d) :
    realPart (F+G) i = realPart F i + realPart G i := by
  funext x
  simp only [ThermalState.Fusion.realPart,Pi.add_apply,Complex.add_re]

lemma add (h : PoissonGreen site F G D) (g : PoissonGreen site L M E) :
    PoissonGreen site (F+L) (G+M) (D+E) := by
  intro i
  rw [add_sub_add_comm,hor_add,ver_add,add_add_add_comm (hor (F-G)),real_add,real_add]
  convert (h i).add (g i) using 1
  split <;> simp

lemma smul (h : PoissonGreen site F G D) (c : ℝ) :
    PoissonGreen site ((c:ℂ) • F) ((c:ℂ) • G) (c • D) := by
  intro i
  have ht (F : Family d) : realPart ((c:ℂ) • F) i = c • realPart F i := by
    funext x
    simp [ThermalState.Fusion.realPart]
  have hu (F : Family d) : hor ((c:ℂ) • F) = (c:ℂ) • hor F := by
    funext j z
    simp [hor,Finset.mul_sum]
  have hv (F : Family d) : ver ((c:ℂ) • F) = (c:ℂ) • ver F := by
    funext j z
    simp [ver,Finset.mul_sum]
  rw [←smul_sub,hu,hv,←smul_add,ht,ht]
  convert (h i).smul c using 1
  split <;> simp

lemma sum {ι : Type} (s : Finset ι) (f g : ι → Family d) (D : ι → ℝ → ℝ)
    (h : ∀ a ∈ s, PoissonGreen site (f a) (g a) (D a)) :
    PoissonGreen site (∑ a ∈ s, f a) (∑ a ∈ s, g a) (∑ a ∈ s, D a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro i
    have h₀ : (hor (0-0)+ver 0 : Family d) = 0 := by funext j z; simp [hor,ver]
    simp only [Finset.sum_empty,h₀,ite_self]
    have he : realPart (0:Family d) i = 0 := by funext x; simp [ThermalState.Fusion.realPart]
    rw [he]
    exact Reproduces.zero
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

lemma charge (h : PoissonGreen site M G D) (hf : OnStrip F)
    (he : ∀ i (u : ℝ), rim F i u = (hor F + L - G : Family d) i u) :
    PoissonGreen site (charge F M) L D := by
  intro i
  have hs : OnStrip (ver F - hor F) := by
    constructor
    · intro j z hz
      exact (Finset.analyticAt_fun_sum (V j) fun l _ => hf.regular l z hz).sub
        (Finset.analyticAt_fun_sum (H j) fun l _ => hf.regular l z hz)
    · intro j
      choose C hC using hf.bounded
      refine ⟨(∑ l ∈ V j, C l) + ∑ l ∈ H j, C l,fun z hz => ?_⟩
      exact (norm_sub_le ..).trans (add_le_add (norm_sum_le_of_le _ fun l _ => hC l z hz)
        (norm_sum_le_of_le _ fun l _ => hC l z hz))
  have h₁ : Reproduces (realPart (ver F-hor F) i) (edgeValue (ver F-hor F) i) 0 :=
    ⟨hs.edge_integrable i, fun x => by rw [hs.extend];simp⟩
  have hh : realPart (hor (ThermalPressure.charge F M-L)+ver L) i =
      edgeValue (ver F-hor F) i + realPart (hor (M-G)+ver G) i := by
    funext u
    have hg := congrArg Complex.re (charge_edge (M:=M) (i:=i) (fun j _ => he j u))
    simp only [ThermalState.Fusion.realPart,Pi.add_apply,edgeValue,rim,tip,Complex.add_re] at hg ⊢
    exact hg.symm
  rw [hh,ThermalPressure.charge,real_add]
  simpa only [zero_add] using h₁.add (h i)

end PoissonGreen

end Kpz.ThermalPressure
