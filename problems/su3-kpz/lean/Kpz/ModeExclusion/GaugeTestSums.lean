import Kpz.Profile.ScatterGaugeChainTests

/-!
# Two ways of taking differences in the cut table

The observations take the difference across a spatial cell. The rotation
takes the difference between the two time slices at a fixed cut.
-/
noncomputable section
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge.Chain
open Scatter Cut

variable {d n j : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {α β : Type} [Fintype α] [Fintype β]
  [DecidableEq α] [DecidableEq β] {R K ε N s : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]

variable {γ : Type} [Fintype γ]

def four (V : γ → γ → ℝ) (x y z w : γ) :=
  (V x w + V y z - V x z - V y w)/2

def Across (a : γ → ℝ) (b : Fin j → ℝ) (x y : Fin j → γ) :=
  ∀ f : γ → ℝ, (∑ i, a i * f i) = ∑ i, b i * (f (x i) - f (y i))

lemma Across.expand {a b : γ → ℝ} {u v : Fin j → ℝ}
    {x y z w : Fin j → γ} (ha : Across a u x y) (hb : Across b v z w)
    (V : γ → γ → ℝ) :
    polarized a b V = ∑ i, ∑ l, u i * v l * four V (x i) (y i) (z l) (w l) := by
  rw [polarized,ha,← Finset.sum_neg_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [hb,hb,← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_neg_distrib,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro l _
  unfold four
  ring

lemma across_test (u : Fin j → ℝ) (t : Bool) (R : ℝ) :
    Across (test R t u) (fun i => u i / R) (fun i => (t,false,i)) (fun i => (t,true,i)) := by
  intro f
  cases t <;> simp [test,Fintype.sum_prod_type,neg_div,mul_sub,Finset.sum_sub_distrib] <;> ring

lemma across_turn (R : ℝ) :
    Across (turnTest (j:=j) R) (fun _ => R / (j:ℝ)) (fun i => (true,false,i))
      (fun i => (false,false,i)) := by
  intro f
  simp [turnTest,Fintype.sum_prod_type,neg_div,mul_sub,Finset.sum_sub_distrib]
  ring

end Kpz.Profile.Gauge.Chain

