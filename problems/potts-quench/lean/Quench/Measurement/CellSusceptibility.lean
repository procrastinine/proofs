module

public import Quench.Measurement.EndInfluence

/-!
# A susceptibility bound on a ring in a nonuniform preparation

There are three inputs. A long enough test block has positive susceptibility
at the reference point. Its conditional mean is obtained from two mixing
transfers. Local fourth moments and the change of law are controlled in
the perturbed state. The constant in the conclusion is independent of the
number of translates of the block.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Discrimination


open MeasureTheory ContinuousLinearMap

variable {Ω G H : Type*} {mΩ : MeasurableSpace Ω} [AddCommGroup G] [Fintype G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {μ : Measure Ω} {ν : G → Measure Ω} {m : G → MeasurableSpace Ω}
  {F : G → ℕ → Ω → ℝ} {v : G → ℝ} {n : ℕ} {r b d C c : ℝ}

/-- Transfer data before the conditional expectation of the whole window
has been estimated. -/
structure Bridge (ν : G → Measure Ω) (m : G → MeasurableSpace Ω) (F : G → ℕ → Ω → ℝ)
    (a : G) (v : G → ℝ) (n : ℕ) (L P R Q : H →L[ℝ] H) (r b d : ℝ) where
  left : Mixing L P r
  right : Mixing R Q r
  fields : ∀ i j, j ∈ range n → MemLp (F i j) 2 (ν i)
  evaluate : ∀ i, H →L[ℝ] Lp ℝ 2 (ν i)
  bounded : ∀ i, ‖evaluate i‖ ≤ b
  insertion : G → ℕ → H
  norm : ∀ i j, j ∈ range n → ‖insertion i j‖ ≤ d * |v (i + j • a)|
  centred : ∀ i j, j ∈ range n → P (Q (insertion i j)) = 0
  formula : ∀ i j (hj : j ∈ range n),
    ((fields i j hj).condExp (m := m i) (by norm_num)).toLp ((ν i)[F i j | m i]) =
      evaluate i ((L^j) ((R^(n-1-j)) (insertion i j)))

def observed (F : G → ℕ → Ω → ℝ) (n : ℕ) (i : G) := ∑ j ∈ range n, F i j

def endCost (ν : G → Measure Ω) (m : G → MeasurableSpace Ω)
    (F : G → ℕ → Ω → ℝ) (n : ℕ) (i : G) :=
  pair (ν i) ((ν i)[observed F n i | m i]) ((ν i)[observed F n i | m i])

variable {L P R Q : H →L[ℝ] H} {a : G} [∀ i, IsFiniteMeasure (ν i)]

omit [Fintype G] in
theorem Bridge.cost (t : Bridge ν m F a v n L P R Q r b d)
    (hr : 0 ≤ r) (h1 : r < 1) (i : G) :
    endCost ν m F n i ≤ 2/(1-r)*(b*d)^2 *
      ∑ j ∈ range n, ends n r j * v (i+j•a)^2 := by
  apply conditional_ends n (fun j => v (i+j•a)) hr h1 (t.fields i)
  intro j hj
  exact bridge_cost t.left t.right hr (t.evaluate i) (t.bounded i)
    (t.insertion i j) (t.norm i j hj) (t.centred i j hj) n j
    ((t.fields i j hj).condExp (by norm_num)) (t.formula i j hj)

/-- The same bound holds with any background obeying the specified moment
bounds. In particular the number of windows does not enter the prefactor. -/
theorem susceptibility [IsFiniteMeasure μ] (t : Bridge ν m F a v n L P R Q r b d)
    (hr : 0 ≤ r) (h1 : r < 1) (hC : 0 < C) (hn : 0 < (n : ℝ))
    (hc : (2/(1-r) * (b*d)^2) * (2/(1-r)) / n < c)
    {D : G → Ω → ℝ}
    (h : ∀ i, Block μ (ν i) (m i) (observed F n i) (D i) (weight n a v i)
      (endCost ν m F n i) c C)
    {u : Ω → ℝ} (hu : MemLp u 2 μ)
    (ht : ∀ i, StronglyMeasurable[m i] (u - observed F n i))
    (ho : ∀ i j, ¬near n a i j →
      StronglyMeasurable[m i] (fluct μ (m j) (observed F n j))) :
    (c - 2/(1-r) * (b*d)^2 * (2/(1-r)) / n)^2 / (2*C) * ∑ i, v i ^ 2 ≤
      pair μ u u :=
  cyclic_variance a v hn hC hr h1 (mul_nonneg
    (div_nonneg (by norm_num) (sub_nonneg.mpr h1.le)) (sq_nonneg _)) hc (t.cost hr h1)
      h hu ht ho

end Quench.Discrimination
end
