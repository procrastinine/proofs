module

public import Mbl.Counting.QuasimodeKernel
public import Mbl.Counting.QuasimodeOffset
public import Mbl.Counting.QuasimodeSelect

/-!
# Choosing the energy bins

A width of 2η suffices for an energy residual of η when the labels
are the bin midpoints. Refine each bin by total charge. A measurement
commuting with that charge loses no spectral weight at the refinement.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting

open Matrix Finset Mbl.TraceBasis Mbl.Memory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {K I : Type*} [Fintype K] [DecidableEq K] [Fintype I]
    {P : I → Matrix K K ℂ} {H Q U : Matrix K K ℂ} {E c : K → ℝ}
    {T η : ℝ}

/-- The energy bin index paired with the exact total charge. -/
def energyBin (E c : K → ℝ) (η u : ℝ) :=
  Set.rangeFactorization (fun i => (bin (2*η) u (E i), c i))

omit [Fintype K] [DecidableEq K] in
lemma energyBin_eq (E c : K → ℝ) (η u : ℝ) (i j : K) :
    energyBin E c η u i = energyBin E c η u j ↔
    bin (2*η) u (E i) = bin (2*η) u (E j) ∧ c i = c j := by
  rw [energyBin, Subtype.ext_iff]
  exact Prod.mk.injEq _ _ _ _ |>.to_iff

/-- Label every column by the midpoint of its energy interval. -/
def binCenter (E : K → ℝ) (η u : ℝ) (i : K) :=
  u + (bin (2*η) u (E i) : ℝ) * (2*η) + η

omit [Fintype K] [DecidableEq K] in
theorem binCenter_distance (hη : 0 < η) {u : ℝ} {i j : K}
    (h : energyBin E c η u i = energyBin E c η u j) :
    |E i - binCenter E η u j| ≤ η := by
  have h₂ : 0 < 2*η := by positivity
  rw [binCenter, ← ((energyBin_eq _ _ _ _ _ _).mp h).1, bin, abs_le]
  constructor
  · linarith [(le_div_iff₀ h₂).mp (Int.floor_le ((E i-u)/(2*η)))]
  · linarith [(div_lt_iff₀ h₂).mp (Int.lt_floor_add_one ((E i-u)/(2*η)))]

private def weighted (A : I → Matrix K K ℂ) (E : K → ℝ) (T : ℝ) (a : K × I × K) :=
  spectralWeight A a * energyKernel T (E a.1 - E a.2.2)

private theorem weighted_first [Nonempty K] (hp : Projective P)
    (hU : U ∈ unitary (Matrix K K ℂ)) (E : K → ℝ) (hT : 0 < T) :
    ∑ a : K × I × K, weighted (fun m => coords U (P m)) E T a *
      |E a.2.2 - E a.1| ≤ 2/T := by
  have he : ∑ a, spectralWeight (fun m => coords U (P m)) a * (2/T) = 2/T := by
    rw [← Finset.sum_mul, spectralWeight_total hp hU, one_mul]
  refine le_trans (sum_le_sum fun a _ => ?_) he.le
  rw [weighted, mul_assoc, abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (energyKernel_first hT _) (spectralWeight_nonneg _ _)

private theorem refined_weight (hU : U ∈ unitary (Matrix K K ℂ))
    (hc : coords U Q = realDiag c) (hQ : ∀ i, Commute Q (P i))
    (E : K → ℝ) (η u : ℝ) (hT : 0 < T) :
    (∑ a : K × I × K, if bin (2*η) u (E a.2.2) = bin (2*η) u (E a.1)
       then weighted (fun m => coords U (P m)) E T a else 0) ≤
      keptMass (fun m => coords U (P m)) (energyBin E c η u) := by
  simp only [Fintype.sum_prod_type, keptMass, kept, Finset.sum_div]
  refine sum_le_sum fun i _ => sum_le_sum fun m _ => sum_le_sum fun j _ => ?_
  by_cases hb : bin (2*η) u (E j) = bin (2*η) u (E i)
  · rw [ite_eq_left hb]
    by_cases hq : c j = c i
    · rw [ite_eq_left ((energyBin_eq _ _ _ _ _ _).mpr ⟨hb, hq⟩)]
      exact mul_le_of_le_one_right (spectralWeight_nonneg _ _) (energyKernel_le hT _)
    · have hz := coords_zero_of_commute hU hc (hQ m) (Ne.symm hq)
      simp [weighted, spectralWeight, hz]
  · rw [ite_eq_right hb, ite_eq_right (fun h => hb ((energyBin_eq _ _ _ _ _ _).mp h).1),
      zero_div]

/-- For a suitable common offset of the energy bins, the unweighted
mass retained inside them dominates the triangular return probability
up to the first-moment cost of the energy kernel. -/
theorem energy_offset [Nonempty K] (hH : H.IsHermitian) (hp : Projective P)
    (hU : U ∈ unitary (Matrix K K ℂ)) (he : coords U H = realDiag E)
    (hc : coords U Q = realDiag c) (hQ : ∀ i, Commute Q (P i))
    (hT : 0 < T) (hη : 0 < η) :
    ∃ u : ℝ, triangular (returnProb P H) T - 1/(T*η) ≤
      keptMass (fun m => coords U (P m)) (energyBin E c η u) := by
  let A := fun m => coords U (P m)
  have h₂ : 0 < 2*η := by positivity
  obtain ⟨u,hu⟩ := weighted_offset h₂ (fun a : K × I × K => E a.2.2)
    (fun a => E a.1) (weighted A E T)
    (fun a => mul_nonneg (spectralWeight_nonneg A a) (energyKernel_nonneg _ _))
  refine ⟨u, le_trans ?_ (hu.trans (refined_weight hU hc hQ E η u hT))⟩
  rw [spectral_return hH hp hU he]
  refine sub_le_sub le_rfl ((div_le_div_of_nonneg_right (weighted_first hp hU E hT) h₂.le).trans_eq ?_)
  field_simp

end Mbl.Counting
