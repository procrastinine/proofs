import Kpz.ThermalCurrent.VertexScaledPair
import Kpz.ThermalCurrent.VertexDividedNorm
import Kpz.ThermalCurrent.VertexLoss

/-!
# Sparse estimates for polynomial gates

The zero-rapidity gate may resolve several eigenvalues of the
coupling. A polynomial with bounded coefficients suffices for
the full argument, since the divided difference leaves a single
commutator with the normalized pair of spins.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace Sparse

variable {R : Gate α d} {E S U : Finset (Fin n)} {i : Fin n}
    {X : Obs d n} {Y : Joint α d n}

variable {s B : ℝ} {L : ℕ} {c : ℕ → ℂ}
variable [Nonempty α] [NeZero d]

def polyCost (V : Rep G (Fin d)) (B : ℝ) (L : ℕ) : ℝ :=
  (d:ℝ) * Turn.cost V * dividedCost B L

omit [NeZero d] in
theorem polyCost_nonneg (V : Rep G (Fin d)) (hb : 0 ≤ B) (L : ℕ) :
    0 ≤ polyCost V B L :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Turn.cost_nonneg V)) (dividedCost_nonneg hb L)

theorem polynomial_comm (hs : 0 < s) (hb : ‖scaledPair A V s‖ ≤ B)
    (hc : ∀ j ∈ range (L+1), ‖c j‖ ≤ B)
    (hp : R.R = ∑ j ∈ range (L+1), c j • (scaledPair A V s)^j) (i : Fin n) :
    CommBounds R A V (polyCost V B L / s) i := by
  have h : R.Rg i = ∑ j ∈ range (L+1), c j • (thA i (scaledPair A V s))^j := by
    change thA i R.R = _
    rw [hp]
    simp only [map_sum,map_smul,map_pow]
  have hl := scaledPair_linear A V s n
  have hB := (norm_nonneg _).trans hb
  have hu : ‖(s:ℂ)⁻¹‖ = s⁻¹ := by
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
  constructor
  · intro D M Y hy hf
    rw [comm_polynomial h]
    refine ((hl.create hf hy).divided hB (scaledPair_power hb i) hc).mono le_rfl ?_
    have hm := hy.nonneg
    have hd := hy.radius
    have hc' := Turn.cost_nonneg V
    have hL := dividedCost_nonneg hB L
    have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
    rw [hu,polyCost]
    calc _ = 1 * (Turn.cost V * dividedCost B L / s * D * M) := by ring
         _ ≤ (d:ℝ) * (Turn.cost V * dividedCost B L / s * D * M) :=
            mul_le_mul_of_nonneg_right hd' (by positivity)
         _ = _ := by ring
  · intro D M Y hy
    rw [divided_comm h]
    refine (hl.erase i (hy.divided hB (scaledPair_power hb i) hc)).mono le_rfl ?_
    rw [hu,polyCost]
    exact le_of_eq (by ring)

theorem polynomial_rules (hr : Rotates R A V) (hu : Turn.Valid R.R)
    (hs : 0 < s) (hb : ‖scaledPair A V s‖ ≤ B)
    (hp : ∃ c : ℕ → ℂ, (∀ j ∈ range (L+1), ‖c j‖ ≤ B) ∧
      R.R = ∑ j ∈ range (L+1), c j • (scaledPair A V s)^j) :
    Rules R A (4 * deg V) (polyCost V B L / s) := by
  obtain ⟨c,hc,he⟩ := hp
  have hB := (norm_nonneg _).trans hb
  refine comm_rules hr (div_nonneg (polyCost_nonneg V hB L) hs.le) ?_
    (polynomial_comm hs hb hc he)
  intro n i
  refine ⟨?_,(R.Rg_unitary i).1⟩
  change (thA i R.R)ᴴ = -(thA i R.R)
  rw [← thA_conjTranspose,hu.1,map_neg]

end Sparse
end Kpz.ThermalCurrent
