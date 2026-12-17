import Kpz.ThermalCurrent.VertexPowerNilpotent
import Kpz.ThermalCurrent.VertexGaps

/-!
# Root data for powers of an auxiliary representation

Fix a positive system and its half sum. A highest column at each
width determines both the quadratic growth of the trace coefficient
and a polynomial bound for the number of auxiliary states.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Filter

variable {I J : Type} [Fintype I] [Fintype J] {K : ℕ}
    {R : RootBasis V I J} {x : Matrix (Fin d) Unit ℂ} {ν : I → ℝ}

variable {ρ ω : I → ℝ} {w : J → I → ℝ}

structure RootFrame (R : RootBasis V I J) (ρ : I → ℝ) : Prop where
  faithful : ∀ j, R.E j ≠ 0
  distinct : Function.Injective R.rootWeight
  chamber : ∃ u, ∀ j, 0 < R.values u j
  short : ∀ j, R.rootWeight j ⬝ᵥ R.rootWeight j ≤ 2
  half : (∑ j, R.rootWeight j) = (2:ℝ) • ρ

namespace RootFrame

variable [Nonempty J] (D : RootFrame R ρ)
include D

theorem positive : 0 < V.cT := by
  obtain ⟨u,hu⟩ := D.chamber
  obtain ⟨j⟩ := ‹Nonempty J›
  have hh := PowerWords.trace_root D.faithful D.distinct hu j
  rw [RootBrackets.F] at hh
  have hp := re_ntr_conjTranspose_mul_self_pos _ (D.faithful j)
  rwa [hh,Complex.ofReal_re] at hp

theorem coroot (j : J) :
    adM (R.E j) (R.F j) = R.linearH (R.rootWeight j) := by
  obtain ⟨u,hu⟩ := D.chamber
  exact PowerWords.coroot D.faithful D.distinct hu D.positive.ne' j

theorem casimir [NeZero d] (hx : R.HighestColumn ν x) : (N:ℝ)*V.cT = rootCasimir ρ ν := by
  obtain ⟨u,hu⟩ := D.chamber
  exact PowerWords.casimir hx D.faithful D.distinct hu D.positive.ne' D.half

end RootFrame

/-- A fixed list of roots, with Cartan coordinates shared by all widths. -/
def PowerColumns (V : Rep G (Fin d)) (w : J → I → ℝ) (ρ ν : I → ℝ) : Prop :=
  ∃ (R : RootBasis V I J) (x : Matrix (Fin d) Unit ℂ),
    R.rootWeight = w ∧ RootFrame R ρ ∧ R.HighestColumn ν x

namespace PowerColumns

variable [Nonempty J] {D : ℕ → ℕ} [∀ s, NeZero (D s)]
    {A : ∀ s, Rep G (Fin (D s))}

theorem casimir [NeZero d] (h : PowerColumns V w ρ ν) :
    (N:ℝ)*V.cT = rootCasimir ρ ν := by
  obtain ⟨R,x,_,hR,hx⟩ := h
  exact hR.casimir hx

theorem dimension {f : ℕ → ℕ} (g : BoundedGaps f)
    (h : ∀ᶠ s : ℕ in atTop, PowerColumns (A s) w ρ ((f s:ℝ) • ω))
    (hr : DominantRay ω ρ) :
    ∀ᶠ s : ℕ in atTop, D s ≤ (s+1)^(2*Fintype.card J) := by
  apply PowerWords.columns_dimension (w:=w) (V:=A) (C:=max 0 (rootCasimir ρ ω))
  · filter_upwards [g.positive,h] with s hs he
    obtain ⟨R,x,_,hR,hx⟩ := he
    refine ⟨hR.positive.ne',mul_nonneg (Nat.cast_nonneg _) hR.positive.le,?_⟩
    rw [hR.casimir hx]
    refine (hr.scales hs).2.trans (mul_le_mul (le_max_right ..) ?_ (sq_nonneg _) (le_max_left ..))
    have : (f s:ℝ) ≤ s := by exact_mod_cast g.le s
    gcongr
  filter_upwards [h] with s he
  obtain ⟨R,x,hw,_,hx⟩ := he
  exact ⟨R,_,x,hw,hx⟩

end PowerColumns
end Kpz.ThermalCurrent
