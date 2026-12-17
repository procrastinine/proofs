import Kpz.ThermalPressure.LazyCoercive
import Kpz.ThermalCurrent.SpinCommutant
import Kpz.ThermalTransport.RegisterMean

/-!
# A one-site gap forces the conserved rotations to commute with silent operators
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open scoped InnerProductSpace

namespace HalfLine
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

variable {η : Bond d} {β : ℝ} {G : GibbsLimit η β} {R : Gate α d} {T : Train η R}

variable {r m : ℕ} {A Y : Joint α d (edges n+1)}
variable {X Z : Joint α d (edges n+1)} {B : ℝ}

variable {V : CutSeries α d} {M D L q ε : ℝ}

open Kpz.Profile (normalizedHS normalizedHS_nonneg normalizedHS_sq)

open Kpz.Yangian.Mixed Kpz.ThermalCurrent.Reach Block

variable {N : ℕ} {A : Fin N → Matrix α α ℂ} {P : Fin N → One d} {U : ℝ}

/-- The commutator estimate is tested on all equivariant images of
the register charges. Each such map can mix equal spin sectors. -/
def AdjointGap (R : Gate α d) (A : Fin N → Matrix α α ℂ) (U : ℝ) : Prop :=
  ∀ F : Module.End ℂ (Matrix α α ℂ),
    (∀ i X, F (adM (A i) X) = adM (A i) (F X)) →
    ∀ Q ∈ Submodule.span ℂ (Set.range A),
      normalizedHS (F Q) ≤ U * normalizedHS (defect R (F Q))

lemma silent_gap_zero {X : Matrix α α ℂ}
    (hx : X ∈ silent R) (hg : normalizedHS X ≤ U * normalizedHS (defect R X)) : X = 0 := by
  have hd : defect R X = 0 := by
    change Commute (auxHom α (Fin d) X) R.R at hx
    rw [defect,Matrix.mul_assoc,hx.eq,← Matrix.mul_assoc,R.unit_left,Matrix.one_mul,sub_self]
  have hzero : normalizedHS (0 : PairM α (Fin d)) = 0 := by
    rw [← thermalNorm_zero (0 : PairM α (Fin d))]
    exact le_antisymm ((thermalNorm_le _ _ _ (by simp)).trans (by simp))
      (thermalNorm_nonneg _ _ _)
  rw [hd,hzero,mul_zero,← thermalNorm_zero (0 : Matrix α α ℂ)] at hg
  by_contra hn
  exact not_lt_of_ge hg (Real.sqrt_pos.mpr (gibbs_positive _ _ _ (by simp) hn))

lemma AdjointGap.central (h : AdjointGap R A U) (hc : ConservedRotations η R P A)
    (i : Fin N) {X : Matrix α α ℂ} (hx : X ∈ silent R) : Commute (A i) X := by
  obtain ⟨F,hF⟩ := (silent_star (R:=R)).projection
  have ht (j : Fin N) : ∀ Y ∈ silent R, adM (A j) Y ∈ silent R :=
    silent_stable (hc.rotates j)
  have he := h F (fun j => hF.commutator silent_star (ht j)) (A i)
    (Submodule.subset_span (Set.mem_range_self i))
  have hz := silent_gap_zero (hF.mem _) he
  have hh := hF.residual silent_star silent_mul (ht i) hx
  rwa [hz,sub_zero] at hh

omit [Nonempty α] [NeZero d] in
lemma ad_vanish {X Y : PairM α (Fin d)} (h : Commute X (adM X Y)ᴴ) :
    adM X Y = 0 := by
  rw [← Matrix.trace_conjTranspose_mul_self_eq_zero_iff]
  conv_lhs => arg 1; arg 2; rw [ad_apply]
  rw [Matrix.mul_sub,trace_sub,← Matrix.mul_assoc,← h.eq,Matrix.mul_assoc,
    trace_mul_comm X,Matrix.mul_assoc,sub_self]

lemma AdjointGap.silent_commutator (h : AdjointGap R A U)
    (hc : ConservedRotations η R P A) (i : Fin N)
    {W : Matrix α α ℂ} {X : PairM α (Fin d)} (hw : W ∈ silent R)
    (he : adM (pair (A i) (P i)) X = auxHom α (Fin d) W) :
    adM (pair (A i) (P i)) X = 0 := by
  apply ad_vanish
  rw [he,conjTranspose_auxHom,Mixed.pair]
  exact ((h.central hc i (silent_star W hw)).map _).add_left
    (aux_site_comm _ _).symm

end HalfLine

end Kpz.ThermalPressure

