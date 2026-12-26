import Kpz.ThermalRegister.LeviBranch

/-!
# The finite-width drift inequality

The opposite-band term and the ordinary drift are combined after
averaging over the sector. This gives both the ordinary drift bound
and a negative correction quadratic in the mean degree.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}

namespace Casimir

variable {e : Fin (Sec.k+1) → ℝ} {R : Gate α d}
  {J : Fin N → Matrix ι ι ℂ} {X : Matrix ι ι ℂ} {c : ℝ}

variable [Nonempty α] [NeZero d] {B : Rep S.𝔤 (Fin N)}

variable {s : ℝ} {x : Fin N → ℝ} {H : Matrix α α ℂ} {p : One N}

variable {I J K L R : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype R]
  {Γ : LongRoots I L} {δ : J → L → ℝ} {β : K → L → ℝ}
  {ω ρ ρ₀ : L → ℝ}

variable {M U : Type} [Fintype M] [Fintype U] {P : PairSpectrum A S.V M}
  {root : M} {z : ℝ → M → ℂ} {Q : PairSpectrum A B U} {D C L₀ : ℝ} {g : U → ℤ}

/-- Only edges of the physical graph need eigenvalue bounds. -/
structure EdgeGaps (P : PairSpectrum A S.V M) (s C L₀ : ℝ) : Prop where
  edge : ∀ ⦃i j⦄, P.graph.Adj i j → abs (|P.x i-P.x j| - s) ≤ C
  size : (Fintype.card M:ℝ) ≤ L₀

/-- A factor r permits a derivative scale smaller than the edge scale.
The size parameter absorbs this factor in the drift estimate. -/
structure SiteGaps (P : PairSpectrum A S.V M) (s C L₀ r : ℝ) : Prop where
  edge : ∀ ⦃i j⦄, P.graph.Adj i j → abs (|P.x i-P.x j| - s) ≤ C
  positive : 1 ≤ r
  gradient : GradientBound P (s/(2*r))
  size : (Fintype.card M:ℝ)^4*r^2 ≤ L₀^4

/-- Split-Casimir data from the product with the adjoint. -/
structure AdjointBands (Q : PairSpectrum A B U) (g : U → ℤ) (s D : ℝ) : Prop where
  range : ∀ i, -1 ≤ g i ∧ g i ≤ 1
  outer : ∀ i j, g i = g j → g i ≠ 0 → Q.x i = Q.x j
  slope : ∀ j, |Q.x j - (g j:ℝ)*s| ≤ D

variable (h : P.Labels root z)
  {r : ℝ} (hr : SiteGaps P s C L₀ r) (hq : AdjointBands Q g s D)
  (hb : IsAdjoint B) (hs : 1 ≤ s) (hc : 0 ≤ C) (hc' : C ≤ s) (hd : 0 ≤ D)
  (hd' : 4*D ≤ s) (ha : 0 < N*A.cT)
  (he : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)

include hr hq hb hs hc hc' hd hd' ha he

theorem drift_mass (u : ℝ) (i : Fin (Sec.k+1)) :
    dim (A:=A) Sec i *
        (s^3 * drift (chain (A:=A) Sec (spectralGate h u)) e i) +
      4*angle s u^2*s^3*S.V.cT*overlapMass Q g Sec i ≤
        dim (A:=A) Sec i * (driftConstant S C L₀ D * e i) := by
  have ht := sum_le_sum (s:=univ) (fun t _ =>
    drift_opposite h hc' hc hr.edge hr.positive hr.gradient hr.size hq.range hq.outer hq.slope
      hd hd' u hb hs ha he i (Sec.P i (unit t)) (Sec.P_idem i _))
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,← Finset.mul_sum,
    ← Finset.mul_sum,← Finset.mul_sum,frame_mass Sec i] at ht
  unfold overlapMass
  linarith only [ht]

theorem drift_basic (u : ℝ) (i : Fin (Sec.k+1)) :
    drift (chain (A:=A) Sec (spectralGate h u)) e i * s^3 ≤
      driftConstant S C L₀ D * e i := by
  have ht := drift_mass h hr hq hb hs hc hc' hd hd' ha he u i
  have hv := S.cV_pos
  have hs' : 0 ≤ s := by linarith
  have ho : 0 ≤ overlapMass Q g Sec i := sum_nonneg fun _ _ => sq_nonneg _
  rw [mul_comm]
  exact le_of_mul_le_mul_left ((le_add_of_nonneg_right
    (by positivity : 0 ≤ 4*angle s u^2*s^3*S.V.cT*overlapMass Q g Sec i)).trans ht)
    (dim_pos (A:=A) Sec i)

theorem drift_penalty (u : ℝ) (G : GradingRoots Γ δ β ω ρ ρ₀ S.𝔤.Cadj)
    (T : LeviBranch A B x s Γ δ ω ρ₀ R) (hω : x ⬝ᵥ x = ω ⬝ᵥ ω)
    (hl : WeightLine A s x H) (hw : B.act x*B.act x*B.act x=B.act x)
    (hA : N*A.cT = rootCasimir ρ (s • ω)) (i : Fin (Sec.k+1)) :
    leviRank Γ * s^3 * drift (chain (A:=A) Sec (spectralGate h u)) e i ≤
      leviRank Γ * driftConstant S C L₀ D * e i + angle s u^2 *
        (s^2 * S.V.cT * overlapCost S (leviRank Γ) (leviCost Γ δ ρ₀ S.𝔤.Cadj) D (2*(ρ ⬝ᵥ ω)) -
          s * S.V.cT * meanDegree A s x (e i)^2) := by
  have ht := drift_mass h hr hq hb hs hc hc' hd hd' ha he u i
  have hu : N*A.cT-s^2*(x ⬝ᵥ x) ≤ 2*(ρ ⬝ᵥ ω)*s := by
    rw [hA,hω,rootCasimir_scale]; exact le_of_eq (by ring)
  have hv := opposite_bound (leviRank_pos Γ).le (levi_lower G T hb hw hA hω hs)
    hl hb (negGrade_eigen hw) (negGrade_herm (B.act_herm x)) (negGrade_idem hw)
    hq.range hq.slope hd hd' ha hu he i
  have hs' : 0 ≤ s := by linarith
  have h₁ := mul_le_mul_of_nonneg_left ht (leviRank_pos Γ).le
  have h₂ := mul_le_mul_of_nonneg_left hv
    (mul_nonneg (sq_nonneg (angle s u)) (mul_nonneg hs' S.cV_pos.le))
  apply le_of_mul_le_mul_left _ (dim_pos (A:=A) Sec i)
  linarith only [h₁,h₂]

end Casimir

end Kpz.ThermalRegister
