import Kpz.Ballistic.LevelGrowth
import Kpz.Ballistic.LadderVariance
import Kpz.ThermalCurrent.VertexQuadraticLetters

/-!
# Choosing widths for the exceptional register

Subtract a sufficiently small positive linear function from the
maximal field eigenvalue on each level. The result still tends to
infinity, so it attains new records at arbitrarily large levels.
For a record level the separation needed for the variance estimate
holds simultaneously for all central charges.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

open Kpz.Yangian Kpz.ThermalOrder Kpz.ThermalCurrent.Reduction

variable {N d m : ℕ} {𝔤 : LieAlg N} {V : Rep 𝔤 (Fin d)}
    {D : Rep 𝔤 (Fin m)} {p q : Fin N → ℝ}

namespace Gaps
open Kpz.ThermalCurrent.ShortRoot

variable {h c C : ℝ} (T : Ladder V h) {s j : ℕ}

lemma records (hc : 0 < c) (hp : ∀ᶠ s : ℕ in atTop, c * (s:ℝ) ≤ height T p s) :
    ∃ᶠ s in atTop, Separated T p (c/2) s := by
  have ht : Tendsto (fun s => height T p s - c/2*s) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_natCast_atTop_atTop.const_mul_atTop (show 0 < c/2 by positivity))
    filter_upwards [hp] with s hs
    linarith
  refine (frequently_high_scores ht).mono fun s hs j hj => ?_
  rcases hj.eq_or_lt with rfl|h
  · simp
  have he := hs j h
  linarith

lemma height_lower (p : Fin N → ℝ) (s : ℕ) :
    height T p s ≤ peak ((allLevels T s).act p) := by
  have hh := (T.A s).act_herm p
  obtain ⟨I,_,⟨R⟩⟩ := resolve_two hh hh (Commute.refl _)
  obtain ⟨i,hi⟩ := at_peak R
  have hn : (T.slices s).put s * R.P i ≠ 0 := by
    intro hz
    have he := congrArg (fun Y : Matrix (T.Carrier s) (T.base s) ℂ =>
      ((T.slices s).put s)ᴴ * Y) hz
    rw [← Matrix.mul_assoc,(T.slices s).iso s le_rfl,Matrix.one_mul,Matrix.mul_zero] at he
    exact (R.block i).nonzero he
  apply peak_lower ((allLevels T s).act_herm p) hn
  rw [height,← hi,← Matrix.mul_assoc,put,Matrix.mul_assoc,
    show (T.A s).act p * R.P i = _ from R.eigen i false,Matrix.mul_smul]

lemma register_bound [NeZero d] (p : Fin N → ℝ) (hs : 1 ≤ s) :
    ‖perWidth (allLevels T) p s‖ ≤ ‖V.T‖ / V.cT * Quadratic.size h := by
  have hv := T.positive
  rw [pi_norm_le_iff_of_nonneg (by unfold Quadratic.size; positivity)]
  intro b
  rw [perWidth,Pi.smul_apply,norm_smul,norm_inv,Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hb := (T.register s).norm_letter T.positive hs false b
  rw [Quadratic.letter,ite_eq_right (by decide),norm_smul,norm_inv,Complex.norm_natCast] at hb
  apply le_trans _ hb
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (Complex.abs_re_le_norm _).trans
    (norm_gibbs_le _ _ _ (by simp [Generators.act_herm]))

variable {L J : Type} [Fintype L] [Fintype J] {U : RootBasis V L J}
    {ρ θ ν τ : L → ℝ} {C₀ : Kpz.ThermalCurrent.ShortRoot.Chain U ρ θ ν τ h}

theorem peak_growth (hp : p ≠ 0) (hT : C₀.Generated T.toTower) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ s : ℕ in atTop, c * (s:ℝ) ≤ height T p s := by
  obtain ⟨c,_,hc,hg⟩ := gain (n:=fun j => (T.level j).n) T.A hp (level_growth T)
    ⟨_,level_dim T hT⟩
  refine ⟨c,hc,?_⟩
  filter_upwards [hg,eventually_gt_atTop 0] with s hs hs'
  have he := hs.2
  rw [perWidth,dotProduct_smul,smul_eq_mul,polarization_dot,
    le_inv_mul_iff₀ (by positivity),mul_comm] at he
  exact he.trans (mean_le_peak ((T.A s).act_herm p))

theorem ladder_limit [NeZero d] (hp : p ≠ 0) (hT : C₀.Generated T.toTower) :
    ∃ w ∈ Drude.center 𝔤 p, 0 < p ⬝ᵥ w ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Concentrated (allLevels T) p φ ∧
        Tendsto (perWidth (allLevels T) p ∘ φ) atTop (𝓝 w) := by
  obtain ⟨c,hc,hg⟩ := peak_growth T hp hT
  have ht := sublinear (n:=fun s => Fintype.card (T.Carrier s)) (full_dim T hT)
  have hc' : 0 < c/2 := by positivity
  have hb : ∀ᶠ s : ℕ in atTop, c/2 ≤ p ⬝ᵥ perWidth (allLevels T) p s := by
    filter_upwards [hg,ht.eventually (gt_mem_nhds hc'),eventually_gt_atTop 0] with s hs he hs'
    have hpos : 0 < (s:ℝ) := by positivity
    have hm := peak_mean ((allLevels T s).act_herm p)
    rw [perWidth,dotProduct_smul,smul_eq_mul,polarization_dot,le_inv_mul_iff₀ hpos]
    rw [div_lt_iff₀ hpos] at he
    linarith [height_lower T p s]
  obtain ⟨w,hw,hw',φ,hφ,hh,hm⟩ := select (allLevels T) (p:=p) (P:=Separated T p (c/2))
    (B:=‖V.T‖ / V.cT * Quadratic.size h) hc'
    (((records T hc hg).and_eventually ((eventually_ge_atTop 1).and hb)).mono
      fun s hs => ⟨hs.1,register_bound T p hs.2.1,hs.2.2⟩)
  exact ⟨w,hw,hw',φ,hφ,concentration T hc' hh,hm⟩

end Gaps

end Kpz.Ballistic
