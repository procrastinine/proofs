import Kpz.WeakField.Cumulant

/-!
# Conserved tests when state and evolution have different generators

The Gibbs exponent and the Hamiltonian commute. This suffices to
represent the time evolution unitarily in the weighted matrix space.
We project the centered current onto an arbitrary conserved test.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows
open Kpz.ThermalState Kpz.ThermalHierarchy Kpz.Yangian.Periodic Kpz.Setting
open Kpz.Yangian hiding centered
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.WeakField

open Kpz.ThermalTransport Kpz.ThermalTransport.Weighted Kpz.Singlet
open scoped InnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H T Q X J : Matrix ι ι ℂ} {β L B : ℝ}

omit [Nonempty ι] in
lemma herm_center (hT : Tᴴ = T) (hX : Xᴴ = X) : (centered T 1 X)ᴴ = centered T 1 X := by
  simp only [centered,conjTranspose_sub,conjTranspose_smul,hX,conjTranspose_one,
    Complex.star_def,gibbs_star _ _ _ hT]

omit [Nonempty ι] in
lemma comm_center (T : Matrix ι ι ℂ) (hc : Commute H X) :
    Commute H (centered T 1 X) :=
  hc.sub_right ((Commute.one_right _).smul_right _)

omit [Nonempty ι] in
lemma shift_motion (hc : Commute T H) (J : Matrix ι ι ℂ) (t : ℝ) :
    evo H t (centered T 1 J) = centered T 1 (evo H t J) := by
  rw [centered,centered,evo_sub,evo_smul,evo_of_commute (A:=(1 : Matrix ι ι ℂ)) (Commute.one_right H),gibbs_evo _ _ _ hc]

omit [Nonempty ι] in
lemma motion_state (hc : Commute T H) (L : ℝ) (X : Matrix ι ι ℂ) (t : ℝ) :
    motion H t (perSite T 1 L X) = perSite T 1 L (evo H t X) := by
  rw [perSite,perSite,map_smul]
  change _ • motion H t (hsEquiv (X * weight T (1/2))) =
    _ • hsEquiv (evo H t X * weight T (1/2))
  rw [motion_hs,evo_mul,evo_of_commute (commute_weight T _ hc).symm]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {E : Equilibrium F} (A : Charge E)

theorem project (hT : Tᴴ = T) (hH : Hᴴ = H) (hJ : Jᴴ = J) (hX : Xᴴ = X)
    (hc : Commute T H) (hx : Commute H X) (hL : 0 < L) {a t ε : ℝ}
    (ha : a ≤ |(gibbs T 1 (X * centered T 1 J)).re/L|) (ha' : 0 ≤ a)
    (hB : 0 < B) (hn : ‖perSite T 1 L X‖^2 ≤ B) (ht : 0 ≤ t)
    (hcomp : ∀ u ∈ Set.Icc 0 t, (connected T 1 J (evo H u J)).re / L ≤
      (E.phi A.j A.j 0 u).re + ε) :
    (a^2/B - ε) * t^2 ≤ A.correlation.moment 2 t * A.correlation.χ := by
  apply compare_atom A (motion_group H hH) (w := perSite T 1 L X)
    (j := perSite T 1 L (centered T 1 J)) _ _ hB hn ht
  · intro u hu
    rw [motion_state hc,inner_perSite _ _ _ hT hL,herm_center hT hJ,
      shift_motion hc,center_pair hT,Complex.div_ofReal_re]
    exact hcomp u hu
  · intro u
    rw [motion_state hc,evo_of_commute hx]
  · apply pow_le_pow_left₀ ha'
    rw [inner_perSite _ _ _ hT hL,hX]
    refine ha.trans ?_
    rw [← Complex.div_ofReal_re]
    exact Complex.abs_re_le_norm _

end Kpz.WeakField
