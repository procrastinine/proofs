import Kpz.Profile.WaveSegmentRough

/-!
# Lipschitz bounds from projection on a larger circle
-/

noncomputable section

open MeasureTheory Filter Matrix Real
open scoped ENNReal Topology Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical

open Square Square.Disk Square.Disk.Table Square.Resampling

namespace Replacement

variable {n : ℕ} {e : Bool} {A B : Table n} {w z : ℂ}


variable {C H I X Y Z : Edge n} {A₀ : Table n} {p : Span n} {M r L : ℝ}

lemma entry_bound (X : Operator n) (i j : Fin n) : ‖X i j‖ ≤ ‖X‖ := by
  let v : EuclideanSpace ℂ (Fin n) := PiLp.single 2 j 1
  have he := (PiLp.norm_apply_le _ i).trans (X.l2_opNorm_mulVec v)
  simpa [v,PiLp.ofLp_single,Matrix.mulVec_single_one] using he

lemma Small.square_left (h : Small e p C X A r L M) (hz : Annulus L z) :
    ‖wave e A z‖ ≤ M := (le_max_left _ _).trans (h.square z hz)

lemma Small.square_right (h : Small e p C X A r L M) (hz : Annulus L z) :
    ‖(wave e A z)⁻¹‖ ≤ M := (le_max_right _ _).trans (h.square z hz)

lemma Small.part_left (h : Small e p C X A r L M) (hz : Annulus L z) :
    ‖remainder e p C A z‖ ≤ M := (le_max_left _ _).trans (h.part z hz)

lemma Small.part_right (h : Small e p C X A r L M) (hz : Annulus L z) :
    ‖(remainder e p C A z)⁻¹‖ ≤ M := (le_max_right _ _).trans (h.part z hz)

lemma Small.residual (h : Small e p C X A r L M) (g : Small e p H Y B r L M)
    (hz : Annulus L z) :
    ‖quotient e A B z - quotient (!e) A B z⁻¹‖ ≤ r*M^7 := by
  rw [h.jump_identity g.toFits hz.1]
  exact (norm_pair (norm_pair (h.part_left hz) (h.jump g hz.2.1))
    (g.part_right hz)).trans_eq (by ring)

lemma Small.quotient_norm (h : Small e p C X A r L M) (g : Small e p H Y B r L M)
    (hw : ‖w‖ ≤ 100*L) : ‖quotient e A B w - 1‖ ≤ r*M^9 := by
  have hc : 2 ≤ 400*L := by linarith [h.wide]
  have hd : 2*‖w‖ ≤ 400*L := by linarith [h.wide]
  have hp := h.pos
  have ht := h.coeff
  have he : ‖quotient e A B w - 1‖ ≤ (n:ℝ)^2 * (4*(r*M^7)) := by
    apply operator_bound
    intro i j
    rw [← quotient_base h.factor g.factor e,Matrix.sub_apply]
    refine Contour.coarse (f:=fun z => quotient e A B z i j)
      (g:=fun z => quotient (!e) A B z i j)
      (fun z => quotient_hol h.factor g.factor e z i j)
      (fun z => quotient_hol h.factor g.factor (!e) z i j) hc hd ?_
    intro z hz
    have h₀ : z ≠ 0 := norm_ne_zero_iff.mp (hz.trans_ne (by linarith))
    have h₁ : ‖z⁻¹‖ ≤ 400*L := by
      rw [norm_inv,hz]
      exact (inv_le_one_of_one_le₀ (by linarith)).trans (by linarith)
    exact (entry_bound _ i j).trans (h.residual g ⟨h₀,hz.le,h₁⟩)
  exact he.trans ((mul_le_mul h.dimension (mul_le_mul_of_nonneg_right h.enough
    (by positivity : 0 ≤ r*M^7)) (by positivity) hp).trans_eq (by ring))

lemma perturb {U V : Operator n} (hu : IsUnit U.det) (hv : IsUnit V.det)
    (hv₁ : ‖V‖ ≤ M) (hu₂ : ‖U⁻¹‖ ≤ M)
    (hh : ‖U*V⁻¹-1‖ ≤ r*M^9) :
    ‖U-V‖ ≤ r*M^10 ∧ ‖U⁻¹-V⁻¹‖ ≤ r*M^10 := by
  constructor
  · have h := norm_pair hh hv₁
    rw [sub_mul,one_mul,Matrix.nonsing_inv_mul_cancel_right _ _ hv] at h
    exact h.trans_eq (by ring)
  have h := norm_pair hu₂ hh
  rw [mul_sub,mul_one,Matrix.nonsing_inv_mul_cancel_left _ _ hu,norm_sub_rev] at h
  exact h.trans_eq (by ring)

lemma Small.wave_diff (h : Small e p C X A r L M) (g : Small e p H Y B r L M)
    (hw : Annulus L w) (hu : ‖w‖ ≤ 100*L) :
    ‖wave e A w-wave e B w‖ ≤ r*M^10 ∧
    ‖(wave e A w)⁻¹-(wave e B w)⁻¹‖ ≤ r*M^10 := by
  apply perturb (wave_unit h.factor _ _) (wave_unit g.factor _ _)
    (g.square_left hw) (h.square_right hw)
  rw [h.whole g.toFits hw.1]
  exact h.quotient_norm g hu

lemma Small.part_diff (h : Small e p C X A r L M) (g : Small e p H Y B r L M)
    (hw : Annulus L w) (hu : ‖w‖ ≤ 100*L) :
    ‖remainder e p C A w-remainder e p H B w‖ ≤ r*M^10 ∧
    ‖(remainder e p C A w)⁻¹-(remainder e p H B w)⁻¹‖ ≤ r*M^10 := by
  apply perturb (h.remainder_unit _) (g.remainder_unit _)
    (g.part_left hw) (h.part_right hw)
  rw [h.toFits.part g.toFits hw.1]
  exact h.quotient_norm g hu

lemma diff_pair {U V U' V' : Operator n} {a b c d : ℝ}
    (hu : ‖U-U'‖ ≤ a) (hv : ‖V-V'‖ ≤ b)
    (hu' : ‖U'‖ ≤ c) (hv' : ‖V‖ ≤ d) : ‖U*V - U'*V'‖ ≤ a*d+c*b := by
  rw [show U*V-U'*V' = (U-U')*V+U'*(V-V') by rw [sub_mul,mul_sub]; abel]
  exact (norm_add_le _ _).trans (add_le_add (norm_pair hu hv') (norm_pair hu' hv))

lemma Small.bridge_norm (h : Small e p C X A r L M) (g : Small e p H Y B r L M)
    (hw : Annulus L w) (hz : Annulus L z) :
    ‖bridge e A B w z‖ ≤ M^2 := by
  rw [bridge,sq]
  exact norm_pair (g.square_left hz) (h.square_right hw)

lemma Small.bridge_diff (h : Small e p C X A r L M) (g : Small e p H Y B r L M)
    (i : Small e p I Z A₀ r L M) (hw : Annulus L w) (hw' : ‖w‖ ≤ 100*L)
    (hz : Annulus L z) (hz' : ‖z‖ ≤ 100*L) :
    ‖bridge e A B w z - bridge e A₀ A₀ w z‖ ≤ r*M^12 := by
  have he := diff_pair (g.wave_diff i hz hz').1 (h.wave_diff i hw hw').2
    (i.square_left hz) (h.square_right hw)
  exact he.trans ((show r*M^10*M+M*(r*M^10)=r*M^11+r*M^11 by ring).trans_le
    (combine h.coeff h.enough (by decide) (by decide)))

end Replacement

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical
