import Kpz.Profile.WaveExchangeRadius
import Kpz.Profile.WaveExchangeVariance

/-!
# A fluctuation estimate on an explicit interval
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Filter Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open scoped Matrix.Norms.L2Operator Topology Kronecker ComplexConjugate

namespace Kpz.Profile.Scatter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {d a s t : ℕ}


open WithLp Kpz.Rows.Gate
open scoped ComplexOrder

namespace Chain

lemma value_le_norm {C : ℝ → Matrix ι ι ℂ} {v : ι → ℂ} {L : List ℝ} (hv : v ∈ space C L)
    (hne : v ≠ 0) {x : ℝ} (hx : |x| < 1) : value L x ≤ ‖C x‖ := by
  let e := EuclideanSpace.equiv ι ℂ
  have h := Matrix.l2_opNorm_mulVec (C x) (e.symm v)
  change ‖e.symm (C x *ᵥ v)‖ ≤ ‖C x‖ * ‖e.symm v‖ at h
  rw [space_mem hv x hx,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs] at h
  have hp : 0 < ‖e.symm v‖ := norm_pos_iff.mpr ((map_ne_zero_iff e.symm e.symm.injective).mpr hne)
  exact (le_abs_self _).trans (le_of_mul_le_mul_right h hp)

lemma norm_le_of_stage {C : ℝ → Matrix ι ι ℂ} {n : ℕ} (h : ∀ v, v ∈ stage C n)
    {x : ℝ} (hx : |x| < 1) (hc : (C x).PosDef)
    (hb : ∀ L : List ℝ, L.length ≤ n → (∀ z ∈ L, 1 ≤ |z|) →
      ∀ v, v ∈ space C L → v ≠ 0 → value L x ≤ 2) :
    ‖C x‖ ≤ 2 := by
  have hV := hc.isHermitian
  have h₂ (i : ι) : hV.eigenvalues i ≤ 2 := by
    let w := (hV.eigenvectorBasis i).ofLp
    have hw : C x *ᵥ w = (hV.eigenvalues i : ℂ) • w := by
      rw [Complex.coe_smul]
      exact hV.mulVec_eigenvectorBasis _
    by_contra! hn
    have he (v) (hv : v ∈ stage C n) : star w ⬝ᵥ v = 0 := by
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨L,hL,hg,hv⟩ := hv
        by_cases h₀ : v = 0
        · simp [h₀]
        have hne := ((hb L hL hg v hv h₀).trans_lt hn).ne'
        have hd := dot_mulVec_conj (C x) v w
        rw [hV.eq,hw,space_mem hv x hx,star_smul,Complex.star_def,Complex.conj_ofReal,
          smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hd
        exact (mul_eq_zero.mp (by rw [sub_mul,hd,sub_self] :
          ((hV.eigenvalues i:ℂ) - value L x) * (star w ⬝ᵥ v) = 0)).resolve_left
            (sub_ne_zero.mpr (Complex.ofReal_injective.ne hne))
      | zero => simp
      | add p q _ _ hp hq => rw [dotProduct_add,hp,hq,add_zero]
      | smul c p _ hp => rw [dotProduct_smul,hp,smul_zero]
    have hz := dotProduct_star_self_eq_zero.mp (he w (h w))
    exact hV.eigenvectorBasis.orthonormal.ne_zero i ((WithLp.ofLp_eq_zero 2).mp hz)
  conv_lhs => rw [hV.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply,← Unitary.coe_star,CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul,l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  simpa [Real.norm_of_nonneg (hc.posSemidef.eigenvalues_nonneg i)] using h₂ i

end Chain

namespace RectangleModule
variable [NeZero d] (R : RectangleModule ι d a s) (ha₀ : 1 ≤ a) (ha : a < d)
  {x : ℝ} (hd : 2 ≤ d) (hs : d ≤ s)

include hd hs in
lemma strip_operator (hx : |x| ≤ Chain.radius d s) : ‖R.stripMatrix ha₀ ha x‖ ≤ 2 := by
  have hx' : |x| < 1 := hx.trans_lt ((Chain.radius_bounds hd hs).2.1.trans_lt (by norm_num))
  apply Chain.norm_le_of_stage (R.chain_full ha₀ ha) hx' (R.strip_positive ha₀ ha hx')
  intro L hL hg v hv hn
  exact Chain.small hd hs hL hg (fun y hy => (Chain.value_le_norm hv hn
    (by linarith : |y| < 1)).trans (R.strip_size ha₀ ha (hd.trans hs) hy)) hx

include hd hs in
theorem strip_fluctuation (hx : |x| ≤ Chain.radius d s) :
    normalizedHS (centeredExchange (R.stripMatrix ha₀ ha x))^2 ≤ 18*Real.log (2*d)*x^2 := by
  have hr := Chain.radius_bounds hd hs
  have hx' : |x| < 1 := hx.trans_lt (hr.2.1.trans_lt (by norm_num))
  let b := d-a
  let m := Cells.mean s a b x
  have hm : tauA (R.stripMatrix ha₀ ha x) = (m:ℂ) := R.strip_trace ha₀ ha hx'
  have hv : tauA (R.stripMatrix ha₀ ha (-(x:ℂ))) = (Cells.mean s a b (-x):ℂ) := by
    rw [← Complex.ofReal_neg]
    exact R.strip_trace ha₀ ha (by rwa [abs_neg])
  have hi := mul_eq_one_comm.mp (R.strip_inverse ha₀ ha (t := x) hx')
  have hp : (R.stripMatrix ha₀ ha (-(x:ℂ))).PosDef := by
    rw [← Complex.ofReal_neg]
    exact R.strip_positive ha₀ ha (by rwa [abs_neg])
  have hh := inverse_variance (R.strip_positive ha₀ ha hx').isHermitian hp hi hm hv
  have hu := R.strip_operator ha₀ ha hd hs hx
  have hmp : 0 < m := Cells.mean_pos _ _ _ hx'
  have hmu : m ≤ 2 := by
    have h := (norm_normalized_trace _).trans hu
    rwa [hm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hmp] at h
  have hw := Cells.weight_bound ha.le hd s
  have hl := Chain.log_lower hd
  have he : x^2 * Cells.weight s a ≤ 1/16 := by
    refine (mul_le_mul (by simpa using pow_le_pow_left₀ (abs_nonneg x) hx 2)
      hw (Cells.weight_pos _ _) (sq_nonneg _)).trans hr.2.2
  have h₁ : m*Cells.mean s a b (-x)-1 ≤ 9/8*x^2*(4*Real.log (2*d)) :=
    (Cells.pair_error s a b hx' he).trans
      (mul_le_mul_of_nonneg_left hw (by positivity))
  refine hh.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ hmp.le)
    (norm_nonneg _)).trans ?_)

  exact (mul_le_mul hu (mul_le_mul_of_nonneg_right hmu (by positivity))
    (by positivity) (by norm_num)).trans_eq (by ring)

end RectangleModule


end Kpz.Profile.Scatter
