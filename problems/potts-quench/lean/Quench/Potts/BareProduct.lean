module

public import Quench.Potts.BareRow
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Inversion of the extensive normalization through a whole open strip
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Set

variable {l : ℝ} {z : ℂ} (P : Bulk l)

/-- The left and right edges are one unit apart. -/
def overlap : Set ℂ := {z | -(1/2) < z.re ∧ z.re < 1/2}

theorem overlap_convex : Convex ℝ overlap :=
  (convex_halfSpace_gt Complex.reLm.isLinear _).inter
    (convex_halfSpace_lt Complex.reLm.isLinear _)

theorem overlap_left (hz : z ∈ overlap) : z ∈ wideBand :=
  ⟨hz.1, by linarith [hz.2]⟩

theorem overlap_right (hz : z ∈ overlap) : z+1 ∈ wideBand := by
  obtain ⟨ha,hb⟩ := hz
  simp [wideBand]
  constructor <;> linarith

theorem imaginary_frequently {f g : ℂ → ℂ} (h : ∀ z : ℂ, z.re = 0 → f z = g z) :
    ∃ᶠ z in 𝓝[≠] (0:ℂ), f z = g z := by
  have ht : Tendsto Factor.point (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hc : Continuous Factor.point := by unfold Factor.point;fun_prop
      simpa [Factor.point] using hc.continuousWithinAt (s := {0}ᶜ) (x := 0) |>.tendsto
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hx) Complex.I_ne_zero
  exact ht.frequently (Eventually.of_forall fun x => h _ (Factor.point_re x)).frequently

theorem Bulk.edge_product (hl : 0 ≤ l) (hl' : l < π/2) (hz : z.re = 0) :
    Complex.exp (P.φ z + P.φ (z+1)) = (amplitude l (1-z) * amplitude l (1+z))^2 := by
  have he : star z = -z := by apply Complex.ext <;> simp [hz]
  have ha : amplitude l (1+z) = star (amplitude l (1-z)) := by
    rw [← amplitude_star,star_sub,star_one,he,sub_neg_eq_add]
  have hm : z+1 = reflect z := by rw [reflect,he,sub_neg_eq_add,add_comm]
  have hp := norm_pos_iff.mpr (amplitude_ne hl hl' (show z ∈ Inversion.strip by
    simp [Inversion.strip,hz]))
  rw [hm,P.symmetry _ (band_of_left hz),ha,Complex.exp_add,
    Complex.star_def,Complex.exp_conj,Complex.mul_conj,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,Complex.norm_exp,P.edge z hz,
    two_mul,exp_add,exp_log hp]
  push_cast
  ring

theorem Bulk.product (h : P.Wide) (hl : 0 ≤ l) (hl' : l < π/2) (hz : z ∈ overlap) :
    Complex.exp (P.φ z + P.φ (z+1)) = (amplitude l (1-z) * amplitude l (1+z))^2 := by
  have hf : AnalyticOnNhd ℂ (fun w => Complex.exp (P.φ w + P.φ (w+1))) overlap := by
    intro w hw
    exact ((h _ (overlap_left hw)).add ((h _ (overlap_right hw)).comp
      (f := fun w => w+1) (by fun_prop))).cexp
  have hg : AnalyticOnNhd ℂ (fun w => (amplitude l (1-w) * amplitude l (1+w))^2) overlap := by
    have ha := amplitude_diff l
    exact fun w _ => (show Differentiable ℂ
      (fun w => (amplitude l (1-w) * amplitude l (1+w))^2) by fun_prop).analyticAt w
  exact hf.eqOn_of_preconnected_of_frequently_eq hg overlap_convex.isPreconnected
    (by norm_num [overlap]) (imaginary_frequently (fun _ h' => P.edge_product hl hl' h')) hz

theorem Bulk.cancel (n : ℕ) (h : P.Wide) (hl : 0 ≤ l) (hl' : l < π/2)
    (hz : z ∈ overlap) :
    amplitude l (1-z)^(2*n) * amplitude l (1+z)^(2*n) *
      (Complex.exp (-(n:ℂ)*P.φ z) * Complex.exp (-(n:ℂ)*P.φ (z+1))) = 1 := by
  rw [← mul_pow,pow_mul, ← P.product h hl hl' hz,← Complex.exp_nat_mul,
    ← Complex.exp_add,← Complex.exp_add]
  convert Complex.exp_zero using 2
  ring

namespace RowLine

variable {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  (L : RowLine C (finRotate n))

def seam (z : ℂ) :=
  L.value ((shift (finRotate n)).map Complex.ofReal) * L.bare P z * L.bare P (z+1)

theorem seam_eq (h : P.Wide) (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2)
    (hz : z ∈ overlap) :
    L.seam P z = star (L.value (transfer C (finRotate n) (star (Inversion.weight l (-z))))) *
      L.value (transfer C (finRotate n) (Inversion.weight l z)) := by
  have hm : z ∈ Inversion.strip := Inversion.strip_mem.mpr ⟨hz.1.le,hz.2.le⟩
  have hu : -star z ∈ Inversion.strip := by simpa [Inversion.strip] using hm
  have he : L.entireValue l (z+1) =
      L.value ((shift (finRotate n).symm).map Complex.ofReal) * star (L.entireValue l (-star z)) :=
    by simpa [add_comm] using L.entire_reflection hq hl hl' (-star z)
  rw [seam,bare,bare,he,L.entire_eq hl hl' hm,L.entire_eq hl hl' hu,Fintype.card_fin,
    show -star z = star (-z) by rw [star_neg],Inversion.weight_conjugate,
    star_mul,star_pow,←amplitude_star,star_sub,star_one,star_star,sub_neg_eq_add]
  conv_rhs => rw [← one_mul (_ * _), ← L.shift_inverse_value, ← one_mul (_ * _),
    ← P.cancel n h hl hl' hz]
  ring

theorem seam_bound (h : P.Wide) (hn : 0 < n) (hq : q C = (2*cos l)^2)
    (hl : 0 ≤ l) (hl' : l < π/2) (hx : |z.re| ≤ 1/4) :
    ‖L.seam P z - 1‖ ≤ 3 * (8 * exp (π*|z.im|) / n)^4 := by
  obtain ⟨ha,hb⟩ := abs_le.mp hx
  rw [L.seam_eq P h hq hl hl' (by constructor <;> linarith)]
  exact Inversion.complex_loss L hn hq hl hl' hx

omit [Nonempty C] in
theorem twice_seam (z : ℂ) : L.twice P z * L.twice P (z+1) = L.seam P z ^ 2 := by
  unfold twice seam
  ring

end RowLine

end Quench.Potts
end
