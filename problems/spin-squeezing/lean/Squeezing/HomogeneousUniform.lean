module

public import Squeezing.HomogeneousProjection

@[expose] public section

/-!
# A dimension-dependent Lipschitz bound for the physical optimum

For pure states with at least half of the initial polarization, the
minimum over transverse axes changes by at most $50000 N$ times
the distance between nearby state vectors. No symmetry of the state
is needed.
-/

noncomputable section
namespace Squeezing.Homogeneous.Stability

open ChainOperators Conjecture Mixed GuardHilbert Direction

theorem divide {x y u v D δ : ℝ} (hD : 0 < D) (hd : 0 ≤ δ)
    (hu : D/16 ≤ u) (hv : D/32 ≤ v) (ha : |x| ≤ 9*D/4)
    (hb : |x-y| ≤ 26*δ*D) (hc : |u-v| ≤ 39*δ*D) :
    |x/u-y/v| ≤ 50000*δ := by
  have hp : 0 < u := (by positivity : 0 < D/16).trans_le hu
  have hq : 0 < v := (by positivity : 0 < D/32).trans_le hv
  have hr : |x/u| ≤ 36 := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    linarith only [ha,hu]
  apply (mul_le_mul_iff_left₀ hq).mp
  have he : (x/u-y/v)*v = x-y - x/u * (u-v) := by
    rw [sub_mul,div_mul_cancel₀ _ hq.ne',mul_sub,div_mul_cancel₀ _ hp.ne']
    ring
  calc
    _ = |x-y - x/u * (u-v)| := by rw [←he,abs_mul,abs_of_pos hq]
    _ ≤ |x-y| + |x/u * (u-v)| := abs_sub _ _
    _ ≤ 26*δ*D + 36*(39*δ*D) := by rw [abs_mul]; gcongr
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hv hd,mul_nonneg hd hD.le]

variable {N : ℕ} {ψ φ : Space N} {δ : ℝ} {v w : Direction.Vector}

theorem denominator (h : Bright ψ) (k : Bright φ) (hd : ‖ψ-φ‖ ≤ δ) (he : δ ≤ 1/72)
    (hw : |square w-1| ≤ 36*δ) :
    0 < square w ∧ (N:ℝ)^2/32 ≤ square w * weight φ ∧
      |weight ψ - square w*weight φ| ≤ 39*δ*N^2 := by
  have hh : 1/2 ≤ square w := by linarith only [(abs_le.mp hw).1,he]
  refine ⟨(by norm_num : (0:ℝ) < 1/2).trans_le hh,?_,?_⟩
  · exact (show (N:ℝ)^2/32 = (1/2)*((N:ℝ)^2/16) by ring).le.trans
      (mul_le_mul hh k.lower (by positivity) ((by norm_num : (0:ℝ) ≤ 1/2).trans hh))
  apply (abs_sub_le _ (weight φ) _).trans
  rw [abs_sub_comm (weight φ),←sub_one_mul,abs_mul,abs_of_pos k.pos]
  exact (add_le_add (h.distance k hd)
    (mul_le_mul hw k.upper k.pos.le ((abs_nonneg _).trans hw))).trans_eq (by ring)

theorem one_sided (h : Bright ψ) (k : Bright φ) (hd : ‖ψ-φ‖ ≤ δ) (he : δ ≤ 1/72) :
    cost (Mixed.projector φ) - cost (Mixed.projector ψ) ≤ (N:ℝ)*(50000*δ) := by
  obtain ⟨v,hv,ho,hr⟩ := h.minimizer
  obtain ⟨w,hw,hb,hu,hg⟩ := adjust h k hd he hv ho
  obtain ⟨ha,hc,hf⟩ := denominator h k hd he hb
  rw [hr]
  apply (sub_le_sub_right (k.cost_le_ratio ha hw) _).trans
  rw [←mul_sub]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (le_abs_self _).trans
  rw [abs_sub_comm,ratio,ratio,show square v = 1 from hv,one_mul]
  have hm := norm_observable N hv
  refine divide (sq_pos_of_pos h.size) ((norm_nonneg _).trans hd) h.lower hc ?_
    (second_change h.unit k.unit hd hm hg hu) hf
  exact (abs_expval_le _ _ h.unit).trans (((norm_pow_le _ _).trans
    (pow_le_pow_left₀ (norm_nonneg _) hm 2)).trans_eq (by ring))

theorem lipschitz (h : Bright ψ) (k : Bright φ) (hd : ‖ψ-φ‖ ≤ δ) (he : δ ≤ 1/72) :
    |cost (Mixed.projector ψ) - cost (Mixed.projector φ)| ≤ (N:ℝ)*(50000*δ) := by
  rw [abs_sub_le_iff]
  exact ⟨one_sided k h (by rwa [norm_sub_rev]) he,one_sided h k hd he⟩

end Squeezing.Homogeneous.Stability
