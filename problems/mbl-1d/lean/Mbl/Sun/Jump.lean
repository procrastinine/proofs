module

public import Mbl.Sun.Distance

/-!
# The cost of combining two boundary conditions

After division by the accumulated weight, the positive part of the
increase over the average of the two old errors has a small conditional
expectation. This is a statement about the Hamiltonians themselves.
It does not involve a choice of bases.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun

open Matrix Complex MeasureTheory Mbl.Memory Filter
open scoped Matrix.Norms.L2Operator Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H Z : Matrix ι ι ℂ} {D : Bool → Matrix ι ι ℂ} {W : Matrix (ι × Bool) (ι × Bool) ℂ}
    {w r c v ρ : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

omit [Nonempty ι] in
lemma prepare_distance (hH : H.IsHermitian) (Z : Matrix ι ι ℂ)
    (hw : 0 < w) (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    Prepared H Z w c ((distance H Z w)^2 / c + ε) := by
  have hd := distance_nonneg hH Z hw
  have hh : distance H Z w < Real.sqrt ((distance H Z w)^2 + c * ε) := by
    exact (Real.lt_sqrt hd).mpr (lt_add_of_pos_right _ (mul_pos hc hε))
  obtain ⟨d,he,hl⟩ := exists_lt_of_csInf_lt ⟨_,errors_zero hH Z hw⟩ hh
  obtain ⟨U,E,f,hU,hE,hf,rfl⟩ := he
  refine ⟨U,E,f,hU,hE,hf,?_⟩
  rw [mul_add, mul_div_cancel₀ _ hc.ne']
  exact ((Real.sqrt_lt_sqrt_iff (hsSq_nonneg _)).mp hl).le

def scaled (H Z : Matrix ι ι ℂ) (w c : ℝ) := (distance H Z w)^2 / c

variable {Ω : Type*} [MeasurableSpace Ω] {A : Ω → Matrix ι ι ℂ}

theorem scaled_integrable (hm : StronglyMeasurable A) (ha : ∀ x, (A x).IsHermitian)
    (hZ : Z.IsHermitian) (hZZ : Z * Z = 1) (hw : 0 < w)
    (c : ℝ) (μ : Measure Ω) [IsFiniteMeasure μ] :
    Integrable (fun x => scaled (A x) Z w c) μ :=
  (distance_integrable hm ha hZ hZZ hw μ).div_const c

omit [Nonempty ι] in
theorem scaled_nonneg (H Z : Matrix ι ι ℂ) (w : ℝ) (hc : 0 ≤ c) :
    0 ≤ scaled H Z w c := div_nonneg (sq_nonneg _) hc

theorem worst_le_scaled (hH : H.IsHermitian) (hZ : Z.IsHermitian) (hZZ : Z * Z = 1)
    (hw : 0 < w) (hc : 0 < c) : worst H Z ≤ 2 * c * scaled H Z w c := by
  rw [scaled, mul_assoc, mul_div_cancel₀ _ hc.ne']
  exact worst_le_distance hH hZ hZZ hw

omit [Nonempty ι] in
lemma join_fixed_measurable (D : Bool → Matrix ι ι ℂ)
    (W : Matrix (ι × Bool) (ι × Bool) ℂ) : StronglyMeasurable (join D W) :=
  (show Continuous (join D W) by unfold join; fun_prop).stronglyMeasurable

theorem scaled_start (hD : ∀ s, (D s).IsHermitian) (hW : Reverses W)
    (hν : BoundedDensity ν ρ) (hw : 0 < w) (hv : 0 < v) :
    (∫ y, scaled (join D W y) (spin ι) w v ∂ν) ≤ price ρ w W / v := by
  obtain ⟨g,_,hi,he,hp⟩ := prepare_split hD hW hν hw hv
  refine (integral_mono (scaled_integrable (join_fixed_measurable _ _)
    (join_hermitian hD hW) spin_hermitian spin_square hw v ν) hi ?_).trans he
  exact fun y => (div_le_iff₀' hv).mpr ((hp y).distance_sq (join_hermitian hD hW y) hw)

/-- Positive increment over the old average. -/
def jump (D : Bool → Matrix ι ι ℂ) (Z : Matrix ι ι ℂ)
    (W : Matrix (ι × Bool) (ι × Bool) ℂ) (r c w v y : ℝ) :=
  max 0 (scaled (join D W y) (extend Z) w (c + v) -
    (scaled (D false) Z r c + scaled (D true) Z r c) / 2)

theorem jump_average (hD : ∀ s, (D s).IsHermitian) (hW : Reverses W)
    (hZ : Z.IsHermitian) (hZZ : Z * Z = 1) (hν : BoundedDensity ν ρ)
    (hw : 0 < w) (hle : w ≤ r) (hc : 0 < c) (hv : 0 < v) :
    (∫ y, jump D Z W r c w v y ∂ν) ≤ price ρ w W / v := by
  have hi : Integrable (jump D Z W r c w v) ν :=
    (integrable_const _).sup ((scaled_integrable (join_fixed_measurable _ _)
      (join_hermitian hD hW) (extend_hermitian hZ)
      (by rw [← extend_mul, hZZ, extend_one]) hw (c+v) ν).sub (integrable_const _))
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨g,hg,hj,he,hp⟩ := Prepared.average
    (d := fun s => scaled (D s) Z r c + ε)
    (fun s => prepare_distance (hD s) Z (hw.trans_le hle) hc hε)
    hc hD hW hν hw hle hv
  have hb (y : ℝ) : jump D Z W r c w v y ≤ g y + ε := by
    refine max_le (add_nonneg (hg y) hε.le) ?_
    have ha : scaled (join D W y) (extend Z) w (c+v) ≤
        (scaled (D false) Z r c + ε + (scaled (D true) Z r c + ε)) / 2 + g y :=
      (div_le_iff₀' (add_pos hc hv)).mpr ((hp y).distance_sq (join_hermitian hD hW y) hw)
    linarith
  refine (integral_mono hi (hj.add (integrable_const ε)) hb).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hj (integrable_const _), integral_const, probReal_univ, one_smul]
  exact add_le_add he le_rfl

end Mbl.Sun
