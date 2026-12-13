import Kpz.Profile.ScatterInvariant

/-!
# Ball volumes for the unitary group

Thicken a ball of small rotations in the ambient matrix space.
Fubini's theorem bounds the ratio of Haar masses at consecutive
dyadic radii. Subdividing that annulus then gives two nearby
radii at which the ratio is at most two.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix MeasureTheory Metric Set
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable (d : Type) [Fintype d] [DecidableEq d] [Nonempty d]

scoped instance compact_rotations : CompactSpace (unitaryGroup d ℂ) := compact_unitary

/-- Haar measure on the unitary group. Its normalization cancels from
the averages below. -/
def rotationMeasure : Measure (unitaryGroup d ℂ) := Measure.haar

instance rotationHaar : (rotationMeasure d).IsHaarMeasure :=
  inferInstanceAs ((Measure.haar : Measure (unitaryGroup d ℂ)).IsHaarMeasure)

def ballMass (h : ℝ) := (rotationMeasure d).real (ball 1 h)

variable {d}

lemma rotation_dist (u v : unitaryGroup d ℂ) : dist u v = ‖u.val - v.val‖ := dist_eq_norm u.val v.val

lemma left_dist (w u v : unitaryGroup d ℂ) : dist (w * u) (w * v) = dist u v := by
  rw [rotation_dist, rotation_dist]
  change ‖w.val * u.val - w.val * v.val‖ = _
  rw [← Matrix.mul_sub, CStarRing.norm_coe_unitary_mul]

lemma right_dist (w u v : unitaryGroup d ℂ) : dist (u * w) (v * w) = dist u v := by
  rw [rotation_dist, rotation_dist]
  change ‖u.val * w.val - v.val * w.val‖ = _
  rw [← Matrix.sub_mul, CStarRing.norm_mul_coe_unitary]

lemma rotation_ball_mass (u : unitaryGroup d ℂ) (h : ℝ) :
    (rotationMeasure d).real (ball u h) = ballMass d h := by
  have he : ball u h = (fun w => u⁻¹ * w) ⁻¹' ball 1 h := by
    ext v
    simp only [Set.mem_preimage, Metric.mem_ball]
    rw [← left_dist u⁻¹ v u, inv_mul_cancel]
  rw [he, Measure.real, measure_preimage_mul]
  rfl

lemma ballMass_nonneg (d : Type) [Fintype d] [DecidableEq d] [Nonempty d] (h : ℝ) :
    0 ≤ ballMass d h := measureReal_nonneg

lemma ballMass_pos (d : Type) [Fintype d] [DecidableEq d] [Nonempty d]
    {h : ℝ} (hh : 0 < h) : 0 < ballMass d h :=
  ENNReal.toReal_pos (isOpen_ball.measure_pos (rotationMeasure d)
    (Metric.nonempty_ball.mpr hh)).ne' (measure_ne_top _ _)

private def scaled (h : ℝ) (u : unitaryGroup d ℂ) : Matrix d d ℂ := h⁻¹ • (u.val - 1)

private lemma scaled_dist {h : ℝ} (hh : 0 < h) (u v : unitaryGroup d ℂ) :
    dist (scaled h u) (scaled h v) = dist u v / h := by
  rw [scaled, scaled, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hh.le), rotation_dist, div_eq_inv_mul]

private lemma scaled_measure {h : ℝ} (hh : 0 < h) (x : Matrix d d ℂ) :
    (rotationMeasure d).real (scaled h ⁻¹' ball x (1 / 4)) ≤ ballMass d (h / 2) := by
  rcases (scaled h ⁻¹' ball x (1 / 4)).eq_empty_or_nonempty with he | ⟨u, hu⟩
  · rw [he, measureReal_empty]
    exact ballMass_nonneg _ _
  rw [← rotation_ball_mass u]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro v hv
  have h₁ : dist (scaled h u) x < 1 / 4 := hu
  have h₂ : dist (scaled h v) x < 1 / 4 := hv
  have h₃ : dist (scaled h v) (scaled h u) < 1 / 2 := by
    linarith [dist_triangle_right (scaled h v) (scaled h u) x]
  rw [scaled_dist hh, div_lt_iff₀ hh] at h₃
  rw [Metric.mem_ball]
  linarith


private lemma continuous_scaled (h : ℝ) : Continuous (scaled (d := d) h) :=
  by unfold scaled; fun_prop

private lemma ambient_size (d : Type) [Fintype d] [DecidableEq d] [Nonempty d]
    (ν : Measure (Matrix d d ℂ)) [ν.IsAddHaarMeasure] :
    ν.real (ball 0 (5/4)) = 5 ^ (2 * Fintype.card d ^ 2) * ν.real (ball 0 (1/4)) := by
  have hr : Module.finrank ℝ (Matrix d d ℂ) = 2*Fintype.card d^2 := by
    rw [Module.finrank_matrix,Complex.finrank_real_complex]
    ring
  rw [Measure.real,show (5:ℝ)/4=5*(1/4) by norm_num,
    ν.addHaar_ball_mul_of_pos _ (by norm_num : (0:ℝ)<5),hr,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  rfl

set_option maxHeartbeats 600000 in
/-- The ambient real dimension is twice the number of matrix entries. -/
lemma mass_double (d : Type) [Fintype d] [DecidableEq d] [Nonempty d]
    {h : ℝ} (hh : 0 < h) :
    ballMass d h ≤ 5 ^ (2*Fintype.card d^2) * ballMass d (h/2) := by
  let μ := rotationMeasure d
  let ν : Measure (Matrix d d ℂ) := Measure.addHaar
  let A := ball (1 : unitaryGroup d ℂ) h
  let B := ball (0 : Matrix d d ℂ) (5/4)
  let C := ball (0 : Matrix d d ℂ) (1/4)
  let E := {p : unitaryGroup d ℂ × Matrix d d ℂ | dist p.2 (scaled h p.1) < 1/4}
  have hE : MeasurableSet E := measurableSet_lt
    (measurable_snd.dist ((continuous_scaled h).measurable.comp measurable_fst)) measurable_const
  have hB : ν B < ⊤ := measure_ball_lt_top
  let : IsFiniteMeasure (ν.restrict B) := isFiniteMeasure_restrict.mpr hB.ne
  have hj : Integrable (E.indicator (1 : unitaryGroup d ℂ × Matrix d d ℂ → ℝ))
      ((μ.restrict A).prod (ν.restrict B)) := (integrable_const _).indicator hE
  have h₁ (u : unitaryGroup d ℂ) (hu : u ∈ A) :
      (∫ x in B, E.indicator (1 : unitaryGroup d ℂ × Matrix d d ℂ → ℝ) (u,x) ∂ν) = ν.real C := by
    have hs : dist (scaled h u) 0 < 1 := by
      have he : scaled h (1 : unitaryGroup d ℂ) = 0 := by
        change h⁻¹ • ((1 : Matrix d d ℂ) - 1) = 0
        simp
      rw [←he,scaled_dist hh,div_lt_iff₀ hh,one_mul]
      exact hu
    have ht : ball (scaled h u) (1/4) ⊆ B := by
      intro x hx
      change dist x 0 < (5:ℝ)/4
      exact (dist_triangle x (scaled h u) 0).trans_lt (by linarith [mem_ball.mp hx])
    have he : (fun x => E.indicator (1 : unitaryGroup d ℂ × Matrix d d ℂ → ℝ) (u,x)) =
        (ball (scaled h u) (1/4)).indicator 1 := by
      funext x
      simp [indicator,E,mem_ball]
    rw [he,integral_indicator_one isOpen_ball.measurableSet,
      measureReal_restrict_apply isOpen_ball.measurableSet,inter_eq_self_of_subset_left ht,
      ν.addHaar_real_ball_center]
  have h₂ (x : Matrix d d ℂ) :
      (∫ u in A, E.indicator (1 : unitaryGroup d ℂ × Matrix d d ℂ → ℝ) (u,x) ∂μ) ≤ ballMass d (h/2) := by
    let S := scaled h ⁻¹' ball x (1/4)
    have hm : MeasurableSet S := isOpen_ball.measurableSet.preimage (continuous_scaled _).measurable
    have he : (fun u => E.indicator (1 : unitaryGroup d ℂ × Matrix d d ℂ → ℝ) (u,x)) = S.indicator 1 := by
      funext u
      simp [indicator,E,S,mem_ball,dist_comm x]
    rw [he,integral_indicator_one hm,measureReal_restrict_apply hm]
    exact (measureReal_mono inter_subset_left (measure_ne_top μ S)).trans (scaled_measure hh x)
  have hp : 0 < ν.real C :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos ν (Metric.nonempty_ball.mpr (by norm_num))).ne'
      measure_ball_lt_top.ne
  refine le_of_mul_le_mul_right ?_ hp
  calc
    _ = ∫ _ in A, ν.real C ∂μ := by rw [setIntegral_const,smul_eq_mul]; rfl
    _ = ∫ u in A, ∫ x in B, E.indicator (1 : unitaryGroup d ℂ × Matrix d d ℂ → ℝ) (u,x) ∂ν ∂μ :=
      setIntegral_congr_fun isOpen_ball.measurableSet (fun u hu => (h₁ u hu).symm)
    _ = ∫ x in B, ∫ u in A, E.indicator (1 : unitaryGroup d ℂ × Matrix d d ℂ → ℝ) (u,x) ∂μ ∂ν :=
      integral_integral_swap hj
    _ ≤ ∫ _ in B, ballMass d (h/2) ∂ν :=
      integral_mono hj.integral_prod_right (integrable_const _) h₂
    _ = _ := by
      rw [setIntegral_const,smul_eq_mul,ambient_size]
      unfold C
      ring

private lemma increment (n : ℕ) (f : ℕ → ℝ) (hn : 0 < n)
    (ht : f n ≤ 2^n*f 0) :
    ∃ j, j < n ∧ f (j+1) ≤ 2*f j := by
  by_contra! hf
  have hb : ∀ j, j ≤ n → 2^j*f 0 ≤ f j := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num : (0:ℝ) ≤ 2)).trans
        (hf j hj).le
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ',mul_assoc] at ht
  exact (hf k (Nat.lt_succ_self k)).not_ge (ht.trans
    (mul_le_mul_of_nonneg_left (hb k (Nat.le_succ _)) (by norm_num : (0:ℝ) ≤ 2)))

/-- Reciprocal relative width of an averaging shell. -/
def coneFactor (d : Type) [Fintype d] : ℝ := 12*(Fintype.card d : ℝ)^2

lemma one_le_coneFactor (d : Type) [Fintype d] [Nonempty d] : 1 ≤ coneFactor d := by
  have h : (1:ℝ) ≤ Fintype.card d := by exact_mod_cast Fintype.card_pos (α := d)
  unfold coneFactor
  linarith [one_le_pow₀ h (n := 2)]

/-- At one of the radii between h/2 and h, decreasing the radius
by one shell reduces the mass by at most a factor two. -/
theorem shell_exists (d : Type) [Fintype d] [DecidableEq d] [Nonempty d]
    {h : ℝ} (hh : 0 < h) :
    ∃ r : ℝ, 0 < r ∧ r ≤ h ∧ ballMass d r ≤ 2*ballMass d (r-h/coneFactor d) := by
  let n := 6*Fintype.card d ^ 2
  let a := h / coneFactor d
  let f := fun j : ℕ => ballMass d (h/2+(j:ℝ)*a)
  have hn : 0 < n := by unfold n; positivity
  have ha : 0 < a := div_pos hh (zero_lt_one.trans_le (one_le_coneFactor d))
  have he : (n:ℝ)*a = h/2 := by
    unfold a n coneFactor
    push_cast
    have hp : (0:ℝ) < Fintype.card d := by exact_mod_cast Fintype.card_pos (α := d)
    field_simp
    ring
  have ht : f n ≤ 2^n*f 0 := by
    unfold f
    rw [he,add_halves,Nat.cast_zero,zero_mul,add_zero]
    refine (mass_double d hh).trans (mul_le_mul_of_nonneg_right ?_ (ballMass_nonneg _ _))
    unfold n
    rw [pow_mul,pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  obtain ⟨j,hj,hj'⟩ := increment n f hn ht
  refine ⟨h/2+((j+1:ℕ):ℝ)*a,by positivity,?_,?_⟩
  · have hb := mul_le_mul_of_nonneg_right (show ((j+1:ℕ):ℝ) ≤ n by exact_mod_cast hj) ha.le
    linarith only [he,hb]
  · change ballMass d _ ≤ 2*ballMass d (_-a)
    rw [show h/2+((j+1:ℕ):ℝ)*a-a=h/2+(j:ℝ)*a by push_cast; ring]
    exact hj'

def coneRadius (d : Type) [Fintype d] [DecidableEq d] [Nonempty d] (h : ℝ) :=
  if hh : 0 < h then (shell_exists d hh).choose else h

lemma coneRadius_le (d : Type) [Fintype d] [DecidableEq d] [Nonempty d] (h : ℝ) :
    coneRadius d h ≤ h := by
  unfold coneRadius
  split
  · rename_i hh
    exact (shell_exists d hh).choose_spec.2.1
  exact le_rfl

lemma coneRadius_pos (d : Type) [Fintype d] [DecidableEq d] [Nonempty d]
    {h : ℝ} (hh : 0 < h) : 0 < coneRadius d h := by
  rw [coneRadius,dite_eq_left hh]
  exact (shell_exists d hh).choose_spec.1

lemma coneRadius_mass (d : Type) [Fintype d] [DecidableEq d] [Nonempty d]
    {h : ℝ} (hh : 0 < h) :
    ballMass d (coneRadius d h) ≤ 2*ballMass d (coneRadius d h-h/coneFactor d) := by
  rw [coneRadius,dite_eq_left hh]
  exact (shell_exists d hh).choose_spec.2.2

end Kpz.Profile.Scatter
