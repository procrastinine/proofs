module

public import Squeezing.FieldGroundAxial
public import Squeezing.FieldGroundLimit

@[expose] public section

/-!
# The field scale of squeezing for a rotational magnet

For K + a Q² − h X the squared Wineland parameter cannot be smaller
than a constant times the larger of 1/N and √(h/(h+aN)). At fixed
contrast this is also an upper bound up to a constant. The lower bound
is uniform in K and in the contrast of the state.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators HybridCasimir Conjecture ChargeTorque
open scoped InnerProductSpace

variable {N : ℕ} {K : Op N} {e h a q m : ℝ} {ψ : Space N}

def ratio (N : ℕ) (a h : ℝ) : ℝ := Real.sqrt (h/(h+a*N))

theorem ratio_pos (N : ℕ) (ha : 0 ≤ a) (hh : 0 < h) : 0 < ratio N a h := by
  unfold ratio
  positivity

theorem ratio_sq (N : ℕ) (ha : 0 ≤ a) (hh : 0 < h) :
    (h+a*N)*(ratio N a h)^2 = h := by
  rw [ratio, Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (by positivity)]

theorem scale_bound (N : ℕ) (ha : 0 ≤ a) (hh : 0 < h) :
    momentScale N a h ≤ (h+a*N)*ratio N a h + a := by
  have ht := ratio_pos N ha hh
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [momentScale, Real.sq_sqrt (by positivity)]
  linarith only [congrArg (fun x : ℝ => (h+a*N)*x) (ratio_sq N ha hh),
    (by positivity : 0 ≤ a*(h+a*N)*ratio N a h)]

/-- The estimate is uniform over all ground states, including
superpositions with different eigenvalues of the rotational part. -/
theorem axial_crossover (hk : Rotational K) (g : Ground (field (system K a) (jx N) h) e ψ)
    (ha : 0 ≤ a) (hh : 0 < h) :
    ‖jz N ψ‖^2 ≤ N * ratio N a h / 2 + 3/4 := by
  have hV := (axial_bounds hk g ha hh).2
  have hs := mul_le_mul_of_nonneg_left (scale_bound N ha hh) (Nat.cast_nonneg N)
  apply (mul_le_mul_iff_of_pos_left (show 0 < 2*(h+a*N) by positivity)).mp
  linarith only [hV,hs,hh]

theorem transverse_crossover (hk : Rotational K) (g : Ground (field (system K a) (jx N) h) e ψ)
    (ha : 0 ≤ a) (hh : 0 < h) (ht : 1 ≤ N * ratio N a h) :
    ratio N a h * (‖jy N ψ‖^2 + ‖jz N ψ‖^2) ≤ 4 * expval (jx N) ψ := by
  let t := ratio N a h
  have ht0 : 0 < t := ratio_pos N ha hh
  have he : (h+a*N)*t^2 = h := ratio_sq N ha hh
  have ha' : a*t ≤ h := by
    have h₀ := mul_le_mul_of_nonneg_left ht (mul_nonneg ha ht0.le)
    change a*t*1 ≤ a*t*(N*t) at h₀
    linarith only [he,h₀,mul_nonneg hh.le (sq_nonneg t)]
  have hS : t*momentScale N a h ≤ 3*h/2 := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [mul_pow, momentScale, Real.sq_sqrt (by positivity)]
    linarith only [congrArg (fun x : ℝ => h*x) he,
      pow_le_pow_left₀ (mul_nonneg ha ht0.le) ha' 2, sq_nonneg h]
  have hV := (axial_bounds hk g ha hh).1
  have hW := y_moment_sharp hk g ha hh
  have hM := (spin_sign (charge hk a)).mean_nonneg g hh
  change t * _ ≤ _
  apply (mul_le_mul_iff_of_pos_left hh).mp
  linarith only [mul_le_mul_of_nonneg_left hV ht0.le, mul_le_mul_of_nonneg_left hW ht0.le,
    mul_le_mul_of_nonneg_left hS hM, mul_le_mul_of_nonneg_left ha' hM, mul_nonneg hh.le hM]

/-- A small contrast cannot improve the scaling. -/
theorem crossover_floor (hk : Rotational K) (g : Ground (field (system K a) (jx N) h) e ψ)
    (ha : 0 ≤ a) (hh : 0 < h) (hn : 0 < (N:ℝ)) (hw : squeezeWitness ψ q) :
    1 ≤ q*N ∧ ratio N a h ≤ 72*q := by
  have hq := heisenberg g.unit hw
  obtain ⟨hq0,hc⟩ := readout_cost hw
  refine ⟨hq, ?_⟩
  let t := ratio N a h
  let M := expval (jx N) ψ
  let U := ‖jy N ψ‖^2 + ‖jz N ψ‖^2
  let R := M^2 + (expval (jy N) ψ)^2 + (expval (jz N) ψ)^2
  have ht0 : 0 < t := ratio_pos N ha hh
  rcases le_total (N*t) 1 with ht | ht
  · apply (mul_le_mul_iff_of_pos_left hn).mp
    change N*t ≤ _
    linarith only [ht,hq]
  have hU : t*U ≤ 4*M := transverse_crossover hk g ha hh ht
  have hM : 0 ≤ M := (spin_sign (charge hk a)).mean_nonneg g hh
  have hm : M ≤ N/2 := (abs_le.mp (mean_magnitude ψ g.unit)).2
  have hR : R ≤ M^2 + U := by
    have hb (A : Op N) : (expval A ψ)^2 ≤ ‖A ψ‖^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (mean_le_norm A g.unit) 2
    unfold R U
    linarith only [hb (jy N),hb (jz N)]
  have hUN : U ≤ 4*N*M := by
    apply (mul_le_mul_iff_of_pos_left ht0).mp
    linarith only [hU,mul_le_mul_of_nonneg_left ht hM]
  have hRN : R ≤ 9*N*M/2 := by
    linarith only [hR,hUN,mul_le_mul_of_nonneg_left hm hM]
  have hM' : 0 < M := by
    have hR' : 0 < R := hw.1
    by_contra! h
    linarith only [hR',hRN,mul_nonpos_of_nonneg_of_nonpos hn.le h]
  change N*M^2 ≤ 4*q*R*U at hc
  have hU0 : 0 ≤ U := by unfold U; positivity
  apply (mul_le_mul_iff_of_pos_left (show 0 < (N:ℝ)*M^2 by positivity)).mp
  change _ * t ≤ _
  linarith only [mul_le_mul_of_nonneg_right hc ht0.le,
    mul_le_mul_of_nonneg_left hRN (show 0 ≤ q*t*U by positivity),
    mul_le_mul_of_nonneg_left hU (show 0 ≤ q*N*M by positivity)]

def crossoverCost (N : ℕ) (a h m : ℝ) : ℝ :=
  (1/(2*m)+1)^2 / m^2 * (ratio N a h/2 + 3/(4*N))

theorem crossover_upper (hk : Rotational K) (g : Ground (field (system K a) (jx N) h) e ψ)
    (ha : 0 ≤ a) (hh : 0 < h) (hn : 0 < (N:ℝ)) (hm : 0 < m)
    (hx : m*N ≤ expval (jx N) ψ) : squeezeWitness ψ (crossoverCost N a h m) := by
  let B := N * ratio N a h / 2 + 3/4
  have hb : 0 ≤ B := (sq_nonneg _).trans (axial_crossover hk g ha hh)
  have hv : ‖jz N ψ‖ ≤ Real.sqrt B := Real.le_sqrt_of_sq_le (axial_crossover hk g ha hh)
  have he : tiltCost m (Real.sqrt B) / N = crossoverCost N a h m := by
    unfold tiltCost crossoverCost
    rw [show Real.sqrt B/(2*m)+Real.sqrt B = (1/(2*m)+1)*Real.sqrt B by ring,
      mul_pow, Real.sq_sqrt hb]
    unfold B
    field_simp
  rw [← he]
  exact tilted_witness hn hm g.unit hx hv

end Squeezing.FieldGround
