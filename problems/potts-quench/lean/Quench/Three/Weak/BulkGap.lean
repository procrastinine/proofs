module

public import Quench.Three.Weak.BulkCalibration
public import Quench.Potts.Columns.BlockDouble
public import Quench.Three.Pressure

/-!
# A uniform spatial partition test in the scaled field
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Magnetic

open Kubo Matrix Spectral SpinTorus Real
open scoped Classical Matrix.Norms.Operator

variable {N n : ℕ} {β R M b K s : ℝ} {f : Colour → ℝ} {g : Fin n → Colour → ℝ}

local notation "X" => (Fin n → Colour)

open Spatial
variable {B U Z : ℕ → ℝ} {k W L : ℕ → ℕ} {T z : ℝ} {a : Colour → ℝ}

/-- The width is a fixed number of thermal lengths selected by the
unperturbed spin gap. -/
theorem thermal_width (hβ : Tendsto B atTop atTop) :
    ∃ A : ℝ, 0 < A ∧ ∃ W : ℕ → ℕ, ∀ᶠ i in atTop,
      thermalRing (B i) ≤ W i ∧ velocity ell * B i ≤ W i ∧
      (W i:ℝ) ≤ A * (velocity ell * B i) ∧
      Spatial.ratio Colour (bulkEnergy Colour) (B i) (W i) < 1/4 := by
  have ht : Tendsto (fun L => exp (4*π/15*L)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by positivity : 0 < 4*π/15))
  obtain ⟨A,hA,h₀,h₁⟩ := ((eventually_gt_atTop 2).and
    ((ratio_lead.eventually_lt_const (by norm_num : (4:ℝ) < 5)).and
      (ht.eventually (eventually_gt_atTop 20)))).exists
  have hL : columnLimit A < 1/4 := by
    apply lt_of_mul_lt_mul_left _ (exp_pos (4*π/15*A)).le
    linarith
  have hp := zero_lt_two.trans hA
  obtain ⟨hn,hl⟩ := aspect_length hp
  have h := (ratio_aspect (bulkEnergy Colour) hn hp hl).eventually_lt_const hL
  have hb := hβ.const_mul_atTop speed_pos
  refine ⟨A,hp,fun i => ⌊A*(velocity ell*B i)⌋₊,?_⟩
  filter_upwards [hb.eventually h,hb.eventually (eventually_ge_atTop 1),ring_floor hβ]
    with i hi he hf
  rw [mul_div_cancel_left₀ _ speed_pos.ne'] at hi
  let v := velocity ell * B i
  have hv : 1 ≤ v := he
  have hv' := zero_lt_one.trans_le hv
  have hw : v ≤ ⌊A*v⌋₊ := by nlinarith [Nat.lt_floor_add_one (A*v)]
  refine ⟨?_,hw,Nat.floor_le (by positivity : 0 ≤ A*v),hi⟩
  rw [hf]
  exact_mod_cast (Nat.floor_le hv'.le).trans hw

/-- The perturbative condition is tested once, at the selected width,
and holds uniformly over centred unit spins. -/
theorem AxisBounded.small_bulk {A : ℝ} [NeZero n]
    (h : AxisBounded n β (fieldAmplitude β) M R)
    (hr : 0 < R) (hm : 0 < M) (hβ : 0 < β) (hb : 0 < fieldAmplitude β)
    (ha : ∑ i, a i = 0) (hv : FK.spinVariance a = 1)
    (hn : (n:ℝ) ≤ 2 * (A*(velocity ell*β)))
    (hz : 100*(M+1)*(2*π*|z| * (2*(A*(2*π))*6)) ≤ R) :
    BulkTilt β (fieldCoupling β * z) a n M := by
  have hl := fieldLength_pos hβ
  refine h.bulk hr hm hβ hb ha hv ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hz hl.le)
  calc
    _ ≤ 100*(M+1)*(2*π*|z| * ((2*(A*(velocity ell*β)))*6)) := by gcongr
    _ = _ := by unfold fieldLength;field_simp

theorem BulkTilt.comparison {h : ℝ} (hh : BulkTilt β h a n M)
    (hh' : BulkTilt β (2*h) a n M) (hm : 0 < M) :
    (1+1/2) * Slab.Z β (Slab.field β 0 a) n ≤ 2 * Slab.Z β (Slab.field β h a) n ∧
    (1+1/2) * Slab.Z β (Slab.field β (2*h) a) n ≤ 2 * Slab.Z β (Slab.field β h a) n := by
  rw [Slab.Z_field_zero]
  have hl := (abs_le.mp (hh.partition hm)).1
  have hu := (abs_le.mp (hh'.partition hm)).2
  constructor <;> linarith [ring_pos Colour (bulkEnergy Colour) β n]

variable {k m : ℕ}

theorem BulkTilt.doubled [NeZero m] {h : ℝ} (hh : BulkTilt β h a n M)
    (hh' : BulkTilt β (2*h) a n M) (he : Slab.RealTest β (Slab.field β h a) n (1/2))
    (hβ : 0 < β) (hn : 0 < n) (hk : 0 < k) (hm : m = k*n)
    (h₀ : AxisBounded (m+m) β (fieldAmplitude β) M R)
    (hr : 0 < R) (hM : 0 < M) (hf : ∑ i, f i = 0) (hv : FK.spinVariance f = 1) (t : ℝ) :
    Slab.Moment β (Slab.field β h a) (fieldAmplitude β)⁻¹ t f m
      ((M+1)*2^(2*k)) (R/6/2) := by
  obtain ⟨h₁,h₂⟩ := hh.comparison hh' hM
  refine he.doubled hβ hn hk hm (by norm_num) zero_lt_two hM h₁ h₂ ?_
  rw [Slab.Moment,Slab.X_field_zero,Slab.Z_field_zero]
  exact (h₀.detector hM hr.le hf hv ((Slab.centre m).castAdd m)
    (by positivity : 0 ≤ R/6) (by linarith)).evolve t

end Quench.Potts.Three.Magnetic
end
