module

public import Quench.Three.Weak.Control
public import Quench.Potts.Columns.BlockThermodynamic
public import Quench.Kubo.TiltCenter

/-!
# Thermal calibration of homogeneous field perturbations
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

/-- On a volume of order `k` thermal lengths, a small perturbation
of the pressure requires only `k * |z|` small. -/
def BulkTilt (β h : ℝ) (a : Colour → ℝ) (n : ℕ) (M : ℝ) :=
  BoundedTilt (M * trace (heatMatrix Colour n β)) (exponent Colour n β)
    (Kubo.embed (Fin n → Colour) (β • (h • spinField (fun _ => a)))) (100*(M+1))

theorem uniform_size (hv : FK.spinVariance a = 1) (n : ℕ) :
    fieldSize (fun _ : Fin n => a) ≤ n * (6:ℝ) := by
  rw [fieldSize,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (spin_size hv) (by positivity)

theorem AxisBounded.bulk [NeZero n] (h : AxisBounded n β (fieldAmplitude β) M R)
    (hr : 0 < R) (hm : 0 < M) (hβ : 0 < β) (hb : 0 < fieldAmplitude β)
    (ha : ∑ i, a i = 0) (hv : FK.spinVariance a = 1)
    (hk : 100*(M+1)*(2*π*|z| * ((n:ℝ)*6)) ≤ R * fieldLength β) :
    BulkTilt β (fieldCoupling β * z) a n M := by
  have hl := fieldLength_pos hβ
  have hs : 0 < 100*(M+1) := by positivity
  have he : 100*(M+1)*(|2*π/fieldLength β * z| * fieldSize (fun _ : Fin n => a)) ≤ R := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π/fieldLength β)]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (uniform_size hv n)
      (by positivity : 0 ≤ 2*π/fieldLength β * |z|)) hs.le).trans ?_
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,mul_div_assoc',div_le_iff₀ hl]
    exact hk
  have hh := h.field hm hr.le (fun _ => ha) hs.le he
  rw [BulkTilt,map_smul,map_smul,smul_smul,← mul_assoc,field_strength hβ hb,mul_right_comm]
  exact hh

theorem partition_identity (β : ℝ) (n : ℕ) :
    massTrace (exponent Colour n β) = trace (heatMatrix Colour n β) := by
  rw [massTrace,exponent,← embed_exp,embed_trace,Complex.ofReal_re]
  rfl

theorem BulkTilt.partition {h : ℝ} (hh : BulkTilt β h a n M) (hm : 0 < M) :
    |Slab.Z β (Slab.field β h a) n - ring Colour (bulkEnergy Colour) β n| ≤
      ring Colour (bulkEnergy Colour) β n / 100 := by
  rw [Slab.Z,Slab.X_field]
  exact BoundedTilt.mass_change hh (exponent_hermitian _ _ _) (partition_identity _ _) hm

theorem BulkTilt.test {h : ℝ} (hh : BulkTilt β h a n M)
    (hh' : BulkTilt β h a (2*n) M) (hm : 0 < M)
    (hp : Spatial.ratio Colour (bulkEnergy Colour) β n < 1/4) :
    Slab.RealTest β (Slab.field β h a) n (1/2) := by
  have hu := (abs_le.mp (hh.partition hm)).2
  have hl := (abs_le.mp (hh'.partition hm)).1
  rw [ratio_lt_iff] at hp
  unfold Slab.RealTest
  refine lt_of_le_of_lt (pow_le_pow_left₀ (Slab.Z_pos _ _ _).le (show
    Slab.Z β (Slab.field β h a) n ≤ 101/100 * ring Colour (bulkEnergy Colour) β n
    by linarith) 2) ?_
  rw [mul_pow]
  linarith [ring_pos Colour (bulkEnergy Colour) β (2*n)]

end Quench.Potts.Three.Magnetic
end
