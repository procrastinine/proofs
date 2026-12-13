module

public import Squeezing.GraphEnergySharpFrame
public import Squeezing.GraphEnergySharpProducts

@[expose] public section

/-!
# Simultaneous measurements along one spin axis

We choose a common eigenbasis of the site spins and apply the product
of the spectral windows to all spatial modes. The total squared error
is bounded by the number of modes without an orthogonality assumption.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Sharp
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {A : Single} {σ T : Op N} {w : Space N}

/-- A simultaneous spectral representation of the single-site spins. -/
structure Panel (N : ℕ) (A : Single) where
  axis : Axis A
  b : OrthonormalBasis (Fin (2^N)) ℂ (Space N)
  m : Fin (2^N) → Fin N → ℝ
  config : ∀ k, Configuration A (m k) (b k)

theorem panel_exists (N : ℕ) (ha : Axis A) : Nonempty (Panel N A) := by
  obtain ⟨b,e,he⟩ := Axial.joint_basis (spin_dimension N) (site A) (site_symmetric ha) (parallel A)
  refine ⟨⟨ha,b,fun k i => e i k,fun k => ⟨fun i => he i k,fun i => ?_⟩⟩⟩
  rw [←level_expval _ _ _ (b.norm_eq_one k) (he i k)]
  exact (QuarticThermal.Distance.norm_bound _ _ (b.norm_eq_one k)).trans (ha.site_norm i)

def losses (A : Single) (v : ι → Fin N → ℝ) (t : ι → ℝ) :=
  ∑ i, deviation (row A (v i)) (t i)

omit [DecidableEq ι] in
theorem losses_symm (ha : Axis A) (v : ι → Fin N → ℝ) (t : ι → ℝ) :
    (losses A v t).toLinearMap.IsSymmetric :=
  sum_symm fun _ => deviation_symm (row_symmetric ha _) _

namespace Panel
variable (p : Panel N A) (v : ι → Fin N → ℝ)

def read (u : Fin N → ℝ) : Readout (row A u) := ⟨p.b,fun k => value u (p.m k),
  fun k => (p.config k).level u,row_symmetric p.axis u⟩

def coordinates (k : Fin (2^N)) (i : ι) := value (v i) (p.m k)

def records (i : ι) := (p.read (v i)).record

abbrev Record := Outcomes (p.records v)

def P (n : p.Record v) := Velocity.spectral p.b (fun k => amplitude n (p.coordinates v k))

omit [Fintype ι] [DecidableEq ι] in
theorem covered (k : Fin (2^N)) (i : ι) :
    grid (p.coordinates v k i) ⊆ p.records v i := (p.read (v i)).covered k

omit [DecidableEq ι] in
theorem level (n : p.Record v) (k) :
    p.P v n (p.b k) = (amplitude n (p.coordinates v k):ℂ) • p.b k :=
  Velocity.spectral_level _ _ _

theorem complete : Measurement (p.P v) := by
  refine ⟨fun n v w => (Velocity.spectral_move _ _ _ _).symm,?_⟩
  apply basis_ext p.b
  intro k
  simp only [sum_apply,mul_apply_eq_comp,p.level,map_smul,smul_smul]
  simp only [←sq,←Complex.ofReal_pow,←Finset.sum_smul,←Complex.ofReal_sum,one_apply_eq_self]
  rw [amplitude_unit (p.covered v k),Complex.ofReal_one,one_smul]

omit [DecidableEq ι] in
theorem act {y : ι → ℝ} (h : ∀ i, row A (v i) w = (y i:ℂ) • w) (n : p.Record v) :
    p.P v n w = (amplitude n y:ℂ) • w := by
  apply p.b.repr.injective
  ext k : 1
  rw [OrthonormalBasis.repr_apply_apply,OrthonormalBasis.repr_apply_apply,P,
    Velocity.spectral_coeff,inner_smul_right]
  by_cases hz : inner ℂ (p.b k) w = 0
  · rw [hz,mul_zero,mul_zero]
  have he : p.coordinates v k = y := funext fun i =>
    ((p.read (v i)).coeff (h i) k).resolve_left hz
  rw [he]

theorem compress_level {B : p.Record v → Op N} {f : p.Record v → ℝ} {k : Fin (2^N)}
    (h : ∀ n, B n (p.b k) = (f n:ℂ) • p.b k) :
    compress (p.P v) B (p.b k) =
      ((∑ n : p.Record v, amplitude n (p.coordinates v k)^2 * f n : ℝ):ℂ) • p.b k := by
  rw [Complex.ofReal_sum,Finset.sum_smul,compress,sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_apply_eq_comp,mul_apply_eq_comp,p.level,map_smul,h,map_smul,map_smul,p.level]
  push_cast
  module

theorem single_error (d : Density σ) (i : ι) :
    mean σ (compress (p.P v) (fun n => deviation (row A (v i)) (n i).val)) ≤ 1 := by
  have h (k) (n : p.Record v) :
      deviation (row A (v i)) (n i).val (p.b k) =
        (((p.coordinates v k i-(n i).val)^2:ℝ):ℂ) • p.b k :=
    deviation_eigen ((p.config k).level _) _
  rw [Density.mean_eigen p.b (fun k => p.compress_level v (h k))]
  apply le_trans _ (d.trace_in p.b).le
  exact Finset.sum_le_sum fun k _ =>
    mul_le_of_le_one_right (d.nonneg _) (amplitude_error (p.covered v k) i)

theorem error (d : Density σ) :
    mean σ (compress (p.P v) (fun n => losses A v (fun i => (n i).val))) ≤ Fintype.card ι := by
  have hu := Finset.sum_le_sum (s:=Finset.univ) fun i _ => p.single_error v d i
  have he : compress (p.P v) (fun n => losses A v (fun i => (n i).val)) =
      ∑ i, compress (p.P v) (fun n => deviation (row A (v i)) (n i).val) := by
    simp only [compress,losses,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_comm
  rw [he,mean_sum]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] using hu

end Panel

end Squeezing.GraphEnergy.Sharp
