module

public import Squeezing.SpectrumReadout
public import Squeezing.SpectrumVelocity

@[expose] public section

/-!
# A spectral characterization for a sequence of quantum magnets
-/

noncomputable section
namespace Squeezing.RotationSpectrum
open Filter
open scoped Topology

open ChainOperators Conjecture

/-- Each Hamiltonian may have additional degrees of freedom. The charge
increment in physical units is one, and in normalized units it is d.step. -/
structure Sample (d : Scale) (β r : ℝ) where
  size : ℕ → ℕ
  m : ∀ n, Magnet (size n)
  temp : 0 < β
  ratio : 0 < r

variable {d : Scale} {β r : ℝ}

/-- Four static operator estimates. They can all be checked before choosing
joint eigenvectors or a sequence of observation times. -/
structure Static (s : Sample d β r) : Prop where
  radius : Tendsto (fun n => (s.m n).radial β) atTop (𝓝 0)
  comm : Tendsto (fun n => ‖star (s.m n).A*(s.m n).A -
    (s.m n).A*star (s.m n).A‖ / d.step n) atTop (𝓝 0)
  variance : Tendsto (fun n => r*(d.step n^2*gibbs (s.m n).H ((s.m n).Q^2) β))
    atTop (𝓝 1)
  speed : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, (s.m n).gapMoment β ≤ C*d.step n^2

namespace Sample

variable (s : Sample d β r)

def spectrum (b : ∀ n, (s.m n).Frame) (n : ℕ) :=
  (b n).data s.temp s.ratio (d.pos n)

theorem ordered (h : Static s) (b : ∀ n, (s.m n).Frame) : Ordered d (s.spectrum b) := by
  constructor
  · have ht : Tendsto (fun n => Real.sqrt ((s.m n).radial β)) atTop (𝓝 0) := by
      simpa using h.radius.sqrt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n => Finset.sum_nonneg fun i _ => mul_nonneg ((s.spectrum b n).prob i)
        (abs_nonneg _)) (fun n => ?_)
    exact Real.le_sqrt_of_sq_le ((b n).defect s.temp s.ratio (d.pos n))
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.comm
      (fun n => div_nonneg ?_ (d.pos n).le) (fun n =>
        div_le_div_of_nonneg_right ((b n).asymmetry s.temp s.ratio (d.pos n)) (d.pos n).le)
    exact Finset.sum_nonneg fun i _ => mul_nonneg ((s.spectrum b n).prob i) (abs_nonneg _)
  · simpa only [spectrum,Magnet.Frame.moment] using h.variance
  obtain ⟨C,hC,hs⟩ := h.speed
  have hβ := s.temp
  have hr := s.ratio
  refine ⟨(β/r)^2*C,by positivity,?_⟩
  filter_upwards [hs] with n hn
  have hd := d.pos n
  rw [spectrum,Magnet.Frame.gaps]
  apply (mul_le_mul_of_nonneg_left hn (sq_nonneg _)).trans_eq
  field_simp

/-- Scaled thermal displacement computed directly with the propagator. -/
def response (n : ℕ) (u : ℝ) :=
  r*(s.m n).travel β (u*(β/(r*d.step n))) / u^2

theorem response_eq (b : ∀ n, (s.m n).Frame) {u : ℕ → ℝ} (hu : Window d u) :
    (fun n => s.response n (u n)) = fun n => (s.spectrum b n).law.power (u n) := by
  funext n
  exact ((b n).power s.temp s.ratio (d.pos n) (hu.pos n)).symm

/-- The criterion is independent of the choice of simultaneous eigenvectors. -/
theorem motion_iff (h : Static s) (b : ∀ n, (s.m n).Frame) :
    (∃ u : ℕ → ℝ, Window d u ∧ Tendsto (fun n => s.response n (u n)) atTop (𝓝 1)) ↔
    Tendsto (fun n => (s.spectrum b n).law.joint) atTop (𝓝 (jointNormal r)) := by
  rw [← (s.ordered h b).joint_iff]
  exact exists_congr fun _ => and_congr_right fun hu => by rw [s.response_eq b hu]

theorem full_motion_iff (h : Static s) (b : ∀ n, (s.m n).Frame) :
    (∀ u : ℕ → ℝ, Window d u → Tendsto (fun n => s.response n (u n)) atTop (𝓝 1)) ↔
    Low d (fun n => (s.spectrum b n).law) 1 := by
  rw [← (s.ordered h b).every_iff]
  exact forall_congr' fun _ => forall_congr' fun hu => by rw [s.response_eq b hu]

theorem gain_iff (h : Static s) (b : ∀ n, (s.m n).Frame)
    (w : (ℕ → ℝ) → ℕ → Readout) {p v : ℝ}
    (hw : ∀ u, Window d u → Entries (w u) (fun n => s.response n (u n)) p v) :
    (∃ u, Window d u ∧ Gain (w u)) ↔
    Tendsto (fun n => (s.spectrum b n).law.joint) atTop (𝓝 (jointNormal r)) := by
  apply (s.ordered h b).witness_iff w (p:=p) (v:=v)
  exact fun u hu => by rw [←s.response_eq b hu]; exact hw u hu

end Sample

end Squeezing.RotationSpectrum
