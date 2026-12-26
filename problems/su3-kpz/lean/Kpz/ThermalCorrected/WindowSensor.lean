import Kpz.YangianCorrected.ReadMixed
import Kpz.YangianCorrected.ReadPair
import Kpz.ThermalCorrected.RegisterFamily
import Kpz.ThermalCorrected.CurrentBlock

/-!
# Measuring the rotation at the first site of a cut

A nonzero spin at one site suffices to compare a register with the
physical window. If the sign is invisible at a site, it acts by a
scalar on each of the windows adjacent to the cut.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
attribute [local instance 100] LieRing.ofAssociativeRing
open StringAtlas

variable {d : ℕ} [NeZero d] {S : Cartesian (One d)} {γ : Type} (P : Pattern S γ)

theorem windowSpin_merge (k l : ℕ) (a : Axis) :
    windowSpin P (k+l) a = (Spin.pairSpin (windowSpin P k) (windowSpin P l) a).submatrix
      (cfgSplit d (rfl : k+l = k+l)) (cfgSplit d (rfl : k+l = k+l)) := by
  ext
  simp [windowSpin_split]

theorem window_pure {n : ℕ} (hp : Spin.Pure (windowSpin P 1) n) {w : ℕ} (hw : 1 ≤ w) :
    ∃ m, Spin.Pure (windowSpin P w) m := by
  induction w, hw using Nat.le_induction with
  | base => exact ⟨n,hp⟩
  | succ w _ ih =>
    obtain ⟨m,hm⟩ := ih
    exact ⟨m+n,(hm.pair hp).rename _ (windowSpin_merge P w 1)⟩

theorem window_sensor (hn : S 2 ≠ 0) {w : ℕ} (hw : 1 ≤ w)
    (A : Spin.Atlas (windowSpin P 1)) (B : Spin.Atlas (windowSpin P w)) :
    ∃ p : Sensor (windowSpin P w) (windowSpin P (w+1)), Inner p 1 := by
  let X := SpinMoment.spinOn S 1 0 1
  have hv : Cartesian.Vector X X := SpinMoment.site_vector P.spin 0
  have hx : X 2 ≠ 0 := by
    rw [show X = Pattern.spinAt S 1 0 from Pattern.spin_one S 1 0]
    exact fun h => hn (loc_inj (0:Fin 1) h)
  have hd : Spin.Reads (windowSpin P 1) (Spin.siteMeasurements X) false ∨
      (∃ n, Spin.Pure (windowSpin P 1) n ∧ Spin.Reads (windowSpin P 1) (Spin.siteMeasurements X) true) := by
    rw [window_basis]
    exact Spin.site_reads hv hx (scalar_vector hv)
  rw [Nat.add_comm w 1]
  let D := fun i => padL d 0 (1+w) 0 1 (Spin.siteMeasurements X i)
  have hr {b : Bool} (h : Spin.Reads (windowSpin P 1) (Spin.siteMeasurements X) b) :
      Spin.Reads (windowSpin P (1+w)) D b := by
    simp only [D,pad_cfg_left (rfl : 1+w = 1+w)]
    exact Spin.Reads.rename (h.pair A B) _ (windowSpin_merge P 1 w)
  refine ⟨{ ι := _, D := D, detects := ?_ },fun i j hj => pad_before _ j hj⟩
  rcases hd with he|⟨n,hp,he⟩
  · exact Or.inl (hr he)
  · obtain ⟨m,hm⟩ := window_pure P hp hw
    exact Or.inr ⟨m,n+m,hm,(hp.pair hm).rename _ (windowSpin_merge P 1 w),hr he⟩

end Kpz.ThermalCorrected
