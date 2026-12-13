module

public import Quench.Three.Contact.Square
public import Quench.Three.Contact.Profile
public import Quench.Three.Spin.AxisBound
public import Quench.Three.Vacuum.Limit

/-!
# From the limiting spin law to the finite vacuum block

The unrestricted vacuum row dominates the spatially averaged one.
At any positive time the former converges to the axis profile. The
contact bound for the latter then allows averaging down to time zero.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Magnetic

open Real SpinTorus FK Spectral RowSpectrum Modular

variable {f : Colour → ℝ} {γ ζ z L d : ℝ}

variable {ι : Type*} {v : Ultrafilter ι} {N J : ι → ℕ} [∀ i, NeZero (N i)]
  {S : ∀ i, RowSpectrum Colour (N i)} {a : ℝ} {w : Weights}

def vacuumCap := exp (2*π/15) * (2/(1-4/15))

theorem vacuumCap_pos : 0 < vacuumCap := by unfold vacuumCap;norm_num;positivity

theorem Reference.away (h : Reference f γ ζ) (hn : Tendsto N v atTop)
    (ho : ∀ i, (S i).Orthonormal)
    (ht : HasTable v S f (fun i => ceiling f γ (N i)) w)
    (hp : HasProfile w a) (ha : 0 ≤ a)
    (hj : Tendsto (fun i => (J i:ℝ)/N i) v (𝓝 z)) (hz : 0 < z) :
    Away v N (fun i t => vacuumSlice (S i) f (J i) t / ceiling f γ (N i))
      (exp (2*π/15)*a) (4/15) := by
  intro T r hr hT y hy
  have h₁ : 0 < 2*π*r := mul_pos (by positivity) hr.1
  have h₂ : 2*π*r < 2*π := mul_lt_of_lt_one_right (by positivity) hr.2
  have h₃ : Tendsto (fun i => (T i:ℝ)/N i) v (𝓝 ((2*π*r)/(2*π))) := by
    rwa [mul_div_cancel_left₀ _ (by positivity)]
  have hA : ∀ᶠ i in v, 0 < ceiling f γ (N i) :=
    .of_forall fun _ => ceiling_pos h.centred h.unit _ (NeZero.pos _)
  have hb := h.axisBound (n := N) hn one_pos one_pos
    (.of_forall (fun _ => by simp)) (.of_forall (fun _ => by simp))
  have hv := ht.vacuum_limit hn ho hA hb h₃ h₁ h₂
  change Tendsto _ _ (𝓝 (exp (2*π/15)*(∑' b, timeTerm w (2*π*r) b))) at hv
  rw [(hp _ h₁).tsum_eq,← mul_assoc] at hv
  have he := (mul_le_mul_of_nonneg_left (profile_upper hr.1)
    (show 0 ≤ exp (2*π/15)*a by positivity)).trans_lt hy
  filter_upwards [hv.eventually (gt_mem_nhds he),hA,hj.eventually (lt_mem_nhds hz)]
    with i hi hA hj
  have hj' : 0 < J i := by
    by_contra! hh
    change 0 < (J i:ℝ)/N i at hj
    simp [Nat.eq_zero_of_le_zero hh] at hj
  refine le_trans ?_ hi.le
  exact div_le_div_of_nonneg_right ((S i).markSlice_axis _ _ hj' _ _ _) hA.le

theorem Reference.block_upper (h : Reference f γ ζ) (hs : ζ+γ < 2)
    (hn : Tendsto N v atTop) (ho : ∀ i, (S i).Orthonormal)
    (ht : HasTable v S f (fun i => ceiling f γ (N i)) w)
    (hp : HasProfile w a) (ha : 0 ≤ a)
    (hj : Tendsto (fun i => (J i:ℝ)/N i) v (𝓝 z)) (hz : z ∈ Set.Ioo (0:ℝ) (1/2))
    (hd : vacuumCap*a*z^(-(4/15:ℝ)) < d) :
    ∀ᶠ i in v, vacuumBlock (S i) f (J i) ≤ d * ceiling f γ (N i) := by
  have hu := h.square_upper hs hn ho hj hz (h.away hn ho ht hp ha hj hz.1)
    (by positivity) (d := d) (by unfold vacuumCap at hd; convert hd using 1;ring)
  exact hu.mono fun i hi => (div_le_iff₀ (ceiling_pos h.centred h.unit _ (NeZero.pos _))).mp hi

end Quench.Potts.Three.Magnetic
end
