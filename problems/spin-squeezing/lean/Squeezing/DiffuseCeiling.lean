module

public import Squeezing.DiffuseStability

@[expose] public section

/-!
# A quantitative pressure ceiling for perturbed easy-plane couplings
-/

noncomputable section
namespace Squeezing.DiffuseSpin
open Filter ChainOperators Exchange Mixed
open scoped Topology InnerProductSpace

variable {N : ℕ} {p : ℝ}

open GraphEnergy SpinTraces HybridCasimir OAT TowerIdentity Velocity GuardHilbert Conjecture
open Ward hiding ad
variable {H A : Op N} {k : ℕ} {J R t : ℝ}
open MixedNoise GraphEnergy.Thermal
variable {B : Op N}
variable {n : ℕ → ℕ} {ρ : ∀ i, Op (n i)} {r s e : ℕ → ℝ}
open GraphDynamics GraphEnergy.MeanField
variable {P : ∀ i, Mat (n i)} {c Jz β : ℝ}
open Layer.Thermal
open Velocity.Pointer hiding slope
variable {u v x b : ℝ} {T : Mat N}
variable {B m a : ℝ}
open HybridGibbs

def volumeCost (B : ℝ) := 9+3*B/2+3*B^2

theorem width_fourth (T : Mat N) : width T ^ 4 * N = frob T ∨ N = 0 := by
  rcases eq_or_ne N 0 with h|h
  · exact Or.inr h
  left
  rw [show (4:ℕ)=2*2 by rfl,pow_mul,width,Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (div_nonneg (frob_nonneg _) (Nat.cast_nonneg _)),div_mul_cancel₀ _ (by positivity)]

theorem rate_error (ht : Regular T 0) (hn : 0 < N)
    (hw : width T ≤ 1) (hv : 0 ≤ v) (hu : v ≤ u) (hb : u ≤ B) :
    MeanField.error N (3*B/2) (width T) (sizeSq (u • T) (u • T) (v • T)) ≤
      N * volumeCost B * width T := by
  have hf := frob_one ht hn
  have he := (width_fourth T).resolve_right hn.ne'
  have hp := width_pos ht hn
  have hs := hv.trans hu
  have ht' : frob T ≤ N * width T := by
    rw [←he,mul_comm (N:ℝ)]
    exact mul_le_mul_of_nonneg_right (pow_le_of_le_one hp.le hw (by decide : 4 ≠ 0))
      (Nat.cast_nonneg _)
  have hq : sizeSq (u • T) (u • T) (v • T) ≤ 3 * B^2 * frob T := by
    rw [sizeSq,frob_scale,frob_scale]
    have hg (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ B) := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hy hy' 2) (frob_nonneg T)
    linarith only [hg u hs hb,hg v hv (hu.trans hb)]
  have hh : sizeSq (u • T) (u • T) (v • T)/(16*width T^2) ≤ 3 * B^2 * N * width T := by
    rw [div_le_iff₀ (by positivity)]
    refine hq.trans ?_
    rw [←he]
    have hw' := mul_le_mul_of_nonneg_left hw (show 0 ≤ 3*B^2*N*width T^3 by positivity)
    linarith only [hw',show 0 ≤ 3*B^2*N*width T^3 by positivity]
  unfold MeanField.error volumeCost
  linarith only [hh,hf,ht']

theorem local_top (ht : Regular T 0) (hn : 0 < N) (hv : 0 ≤ v) (hu : v ≤ u) (hb : u ≤ B) :
    Local (v • T) B ∧ Top (v • T) u := by
  have hx := perturbed_local ht le_rfl hn (a:=v) (b:=0) (L:=B)
    (by rw [abs_zero,add_zero,abs_of_nonneg hv];exact hu.trans hb)
  have hy := perturbed_top (pointwise_gap ht hn) hn hv (b:=0) (L:=u)
    (by rw [mul_zero]) (by rwa [add_zero])
  simpa only [perturbed,zero_smul,add_zero] using And.intro hx hy

theorem tilted_upper (ht : Regular T 0) (hn : 0 < N) (hw : width T ≤ 1)
    (hm : Phase u m) (hv : 0 ≤ v) (hu : v ≤ u+a) (hb : u+a ≤ B) (hb' : u ≤ B) :
    Capped (coupling T (u+a) v)
      (N*(pressure u m + a*m^2 + tiltCost B*a^2) + N * volumeCost B * width T) := by
  obtain ⟨w,hh⟩ := stability hm hb' a
  have hx := local_top ht hn (hv.trans hu) le_rfl hb
  have hz := local_top ht hn hv hu hb
  have hB := hv.trans (hu.trans hb)
  intro σ d
  exact (upper_bound hh hB hx.1 hx.1 hz.1 hx.2 hx.2 hz.2 (width_pos ht hn) hw σ d).trans
    (add_le_add le_rfl (rate_error ht hn hw hv hu hb))

end Squeezing.DiffuseSpin
