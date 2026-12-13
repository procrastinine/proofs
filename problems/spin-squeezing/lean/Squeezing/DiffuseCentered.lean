module

public import Squeezing.DiffuseReorder

@[expose] public section

/-!
# Control of the two-spin remainder by the Frobenius norm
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
open Parity HybridProduct GraphCost
variable {K : Op N} {T : Mat N} {L : ℝ}

theorem len_add_triple {ι : Type*} [Fintype ι] {x y z : ℝ}
    {a b c : ι → Op N} (hp : 0 ≤ p) (hu : p ≤ 1)
    (ha : len (fun i => amplitude H p t (a i)) ≤ x)
    (hb : len (fun i => amplitude H p t (b i)) ≤ y)
    (hc : len (fun i => amplitude H p t (c i)) ≤ z) :
    len (fun i => amplitude H p t (a i + b i + c i)) ≤ x+y+z := by
  let D := amplitude H p t
  refine (len_upper (fun _ => amp_pos _ _ _ _) (fun i => (amp_add hp hu H t _ _).trans
    (add_le_add (amp_add hp hu H t (a i) (b i)) le_rfl))).trans ?_
  exact (len_add (fun i => D (a i) + D (b i)) (fun i => D (c i))).trans (add_le_add
    ((len_add _ _).trans (add_le_add ha hb)) hc)

def coefficient (L t G : ℝ) := G * G + G * (G + L * |t| * G^2) + 2 * G

theorem centered (hk : Rotational K) (hb : Bonds T L) (a : Expansion K k J R)
    (hp : 0 ≤ p) (hu : p ≤ 1) (t : ℝ) :
    amplitude (system K T) p t (remainder T p) ≤ coefficient L t (growth k J L t) * radius T := by
  have he := system_symmetric hk T
  have hx := system_expansion a hb
  have hh := (growth_pos k J L t).le
  refine (amp_poincare he hp hu (remainder_symmetric hb p)
    (odd_mean (system_reflection hk T) (remainder_odd T p) p t)).trans ?_
  simp only [reorder hb.symm]
  have h₁ := (field_len he hx hp hu true (fun i => row Z (T i)) t).trans
    (mul_le_mul_of_nonneg_left (z_total hk hb a hp hu t) hh)
  have h₂ := (field_len he hx hp hu false (fun i => field X (p/2) (T i)) t).trans
    (mul_le_mul_of_nonneg_left (x_total hk hb a hp hu t) hh)
  have h₃ := double_len he hx hp hu T t
  refine (len_add_triple hp hu h₁ h₂ h₃).trans_eq ?_
  unfold coefficient growth
  ring

def deviation (T : Mat N) (a : ℝ) := radius T + len (defect T a)

theorem deviation_pos (T : Mat N) (a : ℝ) : 0 ≤ deviation T a :=
  add_nonneg (radius_pos _) (len_pos _)

def slopeError (H : Op N) (p d : ℝ) :=
  torque H (jy N) - ((p*d/2:ℝ):ℂ) • jz N

theorem slope_bound (hk : Rotational K) (hb : Bonds T L) (a : Expansion K k J R)
    (hp : 0 ≤ p) (hu : p ≤ 1) (d t : ℝ) :
    amplitude (system K T) p t (slopeError (system K T) p d) ≤
      coefficient L t (growth k J L t) * deviation T d := by
  rw [slopeError,shear_exact hk hb]
  refine (amp_add hp hu _ _ _ _).trans ?_
  rw [deviation,mul_add]
  refine add_le_add (centered hk hb a hp hu t) ?_
  rw [amp_scale hp hu,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (amp_pos _ _ _ _) (abs_le.mpr ⟨by linarith,by linarith⟩)).trans ?_
  refine (z_noise (system_symmetric hk _) (system_expansion a hb) (system_reflection hk _)
    hp hu t _).trans (mul_le_mul_of_nonneg_right ?_ (len_pos _))
  change growth _ _ _ _ ≤ _
  have hg := growth_pos k J L t
  have hl := hb.positive
  unfold coefficient
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  linarith

end Squeezing.DiffuseSpin
