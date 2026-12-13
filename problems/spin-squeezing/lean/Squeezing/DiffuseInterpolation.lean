module

public import Squeezing.DiffuseParity

@[expose] public section

/-!
# Interpolation between the rotational and deformed evolutions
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

open NormedSpace
open Complex (I)

theorem translate_path (h : H.toLinearMap.IsSymmetric)
    {f : ℝ → Op N} {s : ℝ} (hf : HasDerivAt f B s) :
    HasDerivAt (fun v => translate H (f v) v) (translate H (torque H (f s)+B) s) s := by
  have he := ((hasDerivAt_exp_smul_const (I • H) s).mul hf).mul
    (hasDerivAt_exp_smul_const' (-I • H) s)
  simp only [translate_real h]
  convert! he using 1
  change _ * (I • (H * f s - f s * H) + B) * _ = _
  simp only [Pi.mul_apply,mul_add,add_mul,mul_sub,sub_mul,GibbsSymmetry.scalar_mul,
    GibbsSymmetry.mul_scalar,mul_assoc]
  module

theorem interpolate (hk : Rotational K) (T : Mat N) (A : Op N) (s t : ℝ) :
    HasDerivAt (fun v => translate (system K T) (translate K A (t-v)) v)
      (translate (system K T) (torque (deformation T) (translate K A (t-s))) s) s := by
  have he := translate_path (system_symmetric hk T)
    ((derivative_at hk.symmetric A (t-s)).comp_const_sub t s)
  rw [translate_smul,←comm_translate hk.symmetric] at he
  have hh (B : Op N) : torque (system K T) B + -(I • comm K B) = torque (deformation T) B := by
    change I • ((K+deformation T)*B-B*(K+deformation T)) +
      -(I • (K*B-B*K)) = I • (deformation T*B-B*deformation T)
    rw [add_mul,mul_add]
    module
  rwa [hh] at he

theorem mean_deriv {f : ℝ → Op N} {s : ℝ} (hf : HasDerivAt f B s) (σ : Op N) :
    HasDerivAt (fun v => mean σ (f v)) (mean σ B) s := by
  have ht (A : Op N) : mean σ A = MixedNoise.readout σ A := by
    rw [mean,GibbsSymmetry.cyclic]
    rfl
  simp only [ht]
  exact (MixedNoise.readout σ).hasFDerivAt.comp_hasDerivAt s hf

def drift (K : Op N) (T : Mat N) (p t s : ℝ) (i : Fin N) :=
  signal (system K T) p s (torque (deformation T) (translate K (site X i) (t-s)))

def change (H : Op N) (p t : ℝ) (i : Fin N) := signal H p t (site X i) - p/2

theorem drift_total (hk : Rotational K) {C : ℝ}
    (hd : ∀ s ∈ Set.uIcc 0 t, len (drift K T p t s) ≤ C) :
    len (change (system K T) p t) ≤ |t| * C := by
  let H := system K T
  let f := fun s i => signal H p s (translate K (site X i) (t-s))
  let F := fun s => (WithLp.toLp 2 (f s) : EuclideanSpace ℝ (Fin N))
  let G := fun s => (WithLp.toLp 2 (drift K T p t s) : EuclideanSpace ℝ (Fin N))
  have hf (s : ℝ) : HasDerivAt F (G s) s :=
    lp_deriv (f:=f) (g:=drift K T p t s) (fun i => mean_deriv
      (interpolate hk T (site X i) s t) (state N p 0))
  have ht := (convex_uIcc (𝕜:=ℝ) 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hf s).hasDerivWithinAt) (fun s hs => show ‖G s‖ ≤ C from hd s hs)
    Set.left_mem_uIcc Set.right_mem_uIcc
  have he : F t - F 0 = WithLp.toLp 2 (change H p t) := by
    apply PiLp.ext
    intro i
    change signal H p t (translate K (site X i) (t-t)) -
      signal H p 0 (translate K (site X i) (t-0)) = _
    rw [sub_self,translate_zero,sub_zero,show signal H p 0 (translate K (site X i) t) =
      signal K p t (site X i) by rw [signal,translate_zero,signal],x_free hk]
    rfl
  rw [he,sub_zero,Real.norm_eq_abs,mul_comm C] at ht
  exact ht

end Squeezing.DiffuseSpin
