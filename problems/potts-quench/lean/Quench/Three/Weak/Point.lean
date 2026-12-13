module

public import Quench.Three.Weak.Uniform

/-!
# A single site can be used as the actual weak source
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Magnetic

open Kubo Matrix Spectral SpinTorus Real
open scoped Classical Matrix.Norms.Operator

variable {N n : ℕ} {β R M b K s : ℝ} {f : Colour → ℝ} {g : Fin n → Colour → ℝ}

local notation "X" => (Fin n → Colour)

open Thermal
local notation "x₀" => (2/15:ℝ)
variable {B U Z : ℕ → ℝ} {L : ℕ → ℕ} {T z ε : ℝ}

variable {u : Colour → ℝ}

def pointField (β : ℝ) (j : Fin n) (u : Colour → ℝ) (k : Fin n) :=
  if k = j then fieldLength β • u else 0

theorem pointField_zero (hu : ∑ a, u a = 0) (β : ℝ) (j k : Fin n) :
    ∑ a, pointField β j u k a = 0 := by
  by_cases h : k = j <;> simp [pointField,h,← mul_sum,hu]

theorem pointField_size (hβ : 0 < β) (j : Fin n) (u : Colour → ℝ) :
    fieldSize (pointField β j u) = (∑ a, |u a|) * fieldLength β := by
  rw [fieldSize,sum_eq_single j]
  · simp [pointField,abs_mul,abs_of_pos (fieldLength_pos hβ),← mul_sum]
    rw [mul_comm]
  · intro k _ h
    simp [pointField,h]
  simp

theorem pointField_target (hβ : 0 < β) (T : ℝ) (j : Fin n) (u : Colour → ℝ) :
    weakTarget β T f (pointField β j u) =
      spinDot f u * pointProfile x₀ (siteCoord (velocity ell*β) j,T) := by
  rw [weakTarget,sum_eq_single j]
  · have he : spinDot f (pointField β j u j) = fieldLength β * spinDot f u := by
      simp [spinDot,pointField,mul_left_comm (f _),← mul_sum,mul_div_assoc]
    rw [he,mul_assoc,inv_mul_cancel_left₀ (fieldLength_pos hβ).ne']
  · intro k _ h
    simp [pointField,h,spinDot]
  simp

theorem pointField_reading (hβ : 0 < β) (T z : ℝ) (j : Fin n) (u : Colour → ℝ) :
    weakReading β T f n (pointField β j u) z =
      (fieldAmplitude β)⁻¹ *
        localized β (β*T/(2*π)) f u n j.val (z / (β/(2*π) * fieldAmplitude β)) := by
  let : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_le j.val |>.trans_lt j.isLt)⟩
  have h : spinField (pointField β j u) = fieldLength β • Twist.site j u := by
    rw [spinField,sum_eq_single j]
    · ext x y
      simp [pointField,Twist.site,Matrix.diagonal_apply,mul_ite]
    · intro k _ hk
      ext x y
      simp [pointField,hk,Twist.site,Matrix.diagonal_apply]
    simp
  have hl := fieldLength_pos hβ
  rw [weakReading,Kubo.spatial,h,localized_eq,smul_smul]
  congr 3
  rw [fieldCoupling,mul_assoc (fieldLength _),_root_.mul_inv_rev,mul_right_comm,
    mul_assoc _ _ (fieldLength _),inv_mul_cancel₀ hl.ne',mul_one,← div_eq_inv_mul]

/-- One marked spin with the physical preparation strength determined
by temperature and susceptibility. Either side of the ring is allowed. -/
theorem weak_point_quench (hf : ∑ a, f a = 0) (hv : FK.spinVariance f = 1)
    (hβ : Tendsto B atTop atTop)
    (hl : Tendsto (fun i => (L i:ℝ)/(velocity ell * B i)) atTop atTop)
    (hu : Tendsto U atTop (𝓝 T)) (hz : Tendsto Z atTop (𝓝 0))
    (hne : ∀ᶠ i in atTop, Z i ≠ 0) (hu' : ∑ a, u a = 0)
    {r : ℝ} (J : ∀ i, Fin (L i))
    (hj : Tendsto (fun i => siteCoord (velocity ell*B i) (J i)) atTop (𝓝 r)) :
    Tendsto (fun i => (fieldAmplitude (B i))⁻¹ *
      localized (B i) (B i*U i/(2*π)) f u (L i) (J i).val
        (Z i / (B i/(2*π) * fieldAmplitude (B i))) / Z i)
      atTop (𝓝 (spinDot f u * pointProfile x₀ (r,T))) := by
  have h := hβ.eventually (eventually_gt_atTop 0)
  have hp := ((point_continuous (by norm_num : 0 < x₀) (by norm_num)).tendsto (r,T) |>.comp (hj.prodMk_nhds (tendsto_const_nhds (x := T)))).const_mul (spinDot f u)
  refine (weak_limit hβ hl hu hz hne (F := fun _ => f)
    (G := fun i => pointField (B i) (J i) u) (fun _ => hf) (fun _ => hv)
    (fun _ _ => pointField_zero hu' _ _ _) (K := ∑ a, |u a|) (by positivity)
    (h.mono fun i hi => (pointField_size hi _ _).le)
    (hp.congr' (h.mono fun i hi => (pointField_target hi _ _ _).symm))).congr' ?_
  filter_upwards [h] with i hi
  rw [pointField_reading hi]

end Quench.Potts.Three.Magnetic
end
