module

public import Quench.Three.Weak.BulkLight

/-!
# Exponential finite-size control at fixed scaled field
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

variable {A h : ℝ}

/-- The calibration at one thermal width controls every doubled
observation volume, even when its total field is large. -/
theorem thermal_block (hβ : 0 < β)
    (hp : 0 < susceptibility β standard) (hr : 0 < R) (hM : 0 < M)
    (hA : 0 < A)
    (h : ∀ m : ℕ, thermalRing β ≤ m → AxisBounded m β (fieldAmplitude β) M R)
    (hn : thermalRing β ≤ n) (hn' : (n:ℝ) ≤ A * (velocity ell * β))
    (he : Spatial.ratio Colour (bulkEnergy Colour) β n < 1/4)
    (ha : ∑ i, a i = 0) (hv : FK.spinVariance a = 1)
    (hz : |z| ≤ R / (100*(M+1)*(2*π*2*(2*(A*(2*π))*6)))) :
    Slab.RealTest β (Slab.field β (fieldCoupling β * z) a) n (1/2) ∧
    ∀ (k m : ℕ) [NeZero m], 0 < k → m = k*n → ∀ f : Colour → ℝ, ∑ i, f i = 0 →
      FK.spinVariance f = 1 → ∀ t : ℝ,
        Slab.Moment β (Slab.field β (fieldCoupling β * z) a) (fieldAmplitude β)⁻¹ t f m
          ((M+1)*2^(2*k)) (R/6/2) := by
  have hb := (fieldAmplitude_identity hβ hp).1
  have hl : 0 ≤ A * (velocity ell*β) := (Nat.cast_nonneg n).trans hn'
  have ht : 100*(M+1)*(2*π*|2*z| * (2*(A*(2*π))*6)) ≤ R := by
    rw [abs_mul,abs_of_pos zero_lt_two]
    refine le_trans ?_ ((le_div_iff₀ (by positivity)).mp hz)
    exact le_of_eq (by ring)
  have ht' : 100*(M+1)*(2*π*|z| * (2*(A*(2*π))*6)) ≤ R := by
    rw [abs_mul,abs_of_pos zero_lt_two] at ht
    refine le_trans ?_ ht
    gcongr
    linarith [abs_nonneg z]
  have hn₀ := (NeZero.pos _).trans_le hn
  let : NeZero n := ⟨hn₀.ne'⟩
  have hh := (h n hn).small_bulk hr hM hβ hb ha hv (by linarith : (n:ℝ) ≤ 2*(A*(velocity ell*β))) ht'
  have hh' := (h n hn).small_bulk hr hM hβ hb ha hv (by linarith : (n:ℝ) ≤ 2*(A*(velocity ell*β))) ht
  rw [mul_left_comm _ 2] at hh'
  have h₂ := (h (2*n) (by omega)).small_bulk hr hM hβ hb ha hv
    (by push_cast;linarith : ((2*n:ℕ):ℝ) ≤ 2*(A*(velocity ell*β))) ht'
  have htest := hh.test h₂ hM he
  refine ⟨htest,?_⟩
  intro k m _ hk hm f hf hv' t
  have hn₁ : n ≤ m := hm.symm ▸ Nat.le_mul_of_pos_left n hk
  exact hh.doubled hh' htest hβ hn₀ hk hm (h _ (by omega)) hr hM hf hv' t

/-- Uniform convergence in thermal units for a fixed open interval of
scaled homogeneous fields. The error is geometric in the number of blocks
and holds simultaneously for all centred, unit-variance spin directions. -/
theorem bulk_cut (hβ : Tendsto B atTop atTop) (hT : 0 ≤ T) :
    ∃ A r C : ℝ, 0 < A ∧ 0 < r ∧ 0 < C ∧ ∃ j : ℕ, 0 < j ∧ ∀ᶠ i in atTop,
      ∀ k : ℕ, j ≤ k → ∀ n m : ℕ, A * k * (velocity ell*B i) ≤ n →
        A * k * (velocity ell*B i) ≤ m →
      ∀ f a : Colour → ℝ, ∑ c, f c = 0 → FK.spinVariance f = 1 →
        ∑ c, a c = 0 → FK.spinVariance a = 1 →
      ∀ u z : ℝ, |u| ≤ T → |z| ≤ r →
        |weakReading (B i) u f n (fun _ => a) z - weakReading (B i) u f m (fun _ => a) z| ≤
          C * (1/2)^k := by
  obtain ⟨R,M,hr,hM,h₀⟩ := field_axes_all hβ
  obtain ⟨A,hA,W,h₁⟩ := thermal_width hβ
  obtain ⟨j,hj,h₂⟩ := thermal_leakage hβ T hT
  let D := R/6/2
  have hD : 0 < D := by unfold D; positivity
  refine ⟨3*A,R / (100*(M+1)*(2*π*2*(2*(A*(2*π))*6))),
    2 + 4 * √(2*(exp D*(M+1))) / (D/2),by positivity,by positivity,by positivity,j,hj,?_⟩
  filter_upwards [hβ.eventually (eventually_gt_atTop 0),h₀,h₁,h₂] with i hi h₃ h₄ h₅
  intro k hk n m hn hm f a hf hv ha hv' u z hu hz
  obtain ⟨hw,hw',hw'',hg⟩ := h₄
  have hk' := hj.trans_le hk
  have hW := (NeZero.pos _).trans_le hw
  let : NeZero (k*W i) := ⟨(Nat.mul_pos hk' hW).ne'⟩
  obtain ⟨he,ht⟩ := thermal_block hi h₃.1 hr hM hA h₃.2 hw hw'' hg ha hv' hz
  have hb := h₅ _ hw hw' _ hk u hu
  have hd := ht k _ hk' rfl f hf hv (B i*u/(2*π))
  have hl (l : ℕ) (hh : 3*A * k * (velocity ell*B i) ≤ l) : 3*(k*W i) ≤ l := by
    have h₆ := mul_le_mul_of_nonneg_left hw'' (by positivity : 0 ≤ 3*(k:ℝ))
    suffices (3:ℝ)*(k* (W i:ℝ)) ≤ l by exact_mod_cast this
    linarith
  have hf' (c) : |f c| ≤ 6 := (single_le_sum (f := fun x => |f x|)
    (fun _ _ => abs_nonneg _) (mem_univ c)).trans (spin_size hv)
  have hc := Slab.lengths hi hW hk' rfl (hl n hn) (hl m hm) (by norm_num) (by norm_num)
    he (by norm_num) hf' hD (by positivity) hd
    (hb.trans (pow_le_one₀ (by norm_num) (by norm_num)))
  rw [Slab.expense_half] at hc
  rw [add_mul]
  exact hc.trans (add_le_add_left (mul_le_mul_of_nonneg_left hb zero_le_two) _)

end Quench.Potts.Three.Magnetic
end
