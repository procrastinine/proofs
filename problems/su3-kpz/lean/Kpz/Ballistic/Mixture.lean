import Kpz.Ballistic.Poisson
import Kpz.ThermalState.MarkMoment

/-!
# Centering one renewal block

A block of length `j+1` has weight `w j`. The density to subtract from
an extensive observable is its stationary mean per site. Solving the
Poisson equation also supplies a register matrix which removes the
remaining conditional mean of one random block.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

namespace Poisson

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (L : Law) (T : ℕ → Module.End ℂ E)
    (h : ∀ j x, ‖T j x‖ ≤ ‖x‖)
include h

omit [FiniteDimensional ℂ E] in
lemma weighted (x : E) (j : ℕ) : ‖(L.w j:ℂ) • T j x‖ ≤ L.w j * ‖x‖ := by
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (L.wpos _).le]
  exact mul_le_mul_of_nonneg_left (h j x) (L.wpos j).le

lemma converges (x : E) : Summable (fun j => (L.w j:ℂ) • T j x) :=
  Summable.of_norm_bounded (L.normalized.summable.mul_right ‖x‖) (weighted L T h x)

def average (h : ∀ j x, ‖T j x‖ ≤ ‖x‖) : Module.End ℂ E where
  toFun x := ∑' j, (L.w j:ℂ) • T j x
  map_add' x y := by
    simp only [map_add,smul_add]
    exact (converges L T h x).tsum_add (converges L T h y)
  map_smul' z x := by
    simp only [map_smul,smul_comm _ z, RingHom.id_apply]
    exact ((converges L T h x).hasSum.const_smul z).tsum_eq

lemma average_sum (x : E) : HasSum (fun j => (L.w j:ℂ) • T j x) (average L T h x) :=
  (converges L T h x).hasSum

lemma contractive (x : E) : ‖average L T h x‖ ≤ ‖x‖ := by
  simpa only [one_mul] using (average_sum L T h x).norm_le_of_bounded
    (L.normalized.mul_right ‖x‖) (weighted L T h x)

lemma rest (x : E) :
    ‖average L T h x - (L.w 0:ℂ) • T 0 x‖ ≤ (1-L.w 0)*‖x‖ := by
  have hh := (hasSum_nat_add_iff' 1).mpr (average_sum L T h x)
  have hw := (hasSum_nat_add_iff' 1).mpr L.normalized
  rw [sum_range_one] at hh hw
  exact hh.norm_le_of_bounded (hw.mul_right _) fun j => weighted L T h _ (j+1)

lemma constant {e : E} (he : ∀ j, T j e = e) : average L T h e = e := by
  have hh := average_sum L T h e
  simp only [he,Complex.coe_smul] at hh
  simpa using hh.unique (L.normalized.smul_const e)

/-- Correction of the mean conditional on the incoming register. -/
theorem center {e : E} (he : ∀ j, T j e = e)
    (h₀ : ∀ x, T 0 x = x → ∃ z : ℂ, x = z • e)
    (Y : ℕ → E) (hy : Summable (fun j => (L.w j:ℂ) • Y j)) :
    ∃ (z : ℂ) (y : E), HasSum (fun j => (L.w j:ℂ) •
      (Y j - (↑(j+1:ℕ):ℂ) • z • e + (T j y - y))) 0 := by
  have hf : ∀ x, T 0 x = x → average L T h x = x := by
    intro x hx
    obtain ⟨z,rfl⟩ := h₀ x hx
    rw [map_smul,constant L T h he]
  obtain ⟨x,y,hx,hy'⟩ := decompose (contractive L T h) (∑' j, (L.w j:ℂ) • Y j)
  obtain ⟨z,rfl⟩ := h₀ x (fixed (h 0) (L.wpos 0) (rest L T h) hf hx)
  refine ⟨L.c • z,y,?_⟩
  have hz := L.mean.smul_const ((L.c • z) • e)
  have hc := L.cpos
  have hh : HasSum (fun j => (L.w j:ℂ) • (↑(j+1:ℕ):ℂ) • (L.c • z) • e) (z • e) := by
    rw [smul_assoc L.c z e,inv_smul_smul₀ hc.ne'] at hz
    simpa only [smul_assoc L.c z e,← Complex.ofReal_natCast,Complex.coe_smul,← mul_smul,mul_assoc,mul_left_comm,mul_comm] using hz
  have hu : HasSum (fun j => (L.w j:ℂ) • y) y := by
    simpa only [Complex.coe_smul,one_smul] using L.normalized.smul_const y
  simp only [smul_add,smul_sub]
  have hv := (hy.hasSum.sub hh).add ((average_sum L T h y).sub hu)
  rwa [hy',add_sub_cancel_left,sub_add_sub_cancel,sub_self] at hv

end Poisson

end Kpz.Ballistic
