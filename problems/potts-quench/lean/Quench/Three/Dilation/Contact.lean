module

public import Quench.Three.Dilation.Rectangle

/-!
# Two estimates for a separated marked trace

The limiting trace inherits a rough inverse-square bound from the
point estimate at fixed aspect. The transfer inequality relates a
point insertion to a sharp block bound plus one eighth of a trace
at half the original separation.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic.Dilation

open Filter Topology Real SpinTorus FK Spectral RowSpectrum
open Quench.Potts.Three.Modular
open Contact (Ratio)

local notation "γ₀" => (26/25:ℝ)
local notation "ζ₀" => (9/10:ℝ)
local notation "η₀" => (4/15:ℝ)
local notation "x₀" => (2/15:ℝ)

variable {f : Colour → ℝ} {d x y z b c r B K : ℝ}
  {ι : Type} {l : Filter ι} {v : Ultrafilter ι} {N J M T U : ι → ℕ}

def density (w : Weights) (x y : ℝ) (p : Label × Label) :=
  w p * (exp (-(x*p.1.rate)) * exp (-(y*p.2.rate)))

def heat (w : Weights) (x y : ℝ) := ∑' p, density w x y p

theorem rough_axis (hf : ∑ i, f i = 0) (hv : spinVariance f = 1)
    (hd : d ∈ Set.Ioc (0:ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} {l : Filter ι} {N T U : ι → ℕ} [∀ i, NeZero (N i)]
      {y : ℝ}, Tendsto N l atTop → Ratio l U N (d+y) → Ratio l T N y →
      y ∈ Set.Ioc (0:ℝ) d →
      ∀ᶠ i in l, SpinTorus.axis normalization f (N i) (T i) (U i) ≤
        C/y^2*ceiling f γ₀ (N i) := by
  have h := spin_reference hf hv
  obtain ⟨A,hA,h⟩ := ceiling_point h.record_exp h.decay_exp h.subcritical
  let B := A * exp (4*4) * exp (4*4/(d/2))
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B*4,by positivity,?_⟩
  intro ι l N T U hn₀ y hn hu ht hy
  have hy' := hy.1
  have hm := sum_ratio ht hu
  have he : y+(d+y) ∈ Set.Icc d 3 := ⟨by linarith,by linarith [hd.2,hy.2]⟩
  filter_upwards [rectangle_size hn hm hd he,ht.compare hu (by linarith [hd.1]),
    Tendsto.eventually ht (lt_mem_nhds (half_lt_self hy'))] with i hi h₁ h₂
  let : NeZero (T i+U i) := ⟨by omega⟩
  let a : Fin (T i+U i) := ⟨T i,by omega⟩
  have h₀ := h f hf hv _ hi.1 _ _ _ 4 (half_pos hd.1) (by norm_num) hi.2.1 hi.2.2 a (0 : Fin (N i))
  rw [SpinTorus.correlation,axis_point,show a.val = T i from rfl,Nat.add_sub_cancel_left] at h₀
  refine (le_abs_self _).trans (h₀.trans (mul_le_mul_of_nonneg_right ?_
    (ceiling_pos hf hv _ hi.1).le))
  let m := max (span a) (span (0:Fin (N i)))+1
  have h₃ : T i ≤ m := by
    unfold m
    have ha : span a = T i := by rw [span,show a.val=T i from rfl,Nat.add_sub_cancel_left,min_eq_left h₁.le]
    omega
  have hp : (0:ℝ) < N i := by exact_mod_cast hi.1
  have h₄ : (N i:ℝ)/m ≤ 2/y := by
    have hm' : (0:ℝ) < m := by unfold m; positivity
    rw [div_le_div_iff₀ hm' hy']
    linarith [(lt_div_iff₀ hp).mp h₂,(Nat.cast_le (α := ℝ)).mpr h₃]
  have h₅ : (1:ℝ) ≤ 2/y := (one_le_div hy').mpr (by linarith [hd.2,hy.2])
  refine (mul_le_mul_of_nonneg_left ((rpow_le_rpow (by positivity) h₄
    (by norm_num : (0:ℝ) ≤ ζ₀+γ₀)).trans (rpow_le_rpow_of_exponent_le h₅
      (by norm_num : ζ₀+γ₀ ≤ (2:ℕ)))) hB.le).trans_eq ?_
  rw [rpow_natCast]
  ring

variable [∀ i, NeZero (N i)] {S : ∀ i, RowSpectrum Colour (N i)} {w : Weights}

structure Realization (v : Ultrafilter ι) (S : ∀ i, RowSpectrum Colour (N i))
    (f : Colour → ℝ) (w : Weights) : Prop where
  centered : ∑ i, f i = 0
  unit : spinVariance f = 1
  large : Tendsto N v atTop
  basis : ∀ i, (S i).Orthonormal
  weights : HasTable v S f (fun i => ceiling f γ₀ (N i)) w

namespace Realization

variable (h : Realization v S f w)

include h

theorem positive (i : ι) : 0 < ceiling f γ₀ (N i) :=
  ceiling_pos h.centered h.unit _ (NeZero.pos _)

theorem axisBound : AxisBound v normalization f N (fun i => ceiling f γ₀ (N i)) :=
  (spin_reference h.centered h.unit).axisBound h.large one_pos one_pos
    (.of_forall fun _ => by simp) (.of_forall fun _ => by simp)

theorem control : ∃ W : ℕ → Weights, W 0 = w ∧ Control W (ζ₀+γ₀) :=
  (spin_reference h.centered h.unit).control one_pos one_pos h.large h.large
    (.of_forall fun _ => by simp) (.of_forall fun _ => by simp) h.basis h.weights

theorem heat_limit (hu : Ratio v U N x) (hx : 0 < x) (ht : Ratio v T N y) (hy : 0 < y) :
    Tendsto (fun i => SpinTorus.axis normalization f (N i) (T i) (U i) / ceiling f γ₀ (N i))
      v (𝓝 (heat w x y)) :=
  (h.weights.trace_limit h.large h.basis (.of_forall h.positive) h.axisBound hu hx ht hy).2

theorem summable (hx : 0 < x) (hy : 0 < y) : Summable (density w x y) :=
  (h.weights.trace_limit h.large h.basis (.of_forall h.positive) h.axisBound
    (Contact.width_ratio h.large hx) hx (Contact.width_ratio h.large hy) hy).1

end Realization

end Quench.Potts.Three.Magnetic.Dilation
