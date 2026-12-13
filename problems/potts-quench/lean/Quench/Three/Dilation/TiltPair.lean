module

public import Quench.Three.Dilation.TiltLimit
public import Quench.Three.Dilation.Series

/-!
# Complex torus parameters for a pair of spin insertions

Both the exterior and interior arcs use independent holomorphic
left and right periods. Translation phases arise by opposite shifts
of the periods. This fixes the orientation of the two coordinates
when the periods are exchanged.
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

open Complex (I)

def pairMode (p : Label × Label) (Z W D E : ℂ) :=
  modeAt p.1 (Z-D) (W-E) * modeAt p.2 D E

def pairAt (w : Weights) (Z W D E : ℂ) :=
  ∑' p, (w p:ℂ) * pairMode p Z W D E

theorem modeAt_exp (a : Label) (Z W : ℂ) :
    modeAt a Z W = Complex.exp (-(2*π)*(a.chiralL*Z+a.chiralR*W)) := by
  rw [modeAt,Modular.turn,Modular.turn,← Complex.exp_add]
  congr 1
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem modeAt_add (a : Label) (Z W D E : ℂ) :
    modeAt a (Z+D) (W+E) = modeAt a Z W * modeAt a D E := by
  simp only [modeAt_exp,← Complex.exp_add]
  congr 1
  ring

theorem modeAt_sub (a : Label) (Z W D E : ℂ) :
    modeAt a (Z-D) (W-E) = modeAt a Z W * modeAt a (-D) (-E) :=
  by rw [sub_eq_add_neg,sub_eq_add_neg,modeAt_add]

theorem modeAt_space (a : Label) (x : ℝ) :
    modeAt a (x*I) (-(x*I)) =
      Complex.exp (-(2*π*(x:ℂ))*I*a.spin) := by
  rw [modeAt_exp]
  congr 1
  simp only [Label.spin,Label.chiralL,Label.chiralR,Complex.ofReal_add,Complex.ofReal_natCast,
    Int.cast_sub,Int.cast_natCast]
  ring

theorem modeAt_period (a : Label) (Z W : ℂ) :
    modeAt a (Z-I) (W+I) = modeAt a Z W := by
  rw [(modeAt_shift a Z (W+I)).1,← (modeAt_shift a Z (W+I)).2,add_sub_cancel_right]

theorem pairAt_period (w : Weights) (Z W D E : ℂ) :
    pairAt w Z W (D+I) (E-I) = pairAt w Z W D E := by
  refine tsum_congr fun p => ?_
  rw [pairMode,pairMode,← sub_sub,sub_sub_eq_add_sub,add_sub_right_comm,modeAt_period,
    ← modeAt_period p.2 (D+I) (E-I),add_sub_cancel_right,sub_add_cancel]

theorem Realization.reverse [∀ i, NeZero (N i)] {S : ∀ i, RowSpectrum Colour (N i)}
    {w : Weights} (h : Realization v S f w) (Z W D E : ℂ) :
    pairAt w Z W (Z-D) (W-E) = pairAt w Z W D E := by
  rw [pairAt,pairAt,← (Equiv.prodComm Label Label).tsum_eq
    (fun p => (w p:ℂ) * pairMode p Z W D E)]
  refine tsum_congr fun p => ?_
  simp only [pairMode,sub_sub_cancel,Equiv.prodComm_apply]
  rw [show w p = w p.swap from h.weights.symmetric _ _,mul_comm (modeAt p.1 _ _)]
  rfl

def angled (w : Weights) (P Q s t : ℝ) (u : ℂ) :=
  pairAt w ((Q/P : ℝ) * Complex.exp u) ((Q/P : ℝ) * Complex.exp (-u))
    ((t/P : ℝ) * Complex.exp u + (s/P : ℝ)*I)
    ((t/P : ℝ) * Complex.exp (-u) - (s/P : ℝ)*I)

theorem angled_real (w : Weights) (P Q s t y : ℝ) :
    angled w P Q s t (↑(π*y:ℝ)) =
      realPair w y ((Q-t)/P) (t/P) (2*π*(s/P)) := by
  unfold angled pairAt realPair
  refine tsum_congr fun p => congrArg ((w p:ℂ) * ·) ?_
  have h₁ : (↑(Q/P:ℝ):ℂ) * Complex.exp (↑(π*y:ℝ)) -
      ((↑(t/P:ℝ):ℂ) * Complex.exp (↑(π*y:ℝ)) + ↑(s/P:ℝ)*I) =
      (↑((Q-t)/P * exp (π*y) : ℝ):ℂ) + ↑(-(s/P):ℝ)*I := by push_cast; ring
  have h₂ : (↑(Q/P:ℝ):ℂ) * Complex.exp (-(↑(π*y:ℝ))) -
      ((↑(t/P:ℝ):ℂ) * Complex.exp (-(↑(π*y:ℝ))) - ↑(s/P:ℝ)*I) =
      (↑((Q-t)/P * exp (-(π*y)) : ℝ):ℂ) + -(↑(-(s/P):ℝ)*I) := by push_cast; ring
  have h₃ : (↑(t/P:ℝ):ℂ) * Complex.exp (↑(π*y:ℝ)) =
      (↑(t/P * exp (π*y) : ℝ):ℂ) := by push_cast; rfl
  have h₄ : (↑(t/P:ℝ):ℂ) * Complex.exp (-(↑(π*y:ℝ))) - ↑(s/P:ℝ)*I =
      (↑(t/P * exp (-(π*y)) : ℝ):ℂ) + -(↑(s/P:ℝ)*I) := by push_cast; ring
  rw [pairMode,h₁,h₂,modeAt_add,modeAt_tilt,modeAt_space,h₃,h₄,modeAt_add,
    modeAt_space,modeAt_tilt]
  simp only [tiltedWave,Label.weight,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_ofNat,
    Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  ring

end Quench.Potts.Three.Magnetic.Dilation
