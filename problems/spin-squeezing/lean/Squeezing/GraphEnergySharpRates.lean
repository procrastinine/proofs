module

public import Squeezing.GraphEnergySharpSize
public import Squeezing.GraphEnergySharpFour

@[expose] public section

/-!
# Explicit finite-size costs for a row-normalized easy-plane magnet

The coefficient in the pressure bound depends on the model parameters
and only logarithmically on a small spectral gap. Its size dependence
is separated from the Frobenius and logarithmic volume terms.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Sharp
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

variable {N : ℕ} {P x y z W : Mat N} {J Jz β c u t r : ℝ}

def rate (P : Mat N) := 1 + frob P + Real.log (2*N)

def width (u c : ℝ) := min 1 (u*min c 1/16)

def strength (J Jz β c : ℝ) := width (β*J/2) c / (1+(J-Jz))

def rowBound (u : ℝ) := 5+3*u

def sizeFactor (u : ℝ) := 2*(u+u^2+2)

def modeCost (D : ℝ) := 18 + 3*(64*D) + (32*(1+4)+7)*D

def multiplier (u r : ℝ) :=
  4*257*sizeFactor u +
  modeCost (rowBound u)*(1+128^2*(4*sizeFactor u)) +
  3/2*(1+128^2*(4*sizeFactor u)*|Real.log r|)

def limit (J _Jz β c : ℝ) :=
  1 + multiplier (β*J/2) (width (β*J/2) c)

theorem width_pos (hu : 0 < u) (hc : 0 < c) : 0 < width u c := by
  unfold width
  positivity

theorem width_le (u c : ℝ) : width u c ≤ 1 := min_le_left _ _

theorem strength_pos (hj : Jz < J) (hu : 0 < β*J/2) (hc : 0 < c) :
    0 < strength J Jz β c :=
  div_pos (width_pos hu hc) (by linarith only [hj])

theorem strength_le (hj : Jz < J)
    (ht : |t| ≤ strength J Jz β c) :
    |t| ≤ width (β*J/2) c ∧ |t*(J-Jz)| ≤ width (β*J/2) c := by
  have hx := (le_div_iff₀ (by linarith only [hj] : 0 < 1+(J-Jz))).mp ht
  have hd := sub_pos.mpr hj
  rw [abs_mul,abs_of_pos hd]
  exact ⟨by linarith only [hx,mul_nonneg (abs_nonneg t) hd.le],
    by linarith only [hx,abs_nonneg t]⟩

theorem limit_pos (Jz c : ℝ) (hu : 0 < β*J/2) : 0 < limit J Jz β c := by
  unfold limit multiplier modeCost rowBound sizeFactor
  positivity

theorem rate_bounds (hn : 0 < N) (P : Mat N) :
    1+frob P ≤ rate P ∧ Real.log N ≤ rate P := by
  have hN : 1 ≤ (N:ℝ) := Nat.one_le_cast.mpr hn
  have hp := frob_nonneg P
  have ht := Real.log_nonneg (by linarith only [hN] : 1 ≤ 2*(N:ℝ))
  have hs := Real.log_le_log (by positivity : (0:ℝ)<N)
    (by linarith only [hN] : (N:ℝ) ≤ 2*(N:ℝ))
  unfold rate
  constructor <;> linarith only [ht,hs,hp]

theorem rate_one (hn : 0 < N) (P : Mat N) : 1 ≤ rate P :=
  (le_add_of_nonneg_right (frob_nonneg P)).trans (rate_bounds hn P).1

theorem SizeBound.expense_le (h : SizeBound W t) : expense W ≤ 257*t := by
  rw [expense]
  linarith only [h.diag,h.frob]

theorem remainder_le (hn : 0 < N) (hu : 0 < u)
    (hx : SizeBound x (sizeFactor u * rate P)) (hy : SizeBound y (sizeFactor u * rate P))
    (hz : SizeBound z (sizeFactor u * rate P)) (hw : SizeBound W (sizeFactor u * rate P))
    (r : ℝ) : remainder x y z W (rowBound u) r ≤ multiplier u r * rate P := by
  have hf : frob x+frob y+frob z+frob W ≤ 4*sizeFactor u*rate P := by
    linarith only [hx.frob,hy.frob,hz.frob,hw.frob]
  have he : expense x+expense y+expense z+expense W ≤ 4*257*sizeFactor u*rate P := by
    linarith only [hx.expense_le,hy.expense_le,hz.expense_le,hw.expense_le]
  have hd : 0 ≤ modeCost (rowBound u) := by unfold modeCost rowBound; positivity
  have hm : 1+128^2*(frob x+frob y+frob z+frob W) ≤
      (1+128^2*(4*sizeFactor u))*rate P := by
    linarith only [hf,rate_one hn P]
  have hl : Real.log N + 128^2*(frob x+frob y+frob z+frob W)*|Real.log r| ≤
      (1+128^2*(4*sizeFactor u)*|Real.log r|)*rate P := by
    linarith only [(rate_bounds hn P).2,mul_le_mul_of_nonneg_right hf (abs_nonneg (Real.log r))]
  change _ + modeCost (rowBound u) * _ + _ ≤ _
  rw [multiplier]
  linarith only [he,mul_le_mul_of_nonneg_left hm hd,hl]

end Squeezing.GraphEnergy.Sharp
