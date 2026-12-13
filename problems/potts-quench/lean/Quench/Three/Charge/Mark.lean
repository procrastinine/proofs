module

public import Quench.Potts.Torus.SquareSeam
public import Quench.Three.Characters.CycleBasis
public import Quench.Three.Dilation.AngularVacuum

/-!
# The non-neutral spin trace on a three-colour square torus

Subtract both temporal colour cycles from twice the identity and
divide by three. This projects onto the two charged sectors. Their
combined real-spin correlation dominates the ordinary correlation
at every finite size before taking any spectral limit.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic

open Matrix Real Filter Topology SpinTorus Spectral RowSpectrum Quench.Potts.Three.Modular
open Quench.Potts.Three.Magnetic.Dilation (bottom sector)
open Contact (Ratio)

local notation "γ₀" => (26/25:ℝ)
local notation "D₀" => (2*π/15:ℝ)

variable {n m : ℕ} {f : Colour → ℝ}

local notation "X" => (Fin n → Colour)
local notation "U" => SpinTorus.transfer Colour n (SpinTorus.scale normalization) (bond ell)

def colourStep (k : Colour) : Equiv.Perm Colour := Equiv.addRight k

theorem colour_transitive {k : Colour} (hk : k = 1 ∨ k = 2) (c d : Colour) :
    ∃ i : ℕ, (colourStep k ^ i) c = d := by
  have he : ∀ k c d : Colour, k = 1 ∨ k = 2 →
      ∃ i : Fin 3, (colourStep k ^ i.val) c = d := by decide
  obtain ⟨i,h⟩ := he k c d hk
  exact ⟨_,h⟩

theorem step_matrix (n : ℕ) (k : Colour) :
    (relabel (Fin n) (colourStep k)).map Complex.ofReal = colourShift n k := by
  ext b a
  simp [relabel,colourShift,colourStep,Function.comp_def]
  split <;> simp_all

def colourProjector (n : ℕ) :=
  (1/3:ℝ) • ((2:ℝ) • (1 : Matrix (Fin n → Colour) (Fin n → Colour) ℝ) - relabel (Fin n) (colourStep 1) -
    relabel (Fin n) (colourStep 2))

def chargedTotal (n m : ℕ) :=
  trace (colourProjector n * SpinTorus.transfer Colour n (SpinTorus.scale normalization) (bond ell) ^ m)

theorem projector_map (n : ℕ) :
    (colourProjector n).map Complex.ofReal =
      (1/3:ℂ) • ((2:ℂ) • (1 : Matrix (Fin n → Colour) (Fin n → Colour) ℂ) - colourShift n 1 - colourShift n 2) := by
  rw [← step_matrix,← step_matrix]
  ext i j
  simp [colourProjector,Matrix.one_apply,apply_ite Complex.ofReal]

theorem projector_action (R : CycleBasis n) (i : X) :
    (colourProjector n).map Complex.ofReal *ᵥ (R.line i).v =
      (if (R.level i).Neutral then (0:ℂ) else 1) • (R.line i).v := by
  let L := R.level i
  have he : (1/3:ℂ) * (2-L.charge-L.charge^2) = if L.Neutral then 0 else 1 := by
    split
    · rename_i h;rw [show L.charge = 1 from h];norm_num
    rename_i h
    linear_combination -(1/3)*L.charged_sum h
  change _ *ᵥ L.v = _ • L.v
  rw [projector_map,smul_mulVec,sub_mulVec,sub_mulVec,smul_mulVec,one_mulVec,
    L.cycle,L.charge_sq,← sub_smul,← sub_smul,smul_smul]
  exact congrArg (· • L.v) he

theorem charged_total (R : CycleBasis n) (m : ℕ) :
    chargedTotal n m = ∑ i, if (R.level i).Neutral then 0 else R.base normalization i ^ m := by
  apply Complex.ofReal_injective
  have ht (M : Matrix X X ℝ) : (↑(trace M):ℂ) = trace (M.map Complex.ofRealHom) :=
    by simp [Matrix.trace]
  rw [chargedTotal,ht,Matrix.map_mul,Matrix.map_pow,Complex.ofReal_sum]
  apply R.eigen_trace
  intro i
  erw [← mulVec_mulVec,power_eigen (transfer_bare calibrated (R.line i)),mulVec_smul,
    projector_action R i,smul_smul]
  split <;> simp [*,RowSpectrum.base]

variable [NeZero n] [NeZero m]

def chargedPoint (f : Colour → ℝ) (i : Fin m) (j : Fin n) :=
  trace (colourProjector n * Matrix.diagonal (fun x : X => f (x 0)) * U ^ i.val *
    Matrix.diagonal (fun x : X => f (x j)) * U ^ (m-i.val))

theorem charge_dominates (hf : ∑ c, f c = 0) (i : Fin m) (j : Fin n) :
    chargedTotal n m * SpinTorus.correlation normalization f i j ≤
      chargedPoint f i j * unmarked Colour (SpinTorus.scale normalization) (bond ell) n m := by
  have h₁ := charged_inequality (colourStep 1) (colour_transitive (.inl rfl))
    (SpinTorus.scale normalization) (bond_dual calibrated)
    (bond_pos ell_pos.le ell_upper) hf i j
  have h₂ := charged_inequality (colourStep 2) (colour_transitive (.inr rfl))
    (SpinTorus.scale normalization) (bond_dual calibrated)
    (bond_pos ell_pos.le ell_upper) hf i j
  unfold seamTotal SpinTorus.point twoMarks Twist.site seamWord at h₁ h₂
  unfold chargedTotal chargedPoint colourProjector SpinTorus.correlation SpinTorus.point twoMarks Twist.site
  simp only [Matrix.smul_mul,Matrix.sub_mul,Matrix.one_mul,trace_smul,trace_sub,
    smul_eq_mul]
  unfold unmarked at h₁ h₂ ⊢
  linarith only [h₁,h₂]

end Quench.Potts.Three.Magnetic
