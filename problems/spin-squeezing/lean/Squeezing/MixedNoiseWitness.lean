module

public import Squeezing.MixedNoiseMoments

@[expose] public section

/-!
# A single common readout for noisy twisting

For a transverse covariance matrix with entries $A,B,1$ we measure
$Z-(B/A)Y$ after normalization. Its noise is at most the determinant
divided by $A$. The determinant divided by $1+A$ bounds all unit
directions from below, so the bounds agree asymptotically as $A$ grows.
-/

noncomputable section
namespace Squeezing.MixedNoise

open ChainOperators Exchange Mixed CollectiveTraces
open scoped NNReal

variable {n : ℕ} {w : Config (n+2) → ℝ} {p x q : ℝ} {d : ℝ≥0}

def upper (n : ℕ) (p x d : ℝ) :=
  det n p x d / ((1+excess n p x d)*contrast n p x d^2)

def lower (n : ℕ) (p x d : ℝ) :=
  det n p x d / ((2+excess n p x d)*contrast n p x d^2)

theorem decompose (n : ℕ) (p x d : ℝ) :
    excess n p x d = Real.exp (-(2*d)) * Mixed.excess n p x +
      ((n:ℝ)+1)*p^2*(1-Real.exp (-(2*d)))/2 := by
  unfold excess Mixed.excess
  ring

theorem excess_nonneg (n : ℕ) (p x : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ excess n p x d := by
  rw [decompose]
  have h := Mixed.excess_nonnegative n p x
  have hh : 0 ≤ 1 - Real.exp (-(2*d)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  positivity

theorem det_nonneg (n : ℕ) (hp : p^2 ≤ 1) (x : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ det n p x d := by
  exact le_trans (by positivity) (determinant_floor (x:=x) n hp (le_refl 0) (by simpa))

theorem trial_direction {A B : ℝ} (ha : 0 < A) (hd : 0 ≤ A - B^2) :
    let g := B/A
    let v := unitScale g
    let u := -g*v
    u^2 + v^2 = 1 ∧ A*u^2 + 2*B*u*v + v^2 ≤ (A-B^2)/A := by
  dsimp only
  have hg := scale_unit (B/A)
  refine ⟨by rw [add_comm,hg],?_⟩
  have hv : unitScale (B/A)^2 ≤ 1 := by
    linarith only [hg,sq_nonneg (-(B/A)*unitScale (B/A))]
  calc
    _ = ((A-B^2)/A)*unitScale (B/A)^2 := by field_simp; ring
    _ ≤ _ := mul_le_of_le_one_right (div_nonneg hd ha.le) hv

theorem trial (h : Signs w p) (hp : p^2 ≤ 1) (hc : contrast n p x d ≠ 0) :
    Witness (common d (mixture w x)) (upper n p x d) := by
  have hA : 0 ≤ excess n p x d := excess_nonneg n p x d.2
  have hd : 0 ≤ det n p x d := det_nonneg n hp x d.2
  unfold det at hd
  obtain ⟨h₁,h₂⟩ := trial_direction (by positivity) hd
  rw [witness_iff h]
  refine ⟨hc,_,_,h₁,le_trans h₂ (le_of_eq ?_)⟩
  rw [upper,det]
  field_simp

theorem obstruction (h : Signs w p) (hw : Witness (common d (mixture w x)) q) :
    lower n p x d ≤ q := by
  obtain ⟨hP,u,v,hu,hq⟩ := (witness_iff h).mp hw
  have hA : 0 ≤ excess n p x d := excess_nonneg n p x d.2
  rw [lower,div_le_iff₀ (by positivity),det]
  have ht := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2+excess n p x d)
  linear_combination ht + sq_nonneg ((1+excess n p x d)*u+shear n p x d*v) +
    sq_nonneg (shear n p x d*u+v) - (1+excess n p x d-shear n p x d^2)*hu

theorem bounds (h : Signs w p) (hp : p^2 ≤ 1) (hc : contrast n p x d ≠ 0) :
    lower n p x d ≤ cost (common d (mixture w x)) ∧
    cost (common d (mixture w x)) ≤ upper n p x d := by
  have hl : ∀ q ∈ {q | Witness (common d (mixture w x)) q}, lower n p x d ≤ q :=
    fun _ hq => obstruction h hq
  exact ⟨le_csInf ⟨_,trial h hp hc⟩ hl,csInf_le ⟨_,hl⟩ (trial h hp hc)⟩

end Squeezing.MixedNoise
