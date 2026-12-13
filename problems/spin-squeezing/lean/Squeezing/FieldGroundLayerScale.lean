module

public import Squeezing.FieldGroundLayerOrder

@[expose] public section

/-!
# Field and cost bounds for bilayers with fast horizontal mixing

All bounds apply to every field ground vector. The magnetization grows
linearly with the product of field and squared volume until that product
is of order one. Above this scale the contrast stays positive and the
squeezing cost is bounded by a constant times the square root of the
field.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators Exchange Conjecture
open scoped InnerProductSpace

variable {N : ℕ} {H : Op N} {e E h D c m : ℝ} {v ψ : Space N}

/-- Normalized contrast at arbitrary positive fields. The parameter c
is a dimensionless amplitude for a trial vector. -/
theorem contrast_amplitude (hc : Commute H (jz N)) (hn : 0 < (N:ℝ))
    (g₀ : Ground H E v) (g : Ground (field H (jx N) h) e ψ)
    (hh : 0 < h) (hD : ‖comm (jx N) (comm H (jx N))‖ ≤ D*N)
    (horder : m*(N:ℝ)^2 ≤ ‖jx N v‖^2)
    (hc₀ : 0 < c) (hc₁ : c ≤ 1) (hc₂ : c*D ≤ 2*m*h*(N:ℝ)^2) :
    4/5*c*m*N ≤ expval (jx N) ψ := by
  let M := expval (jx N) ψ
  let B := ‖jx N v‖^2
  let A := expval (comm (jx N) (comm H (jx N))) v
  have hm : 0 ≤ M := (spin_sign hc).mean_nonneg g hh
  have hf := field_gain (spin_sign hc) (x_symmetric N) g₀ g (c/N)
  field_simp at hf
  have ht : 2*h*c*N*B ≤ h*M*((N:ℝ)^2+c^2*B) + c^2*A/2 := by
    dsimp only [M,B,A]
    linarith only [hf]
  have hA : A ≤ D*N := (le_abs_self _).trans ((abs_expval_le _ _ g₀.unit).trans hD)
  have hB : c^2*B ≤ (N:ℝ)^2/4 := calc
    _ ≤ 1^2*((N:ℝ)/2)^2 := mul_le_mul (pow_le_pow_left₀ hc₀.le hc₁ 2)
      (pow_le_pow_left₀ (norm_nonneg _) (x_norm g₀.unit) 2) (sq_nonneg _) (by norm_num)
    _ = _ := by ring
  apply (mul_le_mul_iff_of_pos_left (show 0 < h*(N:ℝ)^2 by positivity)).mp
  change h*(N:ℝ)^2*(4/5*c*m*N) ≤ h*(N:ℝ)^2*M
  change m*(N:ℝ)^2 ≤ B at horder
  linarith only [ht,mul_le_mul_of_nonneg_left horder (show 0 ≤ h*c*N by positivity),
    mul_le_mul_of_nonneg_left hA (sq_nonneg c),
    mul_le_mul_of_nonneg_left hc₂ (show 0 ≤ c*N by positivity),
    mul_le_mul_of_nonneg_left hB (mul_nonneg hh.le hm)]

namespace Layers

variable {n : ℕ} {ι : Type*} [Fintype ι] {l r : ι → Fin n} {p d : ι → ℝ}
  {a b : Fin n → ℝ} {φ : Space (n+n)} {χ q A : ℝ}

structure Ordered (l r : ι → Fin n) (p d : ι → ℝ) (a b : Fin n → ℝ) (χ : ℝ) : Prop where
  mixing : Mixing l r p
  planar : ∀ i, 0 ≤ a i
  axial : ∀ i, 0 < b i
  weak : 4*(∑ i, |d i|) + (∑ i, (a i+b i)) ≤ (n:ℝ)/2
  inverse : ∑ i, 1/b i ≤ χ*((n+n:ℕ):ℝ)

theorem Ordered.response (w : Ordered l r p d a b χ) :
    AxialControl (model l r p d a b) χ :=
  axial_control _ _ _ _ w.planar w.axial w.inverse

theorem Ordered.extensive (w : Ordered l r p d a b χ) :
    ‖comm (jx (n+n)) (comm (model l r p d a b) (jx (n+n)))‖ ≤
      5/4*((n+n:ℕ):ℝ) := by
  refine (Layers.extensive _ _ _ _ _ _).trans ?_
  have hp := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    (abs_add_le (p i) (d i)).trans_eq (congrArg (· + |d i|) (abs_of_nonneg
      (w.mixing.ferromagnetic i))))
  rw [Finset.sum_add_distrib,w.mixing.mass] at hp
  rw [Nat.cast_add,show (∑ i, |a i+b i|) = ∑ i, (a i+b i) from
    Finset.sum_congr rfl fun i _ => abs_of_nonneg (add_nonneg (w.planar i) (w.axial i).le)]
  linarith only [hp,w.weak,show 0 ≤ ∑ i, |d i| from Finset.sum_nonneg fun _ _ => abs_nonneg _]

def contrast (N : ℕ) (h : ℝ) : ℝ := min 1 (h*(N:ℝ)^2/40) / 80

theorem contrast_pos (hn : 0 < (N:ℝ)) (hh : 0 < h) : 0 < contrast N h := by
  unfold contrast
  positivity

theorem Ordered.magnetization (w : Ordered l r p d a b χ)
    (g : Ground (field (model l r p d a b) (jx (n+n)) h) e φ)
    (hn : 0 < ((n+n:ℕ):ℝ)) (hh : 0 < h) :
    contrast (n+n) h * ((n+n:ℕ):ℝ) ≤ expval (jx (n+n)) φ := by
  obtain ⟨E,v,g₀⟩ := ground_exists (symmetric l r p d a b)
  obtain ⟨u,gu,hu⟩ := w.mixing.ground_order w.planar w.axial w.weak g₀
  let c := min 1 (h*((n+n:ℕ):ℝ)^2/40)
  have hc : 0 < c := by unfold c; positivity
  have hl : c*(5/4) ≤ 2*(1/64)*h*((n+n:ℕ):ℝ)^2 := by
    linarith only [show c ≤ h*((n+n:ℕ):ℝ)^2/40 from min_le_right _ _]
  have hm := contrast_amplitude (conserved _ _ _ _ _ _) hn gu g hh w.extensive hu hc
    (min_le_left _ _) hl
  change c/80 * ((n+n:ℕ):ℝ) ≤ _
  linarith only [hm]

theorem Ordered.squeezing (w : Ordered l r p d a b χ)
    (g : Ground (field (model l r p d a b) (jx (n+n)) h) e φ)
    (hn : 0 < ((n+n:ℕ):ℝ)) (hh : 0 < h) :
    squeezeWitness φ (Real.sqrt (χ*h/(4*(contrast (n+n) h)^3))) :=
  w.response.readout (conserved _ _ _ _ _ _) g hn hh (contrast_pos hn hh)
    (w.magnetization g hn hh)

theorem Ordered.lower (w : Ordered l r p d a b χ)
    (g : Ground (field (model l r p d a b) (jx (n+n)) h) e φ)
    (hn : 0 < ((n+n:ℕ):ℝ)) (hh : 0 < h) (hχ : 0 < χ)
    (hx : m*((n+n:ℕ):ℝ) ≤ expval (jx (n+n)) φ) :
    m/(2*χ) ≤ h*((n+n:ℕ):ℝ)^2 := by
  obtain ⟨E,v,g₀⟩ := ground_exists (symmetric l r p d a b)
  exact w.response.lower (conserved _ _ _ _ _ _) g₀ g hχ hn hh hx

theorem Ordered.floor (w : Ordered l r p d a b χ)
    (g : Ground (field (model l r p d a b) (jx (n+n)) h) e φ)
    (hn : 0 < ((n+n:ℕ):ℝ)) (hh : 0 < h) (hχ : 0 < χ)
    (hb : h ≤ A) (hw : squeezeWitness φ q) :
    (contrast (n+n) h)^2 * Real.sqrt (h/(h+1)) ≤
      3*(3/2+Real.sqrt (χ*A))*q := by
  have ht := w.response.floor (conserved _ _ _ _ _ _) g hn hh hb (by norm_num) hχ
    (contrast_pos hn hh) w.extensive (w.magnetization g hn hh) hw
  rw [ratio,one_div,inv_mul_cancel₀ hn.ne',show Real.sqrt (5/4+1) = 3/2 by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num] at ht
  exact ht

end Layers
end Squeezing.FieldGround
