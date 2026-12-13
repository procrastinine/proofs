import Kpz.Profile.WaveSquareFullRanks
import Kpz.Profile.WaveSegmentMap

/-!
# Transport through both legs of a factored rectangle
-/

noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.Rotation

open Angular Angular.RankOne

variable {n l r : ℕ} {A B : Operator n} {U V : Group n}

variable {m : ℕ} {w : ℝ} {C D W E : Operator n}

lemma advance_support (ha : A.det ≠ 0) (hb : B.det ≠ 0) (he : W*A = B)
    (U : Group n) (hr : r ≤ n)
    (hx : screen (advance A U).val hr * E = E) :
    screen (advance B U).val hr * (W * E) = W * E := by
  have hg := move_supported (advance_tri hb U)
    (move_supported (reverse_tri (advance_tri ha U)) hx)
  have hw : W = B * A⁻¹ := by
    rw [← he,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),Matrix.mul_one]
  rwa [hw,Matrix.mul_assoc]

lemma advance_exclusion (hc : C.det ≠ 0) (hd : D.det ≠ 0) (he : D*W = C)
    (V : Group n) (hr : r ≤ n)
    (hx : screen (advance Cᴴ V).val hr * E = 0) :
    screen (advance Dᴴ V).val hr * (W * E) = 0 := by
  have hh : Wᴴ * Dᴴ = Cᴴ := by rw [← conjTranspose_mul,he]
  have hg := advance_support (det_adjoint hd) (det_adjoint hc) hh V hr
    (screen_square (advance Dᴴ V) hr)
  have ht := congrArg Matrix.conjTranspose hg
  simp only [conjTranspose_mul,screen_adjoint,conjTranspose_conjTranspose] at ht
  rw [← Matrix.mul_assoc,← ht,Matrix.mul_assoc,hx,Matrix.mul_zero]

lemma advance_quotient (ha : A.det ≠ 0) (hb : B.det ≠ 0) (he : W*A = B)
    (U : Group n) (hl : l ≤ n) (hr : r ≤ n) (h : l ≤ r)
    (hx : screen (advance A U).val hr * E = E) :
    layer (advance B U) hl hr * (W * E) =
      (forward B U hl hr * backward A U hl hr) * (layer (advance A U) hl hr * E) := by
  have ht := reverse_tri (advance_tri ha U)
  have hu := layer_quotient hl h ht hx
  have hv := layer_quotient hl h (advance_tri hb U) (move_supported ht hx)
  have hw : W = B * A⁻¹ := by
    rw [← he,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),Matrix.mul_one]
  rw [hw,Matrix.mul_assoc,hv,hu,Matrix.mul_assoc (forward B U hl hr)]
  rfl

namespace Lattice

variable (P : Lattice n m w)

lemma E_support (h : Regular U V) (i : Fin m) :
    screen U.val (P.upper i) * P.E U V i = P.E U V i ∧
    screen V.val (P.exclude i) * P.E U V i = 0 := by
  apply (P.E_range h i _).mp
  obtain ⟨X,hX⟩ := Transverse.inside h.direct (P.upper i) (P.exclude i) (P.grid_mono (by omega))
  unfold E
  rw [hX.image,plane_sq hX.unit]

lemma carry (ha : A.det ≠ 0) (hb : B.det ≠ 0) (hc : C.det ≠ 0) (hd : D.det ≠ 0)
    (he : W*A = B) (hf : D*W = C)
    (h : Regular (advance A U) (advance Cᴴ V))
    (h' : Regular (advance B U) (advance Dᴴ V)) (i : Fin m) :
    P.E (advance B U) (advance Dᴴ V) i * (W * P.E (advance A U) (advance Cᴴ V) i) =
      W * P.E (advance A U) (advance Cᴴ V) i := by
  obtain ⟨hp,hq⟩ := P.E_support h i
  exact (P.E_range h' i _).mpr ⟨advance_support ha hb he U _ hp,
    advance_exclusion hc hd hf V _ hq⟩

end Lattice

namespace Lattice

variable (P : Lattice n m w) (t u : ℝ) (y z : ℂ)

def gain (_P : Lattice n m w) (t u : ℝ) (y z : ℂ) (i : Fin m) : ℂ :=
  Real.exp (drift n (grid w (i.val-2)) t y - drift n (grid w (i.val-2)) u z)

def arrive (B : Operator n) (U : Group n) (i : Fin m) :=
  (Real.exp (-drift n (grid w (i.val-2)) t y) : ℂ) • forward B U (P.lower i) (P.upper i)

def leave (A : Operator n) (U : Group n) (i : Fin m) :=
  (Real.exp (drift n (grid w (i.val-2)) t z) : ℂ) • backward A U (P.lower i) (P.upper i)

lemma quotient (ha : A.det ≠ 0) (hb : B.det ≠ 0) (he : W*A = B)
    (h : Regular (advance A U) V) (i : Fin m) :
    P.X (advance B U) i * (W * P.E (advance A U) V i) =
    (P.gain t u y z i • (P.arrive t y B U i * P.leave u z A U i)) *
      (P.X (advance A U) i * P.E (advance A U) V i) := by
  rw [X,advance_quotient ha hb he U (P.lower i) (P.upper i) (P.lt i).le (P.E_support h i).1]
  simp only [arrive,leave,gain,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    ← Complex.ofReal_mul,← Real.exp_add,X]
  ring_nf
  simp

lemma gain_bound {i : Fin m} (hn : 0 < n) :
    ‖P.gain t u y z i‖ ≤ Real.exp |t*y.im^2 - u*z.im^2| := by
  let j := grid w (i.val-2)
  have hj : j < n := (P.lt i).trans_le (P.upper i)
  have hj' : (j:ℝ)+1 ≤ n := by exact_mod_cast hj
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hb : |((n:ℝ)-2*j-1)/n| ≤ 1 := by
    rw [abs_div,abs_of_pos hn',div_le_iff₀ hn',abs_le]
    constructor <;> linarith only [hj',Nat.cast_nonneg (α:=ℝ) j]
  rw [gain,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
  unfold drift
  calc
    _ = ((n:ℝ)-2*j-1)/n * (t*y.im^2 - u*z.im^2) := by unfold j; ring
    _ ≤ _ := (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hb)

end Lattice

end Kpz.Profile.UniformColour.Certificate.Square.Rotation
