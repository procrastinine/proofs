import Kpz.Profile.ScatterDoubleBraid

/-!
# The four-factor exchange identity

An adjacent move exchanges its two spectral shifts without disturbing
the other two generators. Four such moves exchange the two ordered
pairs of shifts.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound Kpz.LaxFamily

namespace Kpz.Profile.Scatter.Braid

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ℕ} [NeZero d]
  {X Y Z T : Action ι d} {ξ : ι → ℂ} {P Q R : ℂ → Mat ι}
  {a b c e : ℂ} {W : Mat ι}

def two (X Y : Action ι d) (a b : ℂ) := (X + a • 1) * (Y + b • 1)

def four (X Y Z T : Action ι d) (a b c e : ℂ) := two X Y a b * two Z T c e

lemma fixed_shift (h : Intertwines W X X) (a : ℂ) :
    Intertwines W (X + a • 1) (X + a • 1) :=
  h.add ((Intertwines.one _).smul _)

lemma Adjacent.swap (h : Adjacent X Y Z T ξ P) (ha : |(a-b).re| < 1) :
    Intertwines (P (a-b)) (two X Y a b) (two X Y b a) := by
  simpa only [two, zero_add] using h.exchange ha 0

lemma Adjacent.keep (h : Adjacent X Y Z T ξ P) (z c e : ℂ) :
    Intertwines (P z) (two Z T c e) (two Z T c e) :=
  (fixed_shift (h.next _) c).product (fixed_shift (h.far _) e)

lemma Adjacent.swap_mid (h : Adjacent Y Z X T ξ Q) (hb : |(b-c).re| < 1) (a e : ℂ) :
    Intertwines (Q (b-c)) (four X Y Z T a b c e) (four X Y Z T a c b e) := by
  have he := ((fixed_shift (h.next (b-c)) a).product (h.swap hb)).product
    (fixed_shift (h.far _) e)
  simpa only [four, two, Matrix.mul_assoc] using he

lemma crossing_action (hp : Adjacent X Y Z T ξ P) (hq : Adjacent Y Z X T ξ Q)
    (hr : Adjacent Z T Y X ξ R) (h : Near a b c e) :
    Intertwines (cross P Q R a b c e) (four X Y Z T a b c e) (four X Y Z T c e a b) := by
  have h₁ := hq.swap_mid h.bc a e
  have h₂ := (hr.rotate.keep (b-e) a c).product (hr.swap h.be)
  have h₃ := (hp.swap h.ac).product (hp.keep (a-c) e b)
  have h₄ := hq.swap_mid h.ae c b
  exact h₄.trans (h₃.trans (h₂.trans h₁))

lemma two_map (X Y : Action ι d) {κ : Type} [Fintype κ] [DecidableEq κ]
    (f : Mat ι →ₐ[ℂ] Mat κ) (a b : ℂ) :
    f.mapMatrix (two X Y a b) = two (f.mapMatrix X) (f.mapMatrix Y) a b := by
  rw [two, two, map_mul, map_add, map_add, map_smul, map_smul, map_one]

lemma restore (X Y : Action ι d) :
    Intertwines swapM ((auxHom ι ι).mapMatrix X * (siteHom ι ι).mapMatrix Y)
      ((siteHom ι ι).mapMatrix X * (auxHom ι ι).mapMatrix Y) := by
  have hx : Intertwines swapM ((auxHom ι ι).mapMatrix X) ((siteHom ι ι).mapMatrix X) :=
    fun i j => register_swap_left (X i j)
  have hy : Intertwines swapM ((siteHom ι ι).mapMatrix Y) ((auxHom ι ι).mapMatrix Y) :=
    fun i j => register_swap_right (Y i j)
  exact hx.product hy

end Kpz.Profile.Scatter.Braid
