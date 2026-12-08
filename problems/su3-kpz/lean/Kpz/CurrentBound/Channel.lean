import Kpz.CurrentBound.Equivariant

/-! # Finite gate products and their normalized partial-trace channels -/

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker InnerProductSpace

namespace Kpz.CurrentBound

open Kpz.Lax

/-! ### Gate products and the concrete channel -/

namespace Frame

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d r : ℕ} {n : Type*} [Fintype n]
  [DecidableEq n] (F : Frame ι d r n)

/-- `U_l = R_{l_0} R_{l_1} ⋯`. -/
def Ul (l : List (Fin r)) : Matrix ι ι ℂ := (l.map F.R).prod

lemma Ul_cons (j : Fin r) (l : List (Fin r)) : F.Ul (j :: l) = F.R j * F.Ul l := by
  simp [Ul]

lemma conjL_eq (l : List (Fin r)) (Y : Matrix ι ι ℂ) :
    F.conjL l Y = (F.Ul l)ᴴ * Y * F.Ul l := by
  induction l generalizing Y with
  | nil => simp [Ul]
  | cons j l ih =>
    rw [conjL_cons, ih, Phi_apply, Ul_cons, conjTranspose_mul]
    simp only [Matrix.mul_assoc]

lemma Ul_unitary (l : List (Fin r)) : (F.Ul l)ᴴ * F.Ul l = 1 := by
  induction l with
  | nil => simp [Ul]
  | cons j l ih =>
    rw [Ul_cons, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (F.R j)ᴴ,
      (F.R_unitary j).1, Matrix.one_mul, ih]

end Frame

variable {d s r : ℕ} [NeZero d]

/-- The gate product `U_G` of the gates at the sites of `G` (larger sites to the left). -/
def UG (G : Finset (Fin r)) : Matrix (Big d s r) (Big d s r) ℂ :=
  (Fc d s r).Ul ((lI r).filter (· ∈ G))

/-- The channel `𝒯_G Y = τ_A(U_G^*(1 ⊗ Y)U_G)` on `Alg_I` (eq:finite-channel). -/
def Tc (G : Finset (Fin r)) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) : Matrix (Cfg d r) (Cfg d r) ℂ :=
  ptrA ((UG (s := s) G)ᴴ * siteHom (SymIdx d s) (Cfg d r) Y * UG G)

lemma chan_site (G : Finset (Fin r)) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    (Fc d s r).chan G (siteHom _ _ Y) = siteHom _ _ (Tc (s := s) G Y) := by
  rw [Frame.chan_apply, Frame.conjL_eq, Vptr_eq]; rfl

lemma chan_iter (Y : Matrix (Cfg d r) (Cfg d r) ℂ) (N : ℕ) :
    ((Fc d s r).chan univ)^[N] (siteHom _ _ Y) = siteHom _ _ ((Tc (s := s) univ)^[N] Y) := by
  induction N generalizing Y with
  | zero => rfl
  | succ N ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, chan_site, ih]

end Kpz.CurrentBound
