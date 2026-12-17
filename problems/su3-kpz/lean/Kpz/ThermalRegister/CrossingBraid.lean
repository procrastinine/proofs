import Kpz.ThermalRegister.Crossing

/-!
# A braid involving the crossed gate

Clear the denominator of the physical gate. Its crossed numerator
is still a polynomial matrix, so the real Yang–Baxter theorem and
polynomial continuation apply. The resulting equation holds even
at the special rapidity where some of the auxiliary eigenvalues
vanish.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker

namespace Kpz.ThermalRegister

variable {N : ℕ} {G : LieAlg N}
  {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (A : Rep G α) (B : Rep G β)

variable {A B} {R : ℝ → PairM α β} (r : LiftGate R)
  (hr : ∀ u, GateAt A B u (R u))

include hr in
theorem numerator_intertwines (z : ℂ) : Intertwines A B z (r.num z) := by
  constructor
  · intro a
    have h := PolyMatrix.const (siteL A a + siteR B a)
    refine (r.poly.mul h).axis (h.mul r.poly) (fun u => ?_) z
    rw [r.clears, smul_mul_assoc, mul_smul_comm, ((hr u).total a).eq]
  · intro a
    have hp := (PolyMatrix.const (siteL (κ:=β) A a)).smul PolyScalar.id
    have hq := PolyMatrix.const (bilinear A B a)
    refine (r.poly.mul (hp.add hq)).axis ((hp.sub hq).mul r.poly) (fun u => ?_) z
    rw [r.clears, smul_mul_assoc, mul_smul_comm, (intertwines_real (hr u)).2]

theorem shifted_poly (G : LieAlg N) : PolyScalar (shifted G) := by
  refine ⟨-Polynomial.X - Polynomial.C (Complex.I * G.Cadj/4),fun z => ?_⟩
  simp [shifted]

def polynomialLift {γ : Type} {M : ℂ → Matrix γ γ ℂ} (hp : PolyMatrix M) :
    LiftGate (fun u : ℝ => M u) where
  denom := 1
  num := M
  poly := hp
  safe _ := by simp
  clears _ := by simp

variable {D : ℂ → PairM α α} (hp : PolyMatrix D)
  (hd : ∀ z : ℝ, GateAt A (contra A) z (D z))
  [Nonempty α] [Nonempty β]

include hr hp hd

theorem crossing_braid (x y : ℂ) :
    braidDiff (D x) (r.num y) (pt (r.num (shifted G (y-x)))) = 0 := by
  let p := polynomialLift hp
  let t := polynomialLift ((r.poly.comp (shifted_poly G)).map pt)
  have ht (b : ℝ) : GateAt (contra A) B b (pt (r.num (shifted G b))) := by
    have he := (numerator_intertwines r hr (shifted G b)).transpose
    rw [shifted_involutive] at he
    exact he.real
  have h (a b : ℝ) :
      braidDiff (D a) (R (a+b)) (pt (r.num (shifted G b))) = 0 := by
    have he := yang_baxter p.continuous r.continuous t.continuous hd hr ht (a+b) b 0
    rw [add_sub_cancel_right, sub_zero, sub_zero] at he
    exact sub_eq_zero.mpr he
  have he := LiftGate.numerator p r t h x (y-x)
  rw [add_sub_cancel] at he
  exact he

theorem crossing_at (t : ℂ) (u : ℝ) :
    braidDiff (D (t + Complex.I * G.Cadj/4)) (R (-u)) (pt (r.num (u+t))) = 0 := by
  have h := crossing_braid r hr hp hd (t + Complex.I * G.Cadj/4) ((-u:ℝ):ℂ)
  rw [show shifted G (((-u:ℝ):ℂ) - (t + Complex.I * G.Cadj/4)) = (u:ℂ)+t by
    rw [shifted, Complex.ofReal_neg]; ring, r.clears] at h
  have he := braid_smul h 1 (r.denom.eval ((-u:ℝ):ℂ))⁻¹ 1
  rwa [one_smul, one_smul, inv_smul_smul₀ (r.safe _)] at he

end Kpz.ThermalRegister
