module

public import Squeezing.HomogeneousCoefficient

@[expose] public section

/-!
# An explicit exceptional-set test at transcendental parameters
-/

noncomputable section
namespace Squeezing.Homogeneous
open Filter ChainOperators
open scoped Topology InnerProductSpace

open Relations

variable {N : ℕ} {A : ℝ → Op N} {x y : ℝ}

theorem transcendental_complex (hx : Transcendental ℤ x) : Transcendental ℚ (x:ℂ) := by
  have hr : Transcendental ℚ x := fun h => hx ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr h)
  exact hr.ringHom_of_comp_eq (RingHom.id ℚ) Complex.ofRealHom Function.surjective_id
    Complex.ofReal_injective (by ext; simp)

theorem quarter_number {x : ℝ} {a : ℤ} (h : 4*x = (a:ℝ)) : (x:ℂ) ∈ numbers := by
  rw [show x = (a:ℝ)/4 by linarith]
  push_cast
  exact numbers.div_mem (numbers.intCast_mem _) (by norm_num)

theorem Joint.charge_number {ι : Type*} [Fintype ι]
    {b : OrthonormalBasis ι ℂ (Space N)} {E q : ι → ℝ} {H : Op N}
    (h : Joint H b E q) (n : ι → ℤ) :
    Complex.I*(dot n (centeredSquare N q):ℂ) ∈ numbers := by
  have hq : Quarter (centeredSquare N q) := by
    intro i
    obtain ⟨a,ha⟩ := quarter_charge h i
    refine ⟨a-(N:ℤ),?_⟩
    dsimp only at ha
    rw [centeredSquare]
    push_cast
    linarith
  obtain ⟨a,ha⟩ := hq.linear n
  exact numbers.mul_mem I_algebraic (quarter_number ha)

/-- To rule out an exact integer relation at a transcendental coupling it
is enough to rule out its phase sum at one specialization. -/
theorem Pencil.twists (ha : Pencil A) (hx : Transcendental ℤ x)
    (h : SpinHamiltonian (A x)) (ht : SpinHamiltonian (A y)) (hw : Twists (A y)) :
    Twists (A x) := by
  obtain ⟨b,E,q,j⟩ := joint_exists h.1 h.2
  obtain ⟨d,e,r,k⟩ := joint_exists ht.1 ht.2
  apply j.twists
  intro n hn he
  by_contra hh
  let z := Complex.I*(dot n (centeredSquare N q):ℂ)
  have hp : Poly (fun t => probe (coordinates N) n z (marked (A t) (target N))) :=
    Poly.test n (j.charge_number n) (marked_polynomial ha)
  have h0 := signal_zero (coordinates N) n j.energy j.target_value he
  have h1 := hp.transport (transcendental_complex hx) h0 y
  refine signal_nonzero (coordinates N) n _ k.energy k.target_value ?_ h1
  intro m hm hm' hf
  exact hh (hf.symm.trans ((k.twists_iff.mp hw) m (hm.trans hn) hm'))

end Squeezing.Homogeneous
