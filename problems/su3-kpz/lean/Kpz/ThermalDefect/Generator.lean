import Kpz.ThermalDefect.SiteLaw

/-!
# Logarithmic derivatives of displaced gates

These identities concern a single real path of invertible matrices.
Unitarity is needed only to infer that the generator is skew-Hermitian.
Intertwiners may be rectangular.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter
open scoped Matrix.Norms.Operator ContDiff Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalDefect

variable {d n : ℕ} [NeZero d] {ι κ μ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]
  {X : Term ι d} {Y : Term κ d} {Z : Term μ d}

open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy
variable {N m : ℕ} [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
    {Q : RationalSquare V} {c : Flows}

variable {F : ℝ → Term ι d} {H : ℝ → Term κ d}

open Kpz.Profile.Cut.Jet

variable {U : ℂ → Term ι d} {D : ℂ → Term κ d} {w : ℂ}


structure Generates (P X : ℝ → Mat ι) : Prop where
  smooth : Smooth P
  unit : ∀ t, IsUnit (P t)
  equation : ∀ t, deriv P t = -(P t * X t)

namespace Generates
variable {P A B S : ℝ → Mat ι}

lemma of_constant (R : Mat ι) (hr : IsUnit R) :
    Generates (fun _ => R) (fun _ => 0) :=
  ⟨contDiff_const, fun _ => hr, fun _ => by erw [deriv_const,Matrix.mul_zero,neg_zero]⟩

lemma map (h : Generates P A) (L : Mat ι →ₐ[ℂ] Mat κ) :
    Generates (fun t => L (P t)) (fun t => L (A t)) where
  smooth := smooth_linear (L.toLinearMap.restrictScalars ℝ) h.smooth
  unit t := (h.unit t).map L
  equation t := by
    have e := iterated_linear (L.toLinearMap.restrictScalars ℝ) h.smooth 1 t
    erw [iteratedDeriv_one, iteratedDeriv_one,h.equation] at e
    exact e.trans ((map_neg L _).trans (congrArg Neg.neg (map_mul L _ _)))

lemma product (h : Generates P A) (g : Generates S B) :
    Generates (fun t => P t * S t)
      (fun t => B t + Ring.inverse (S t) * A t * S t) where
  smooth := h.smooth.mul g.smooth
  unit t := (h.unit t).mul (g.unit t)
  equation t := by
    refine (deriv_fun_mul (h.smooth.differentiable (by simp) t)
      (g.smooth.differentiable (by simp) t)).trans ?_
    refine (congrArg₂ (fun X Y => X * S t + P t * Y) (h.equation t) (g.equation t)).trans ?_
    simp only [Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_add,← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (P t) (S t) (Ring.inverse _),Ring.mul_inverse_cancel _ (g.unit t),
      Matrix.mul_one,add_comm,neg_add]

lemma unitary (h : Generates P A) (hp : ∀ t, (P t)ᴴ * P t = 1) : Skew A := by
  have he : Displacement.source P = A := by
    funext t
    rw [Displacement.source,h.equation,Matrix.mul_neg,neg_neg,
      ←Matrix.mul_assoc,hp t,Matrix.one_mul]
  rw [← he]
  exact source_skew h.smooth hp

omit [NeZero d] in
theorem skew_change {R T : Mat ι} (hr : R*T = 1) (ht : T*R = 1)
    (h : Generates P A) (hm : ∀ t, (P t)ᴴ * (Rᴴ*R) * P t = Rᴴ*R) :
    Skew (fun t => R * A t * T) := by
  let P' := fun t => R * P t * T
  have hu : ∀ t, (P' t)ᴴ * P' t = 1 := by
    intro t
    have e := congrArg (fun x => Tᴴ * x * T) (hm t)
    dsimp only [P']
    rw [conjTranspose_mul,conjTranspose_mul]
    have hs : Tᴴ * (Rᴴ * R) * T = 1 := by
      rw [← Matrix.mul_assoc,← conjTranspose_mul,hr,conjTranspose_one,
        Matrix.one_mul,hr]
    exact (by simpa only [Matrix.mul_assoc] using e.trans hs)
  have ht' : Generates P' (fun t => R * A t * T) := by
    have he := ((of_constant R (isUnit_iff_exists_inv.mpr ⟨T,hr⟩)).product h).product
      (of_constant T (isUnit_iff_exists_inv.mpr ⟨R,ht⟩))
    have hi : Ring.inverse T = R := by
      have hi' : IsUnit T := isUnit_iff_exists_inv.mpr ⟨R,ht⟩
      calc
        _ = Ring.inverse T * (T*R) := by rw [ht, Matrix.mul_one]
        _ = R := by rw [← Matrix.mul_assoc,Ring.inverse_mul_cancel _ hi',Matrix.one_mul]
    simpa only [Matrix.mul_zero, Matrix.zero_mul,add_zero,zero_add,hi] using he
  exact ht'.unitary hu

omit [NeZero d] in
theorem wire {P : ℝ → Term ι d} {S : ℝ → Term κ d} {J : Matrix ι κ ℂ}
    (h : Generates P F) (g : Generates S H) (hJ : ∀ t, Wire J (P t) (S t)) (t : ℝ) :
    Wire J (F t) (H t) := by
  have e := jet_register h.smooth g.smooth hJ 1 t
  have hw := hJ t
  unfold Wire at hw
  rw [iteratedDeriv_one,iteratedDeriv_one] at e
  have e' : -(P t * F t) * (J ⊗ₖ (1:One d)) =
      (J ⊗ₖ (1:One d)) * -(S t * H t) :=
    (congrArg (fun x => x * (J ⊗ₖ (1:One d))) (h.equation t).symm).trans
      (e.trans (congrArg (fun x => (J ⊗ₖ (1:One d)) * x) (g.equation t)))
  rw [Matrix.neg_mul,Matrix.mul_neg,neg_inj,Matrix.mul_assoc,
    ← Matrix.mul_assoc (J ⊗ₖ (1:One d)),← hw, Matrix.mul_assoc] at e'
  have he := congrArg (fun x : Matrix (ι × Fin d) (κ × Fin d) ℂ => Ring.inverse (P t) * x) e'
  simp only [← Matrix.mul_assoc,Ring.inverse_mul_cancel _ (h.unit t),Matrix.one_mul] at he
  exact he

end Generates

omit [NeZero d] in
lemma Holomorphic.generates (h : Holomorphic U) (hw : Strip.inside w) :
    Generates (displaced U w) (field U w) where
  smooth := shift_smooth h.analytic hw
  unit t := h.unit _ (shift_inside hw t)
  equation t := by
    have hv := shift_inside hw t
    erw [shift_deriv (h.analytic _ hv),field,displaced,displaced,tangent,← Matrix.mul_assoc,
      Ring.mul_inverse_cancel _ (h.unit _ hv),Matrix.one_mul]
    rfl

end Kpz.ThermalDefect
