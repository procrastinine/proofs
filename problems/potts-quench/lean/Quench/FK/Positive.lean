module

public import Quench.FK.Character

/-!
# Ferromagnetic correlation inequalities for character sums

For every integer number of colours the spin mean is nonnegative
and increases when edge strengths or boundary identifications are
increased. Two such observables have nonnegative covariance, even
when their supports overlap.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

open Potts
variable {V E C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [AddCommGroup C]
    {r s : Setoid V} {f g : (V → C) → ℝ}

namespace Model

variable [DecidableEq C] (P : Model V E) (r : Setoid V) (T : Finset E)

theorem fourier_nonneg (hq : P.q = Potts.q C) (hf : PositiveFourier f) :
    0 ≤ P.spinMean r T f := by
  rw [P.edwards_sokal _ _ hq]
  exact P.mean_nonneg r T fun _ _ => hf.nonneg _

theorem fourier_covariance (hq : P.q = Potts.q C)
    (hf : PositiveFourier f) (hg : PositiveFourier g) :
    0 ≤ P.spinCov r T f g := by
  rw [spinCov,P.edwards_sokal _ _ hq,P.edwards_sokal _ _ hq,P.edwards_sokal _ _ hq]
  apply sub_nonneg.mpr
  have hu (G : (V → C) → ℝ) (hG : PositiveFourier G) :
      Monotone (fun ω => colourMean (r ⊔ links P.ends ω) G) :=
    fun _ _ h => hG.mono (sup_le_sup le_rfl (links_mono _ h))
  exact (P.association T r (hu _ hf) (hu _ hg)).trans
    (P.mean_mono r T fun _ _ => hf.product hg _)

variable {P r} {Q : Model V E}

theorem Increase.fourier_mean (h : Increase P Q) (hr : r ≤ s)
    (hq : P.q = Potts.q C) (hf : PositiveFourier f) :
    P.spinMean r T f ≤ Q.spinMean s T f := by
  rw [P.edwards_sokal _ _ hq,Q.edwards_sokal _ _ (h.q.symm.trans hq)]
  apply h.comparison T hr
  intro ω ξ hω
  rw [h.ends]
  exact hf.mono (sup_le_sup hr (links_mono _ hω))

omit [DecidableEq V] in
theorem bonds {K : Type*} (s : Finset K) (e : K → V × V) (hp : 1 < Potts.q C) :
    PositiveFourier (fun c : V → C => ∏ k ∈ s, bond (e k) c) := by
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty] using (PositiveFourier.one (A := V → C))
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (PositiveFourier.difference _ hp).mul ih

theorem product_bonds_nonneg {I J : Type*} [Fintype I] [Fintype J]
    (P : Model V E) (r : Setoid V) (hq : P.q = Potts.q C) (hp : 1 < P.q)
    (x : I → V × V) (y : J → V × V) :
    0 ≤ P.spinCov r T
      (fun c : V → C => ∏ i, bond (x i) c) (fun c => ∏ j, bond (y j) c) := by
  exact P.fourier_covariance r T hq (bonds _ x (hp.trans_eq hq)) (bonds _ y (hp.trans_eq hq))

end Model

end Quench.FK
