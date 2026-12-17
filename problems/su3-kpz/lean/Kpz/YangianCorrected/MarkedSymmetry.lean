import Kpz.YangianCorrected.MarkedSupport

/-!
# Symmetries of the local end terms

A local spin rotation is combined with the corresponding rotation
of the register. Matrices on sites outside the interval need no
register action.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalVertex Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected
open Axis

namespace Cartesian.Family

variable {ι α : Type} [Fintype α] [DecidableEq α]
variable {F : Family ι (Mat α)} {t : Finset ι} {m l k n L r p s : ℕ} {K : ℝ}

open Kpz.Yangian.Corrected.Symmetric Fundamental
variable [DecidableEq ι] {i : ι} {c : ℂ} {j : ℕ}

open Window Complex
variable {x : ℂ} {u b D : ℝ} {w d : ℕ} {H : Mat α} {o : ι}

structure EndComm (F : Family ι (Mat α)) (t : Finset ι)
    (p s m n : ℕ) (x : ℂ) (Z : PairM (SymIdx 2 s) α) : Prop where
  commute : ∀ v, Commute Z (Symmetric.trial (F.stepSeries t m n v) p s x)
  adjoint : ∀ v, Commute (star Z) (Symmetric.trial (F.stepSeries t m n v) p s x)

variable {Z : PairM (SymIdx 2 s) α} {Y : Mat α}

omit [DecidableEq ι] in
theorem Tested.end_passive (h : F.Tested t r) (a : F.Away t m n Y) (hm : m ≤ n) (p s : ℕ)
    (x : ℂ) : F.EndComm t p s m n x (siteHom _ _ Y) where
  commute v := trial_passive (h.solution hm v) a.basis (a.parameter v) _ _ _
  adjoint v := by
    rw [star_siteHom]
    have ha := a.adjoint h.hermitian
    exact trial_passive (h.solution hm v) ha.basis (ha.parameter v) _ _ _

omit [DecidableEq ι] in
theorem Tested.end_rotates (h : F.Tested t r) (hm : m ≤ n) (p s : ℕ)
    (x : ℂ) (a : Fin 3) : F.EndComm t p s m n x (combinedSpin s (Q F.S m n) a) := by
  have hh (v) := h.solution hm v
  have he : star (combinedSpin s (Q F.S m n) a) = combinedSpin s (Q F.S m n) a := by
    rw [combinedSpin,star_add,star_auxHom,star_siteHom,spin_hermitian,h.selfadjoint]
  simp only [← F.basis_Q] at hh
  constructor
  · exact fun v => trial_rotates (hh v) p s x a
  · rw [he]
    exact fun v => trial_rotates (hh v) p s x a

lemma EndComm.incoming (h : F.EndComm t p s m n x Z) (i : ι) (c : ℂ) :
    Commute Z (F.incoming t p s m n x i c) :=
  (commute_inverse (h.commute _)).mul_right
    (commute_deriv (F.moved_diff t p s m n x _ c) fun _ => h.commute _)

lemma EndComm.outgoing (h : F.EndComm t p s m n x Z) (o : ι) (c : ℂ) :
    Commute Z (F.outgoing t p s m n x o c) :=
  (commute_deriv (F.moved_diff t p s m n x _ c) fun _ => h.commute _).mul_right (commute_inverse (h.commute _))

omit [DecidableEq ι] in
lemma EndComm.starred (h : F.EndComm t p s m n x Z) : F.EndComm t p s m n x (star Z) :=
  ⟨h.adjoint,by rw [star_star];exact h.commute⟩

lemma EndComm.entrance (h : F.EndComm t p s m (m+w) x Z) (i : ι) :
    Commute Z (F.entrance t p s w m x i) := by
  apply Commute.smul_right
  refine (h.incoming i (-I)).add_right ?_
  rw [← commute_star_comm]
  exact h.starred.incoming i (-I)

lemma EndComm.exitTerm (h : F.EndComm t p s (n-w) n x Z) (o : ι) :
    Commute Z (F.exitTerm t p s w n x o) := by
  apply Commute.smul_right
  refine (h.outgoing o I).neg_right.add_right ?_
  rw [← commute_star_comm]
  exact (h.starred.outgoing o I).neg_right

end Cartesian.Family
end Kpz.Yangian.Corrected

