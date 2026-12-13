module

public import Squeezing.HomogeneousSpectrum

@[expose] public section

/-!
# Exactly which twists belong to the closure of a Hamiltonian flow?

A single twist angle imposes a congruence on the integer relations.
Requiring every angle turns the congruence into a real equality.
These criteria concern approximation of the whole propagator and
are independent of the chosen simultaneous eigenbasis.
-/

noncomputable section
namespace Squeezing.Homogeneous

open ChainOperators Mixed

variable {N : ℕ} {H : Op N} {ι : Type*} [Fintype ι]
  {B : OrthonormalBasis ι ℂ (Space N)} {E q : ι → ℝ} {ε : ℝ}

theorem only_zero {x : ℝ} (h : ∀ a : ℝ, phase (a*x) = 1) : x = 0 := by
  by_contra hx
  have hh := congrArg Complex.re (h (Real.pi/x))
  rw [div_mul_cancel₀ _ hx,phase_re,Real.cos_pi,Complex.one_re] at hh
  norm_num at hh

namespace Joint

variable (b : Joint H B E q)
include b

theorem phases {t w χ : ℝ} (hh : ‖propagator H t - phase w • twist N χ‖ < ε) (i : ι) :
    ‖phase (t*E i)-phase (χ*((N:ℝ)/4)-w+χ*centeredSquare N q i)‖ < ε := by
  have hu := (propagator H t - phase w • twist N χ).le_opNorm (B i)
  rw [sub_apply,level (b.energy i),smul_apply,square_level (b.charge i),smul_smul,
    ←phase_add,←sub_smul,norm_smul,B.norm_eq_one,mul_one,mul_one] at hu
  rw [←phase_neg_shift,show -(χ*((N:ℝ)/4)-w+χ*centeredSquare N q i) =
    w + -(χ*q i^2) by unfold centeredSquare; ring]
  exact hu.trans_lt hh

theorem fixed (χ : ℝ) :
    (∀ L ε : ℝ, 0 < ε → ∃ t w : ℝ, L < t ∧ ‖propagator H t - phase w • twist N χ‖ < ε) ↔
      RelativeCompatible E (fun i => χ*centeredSquare N q i) := by
  rw [←relative_kronecker]
  constructor
  · intro h L ε hε
    obtain ⟨t,w,ht,hh⟩ := h L ε hε
    exact ⟨t,_,ht,b.phases hh⟩
  intro h L ε hε
  obtain ⟨t,w,ht,hh⟩ := h L ε hε
  exact ⟨t,_,ht,b.distance hε hh⟩

theorem fixed_centered (χ : ℝ) :
    (∀ L ε : ℝ, 0 < ε → ∃ t : ℝ, L < t ∧
      ‖propagator H t - phase (χ*((N:ℝ)/4)) • twist N χ‖ < ε) ↔
      Compatible E (fun i => χ*centeredSquare N q i) := by
  rw [←kronecker]
  constructor
  · intro h L ε hε
    obtain ⟨t,ht,hh⟩ := h L ε hε
    refine ⟨t,ht,fun i => ?_⟩
    simpa only [sub_self,zero_add] using b.phases hh i
  intro h L ε hε
  obtain ⟨t,ht,hh⟩ := h L ε hε
  refine ⟨t,ht,?_⟩
  simpa only [sub_zero] using b.distance (t:=t) (w:=0) (χ:=χ) hε
    (fun i => by simpa only [zero_add] using hh i)

theorem twists_iff : Twists H ↔ RelativeSpans E (centeredSquare N q) := by
  refine ⟨?_,b.twists⟩
  intro h n h₀ hn
  apply only_zero
  intro a
  rw [←dot_scale]
  exact (b.fixed a).mp (h a) n h₀ hn

theorem centered_iff : CenteredTwists H ↔ Spans E (centeredSquare N q) := by
  refine ⟨?_,b.centered⟩
  intro h n hn
  apply only_zero
  intro a
  rw [←dot_scale]
  exact (b.fixed_centered a).mp (h a) n hn

end Joint

end Squeezing.Homogeneous
