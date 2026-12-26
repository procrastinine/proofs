import Kpz.Fluctuation.Commutant

/-!
# Transporting multiplication to the limiting field

A microscopic comparison controls a product with one bounded
factor from each algebra. Each of the other two factors may tend
to an arbitrary Hilbert vector. This shows that conjugation by
the limiting evolution sends test multipliers to observables.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

open Kpz.Transport Kpz.Fibre Kpz.Profile.Cut Kpz.ZeroMomentum

variable {q : Mat (Fin d)} {b : ℕ → ℤ} {t : ℝ} {X Y : ℕ → Hs d}

open UniformSpace

open Kpz.ModeExclusion.Quantum

variable {Z : ℕ → Hs d} {F : Window d L}

variable {A B : Operator d}

variable {T : ℕ → Hs d →L[ℂ] Hs d} {V : Space d ≃ₗᵢ[ℂ] Space d}

def Induces (T : ℕ → Hs d →L[ℂ] Hs d) (V : Space d ≃ₗᵢ[ℂ] Space d) :=
  ∀ {X : ℕ → Hs d} (hx : Strong X),
    ∃ hy : Strong (fun N => T N (X N)), hy.vec = V hx.vec

lemma time_induces (hd : 2 ≤ d) (t : ℝ) : Induces (physical d t) (flow hd t) := by
  intro X hx
  exact ⟨physical_strong hd t hx,(evolution_vec hd t hx).symm⟩

variable (hr : ∀ N, Realized (T N)) (hv : Induces T V)

include hr hv

lemma Induces.fixed : V (unitVec d) = unitVec d := by
  obtain ⟨h,h₁⟩ := hv test_one.strong
  change V test_one.strong.vec = test_one.strong.vec
  rw [← h₁]
  refine Strong.vec_congr _ _ fun N => ?_
  rw [← Kpz.TraceState.setting_emb_one 0 1,(hr N).on_one]

lemma Induces.estimate {x y : TestSeq d} {C D : ℝ} (hx : TestBound x C) (hy : TestBound y D)
    (z w : TestSeq d) :
    ‖V (realize d (times z x))-realize d (times y w)‖ ≤
      C * ‖V (realize d z)-realize d y‖ + D * ‖V (realize d x)-realize d w‖ := by
  obtain ⟨h₁,e₁⟩ := hv (istest (times z x)).strong
  obtain ⟨h₂,e₂⟩ := hv (istest z).strong
  obtain ⟨h₃,e₃⟩ := hv (istest x).strong
  simp only [realize_eq,← e₁,← e₂,← e₃]
  apply le_of_tendsto_of_tendsto (h₁.vec_distance (istest (times y w)).strong)
    (((h₂.vec_distance (istest y).strong).const_mul C).add
      ((h₃.vec_distance (istest w).strong).const_mul D))
  filter_upwards [hx,hy] with N hN hN'
  obtain ⟨m,c,f,u,v,a,b⟩ := (hN.and (hN'.and ((eval_box x N).and ((eval_box y N).and
    ((eval_box z N).and (eval_box w N)))))).exists
  simp only [times_val,← u,← v,← a,← b,product_emb]
  exact ((hr N).on_mul _ _ _ _ _).trans (add_le_add
    (mul_le_mul_of_nonneg_right c (norm_nonneg _))
    (mul_le_mul_of_nonneg_right f (norm_nonneg _)))

lemma Induces.product_bound {x y : TestSeq d} {C D : ℝ} (hx : TestBound x C)
    (hy : TestBound y D) (z w : Space d) :
    ‖V (multiplier x z)-multiplier y w‖ ≤
      C * ‖V z-realize d y‖ + D * ‖V (realize d x)-w‖ := by
  refine DenseRange.induction_on (realize_dense d) z
    (isClosed_le (by fun_prop) (by fun_prop)) fun a => ?_
  refine DenseRange.induction_on (realize_dense d) w
    (isClosed_le (by fun_prop) (by fun_prop)) fun b => ?_
  rw [multiplier_test,multiplier_test,times_commute x]
  exact Induces.estimate hr hv hx hy a b

theorem Induces.conj_test (x : TestSeq d) : V.conjStarAlgEquiv (multiplier x) ∈ observables d := by
  apply observable_of_test
  intro y
  obtain ⟨_,_,hx⟩ := test_bound x
  obtain ⟨_,_,hy⟩ := test_bound y
  have h := Induces.product_bound hr hv hx hy (V.symm (realize d y)) (V (realize d x))
  rw [V.apply_symm_apply,sub_self,sub_self,norm_zero,mul_zero,mul_zero,add_zero] at h
  have h₁ : V.symm (unitVec d) = unitVec d := V.symm_apply_eq.mpr (Induces.fixed hr hv).symm
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,h₁,unitVec,multiplier_vacuum]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

end Kpz.Fluctuation
