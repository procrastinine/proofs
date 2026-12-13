module

public import Quench.Three.Contour.Deriv
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Finitely many exceptional points do not separate the contour

A function with zero local derivative on a punctured ball has a
constant extension over its center. Iterating removes any finite set
of possible zeros from the constancy argument.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Complex
namespace Quench.Potts.Contour

open Set Metric OpenPartialHomeomorph

theorem punctured_ball (a : ℂ) {r : ℝ} (hr : 0 < r) :
    IsConnected (ball a r \ {a}) := by
  let F : OpenPartialHomeomorph ℂ ℂ := univBall a r
  have he : F '' ({0}ᶜ : Set ℂ) = ball a r \ {a} := by
    have ht : F.target = ball a r := univBall_target a hr
    have hs (x : ℂ) : x ∈ F.source := by simp [F]
    have h₀ : F 0 = a := univBall_apply_zero _ _
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      refine ⟨ht ▸ F.map_source (hs y),fun he => hy ?_⟩
      exact F.injOn (hs y) (hs 0) ((show F y = a from he).trans h₀.symm)
    intro hx
    have hx' : x ∈ F.target := ht.symm ▸ hx.1
    refine ⟨F.symm x,fun he => hx.2 ?_,F.right_inv hx'⟩
    change F.symm x = 0 at he
    exact (F.right_inv hx').symm.trans ((congrArg F he).trans h₀)
  rw [← he]
  have hc : Continuous F := continuous_univBall _ _
  exact ((isPathConnected_compl_singleton_of_one_lt_rank
    (by rw [rank_real_complex]; exact_mod_cast (one_lt_two : (1:ℕ) < 2)) (0:ℂ)).image hc).isConnected

theorem local_constant_except {U T : Set ℂ} {F : ℂ → Cylinder} {x y : ℂ}
    (ho : IsOpen U) (hc : IsPreconnected U) (ht : T.Finite)
    (h : ∀ z ∈ U, z ∉ T → HasLocalDeriv F 0 z)
    (hx : x ∈ U) (hx' : x ∉ T) (hy : y ∈ U) (hy' : y ∉ T) : F x = F y := by
  classical
  induction T,ht using Set.Finite.induction_on generalizing F with
  | empty => exact local_constant ho hc (fun z hz => h z hz (notMem_empty _)) hx hy
  | @insert a T ha ht ih =>
    have hx₀ : x ≠ a := fun he => hx' (he ▸ Set.mem_insert _ _)
    have hy₀ : y ≠ a := fun he => hy' (he ▸ Set.mem_insert _ _)
    have hx₁ : x ∉ T := fun ht => hx' (Set.mem_insert_of_mem _ ht)
    have hy₁ : y ∉ T := fun ht => hy' (Set.mem_insert_of_mem _ ht)
    by_cases hu : a ∈ U
    · obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp (ho.sdiff ht.isClosed) a ⟨hu,ha⟩
      have hp := punctured_ball a hr
      obtain ⟨b,hb⟩ := hp.nonempty
      let G := fun z => if z = a then F b else F z
      have he : G =ᶠ[𝓝 a] (fun _ => F b) := by
        filter_upwards [ball_mem_nhds a hr] with w hw
        unfold G
        split
        · rfl
        next hn =>
          refine local_constant (isOpen_ball.sdiff isClosed_singleton)
            hp.isPreconnected ?_ ⟨hw,hn⟩ hb
          intro z hz
          exact h _ (hs hz.1).1 fun e => (Set.mem_insert_iff.mp e).elim hz.2 (hs hz.1).2
      have hg (z : ℂ) (hz : z ∈ U) (hnt : z ∉ T) : HasLocalDeriv G 0 z := by
        by_cases h₀ : z = a
        · subst z
          exact (HasLocalDeriv.const _ _).congr he
        refine (h z hz (fun e => (Set.mem_insert_iff.mp e).elim h₀ hnt)).congr ?_
        filter_upwards [eventually_ne_nhds h₀] with w hw
        exact ite_eq_right hw
      simpa [G,hx₀,hy₀] using ih hg hx₁ hy₁
    exact ih (fun z hz hn => h z hz fun e =>
      (Set.mem_insert_iff.mp e).elim (fun he => hu (he ▸ hz)) hn) hx₁ hy₁

end Quench.Potts.Contour
end
