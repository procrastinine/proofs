module

public import Quench.FK.Gap

/-!
# Positive ground vectors and colour symmetry
-/

@[expose] public section
noncomputable section

open Finset

namespace Quench.FK.Network

open scoped Classical
open Potts Matrix Filter Topology

variable {J E C : Type*} [Fintype J] [DecidableEq J] [Fintype E] [Fintype C] [DecidableEq C]
    {P : Network J E} {σ : C → ℝ}

theorem raw_colour (P : Network J E) (u : Equiv.Perm C) (b a : J → C) :
    P.raw C (u ∘ b) (u ∘ a) = P.raw C b a := by
  have hh : u ∘ b = u ∘ a ↔ b = a :=
    ⟨fun h => funext fun i => u.injective (congrFun h i),congrArg (u ∘ ·)⟩
  simp only [raw_apply,Potts.recolour,Function.comp_apply,δ,hh,u.injective.eq_iff]

theorem H_colour (P : Network J E) (u : Equiv.Perm C) (b a : J → C) :
    P.H C (u ∘ b) (u ∘ a) = P.H C b a := by
  have hh : u ∘ b = u ∘ a ↔ b = a :=
    ⟨fun h => funext fun i => u.injective (congrFun h i),congrArg (u ∘ ·)⟩
  have h := P.raw_colour u b a
  simp only [raw_eq,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,hh,sub_right_inj] at h
  exact h

theorem permuted {X : Type*} [Fintype X] {A : Matrix X X ℝ}
    (τ : Equiv.Perm X) (hi : ∀ i j, A (τ i) (τ j) = A i j)
    {v : X → ℝ} {a : ℝ} (h : A *ᵥ v = a • v) :
    A *ᵥ (v ∘ τ) = a • (v ∘ τ) := by
  funext i
  have he := congrFun h (τ i)
  rw [mulVec,dotProduct,← Equiv.sum_comp τ] at he
  simp only [hi] at he
  exact he

namespace Ground

variable [Nonempty C] (Ω : Ground P C)

theorem simple (hp : ∀ j, 0 < P.field j) {y : (J → C) → ℝ}
    (he : P.H C *ᵥ y = Ω.energy • y) : ∃ c : ℝ, y = c • Ω.x := by
  have hy : P.heat C Ω.energy 1 *ᵥ y = (1:ℝ) • y := by
    rw [heat,Heat.eigen_exp he,sub_self,mul_zero,Real.exp_zero]
  exact Perron.simple (P.heat_positive hp Ω.energy one_pos) Ω.pos
    ((Ω.stationary 1).trans (one_smul ℝ Ω.x).symm) hy

theorem symmetric (hp : ∀ j, 0 < P.field j) (τ : Equiv.Perm (J → C))
    (hi : ∀ a b, P.H C (τ a) (τ b) = P.H C a b) :
    Ω.x ∘ τ = Ω.x := by
  obtain ⟨a,ha⟩ := Ω.simple hp (permuted τ hi Ω.eigen)
  have h : ∑ b, Ω.x (τ b) = ∑ b, Ω.x b := Equiv.sum_comp τ Ω.x
  change ∑ b, (Ω.x ∘ τ) b = _ at h
  rw [ha] at h
  simp only [Pi.smul_apply,smul_eq_mul,← mul_sum] at h
  have hn : 0 < ∑ b, Ω.x b := sum_pos (fun i _ => Ω.pos i) univ_nonempty
  have he : a = 1 := mul_right_cancel₀ hn.ne' (h.trans (one_mul _).symm)
  rw [ha,he,one_smul]

theorem colours (hp : ∀ j, 0 < P.field j) (u : Equiv.Perm C) (b : J → C) :
    Ω.x (u ∘ b) = Ω.x b :=
  congrFun (Ω.symmetric hp ((Equiv.refl J).arrowCongr u) (P.H_colour u)) b

omit [Nonempty C] in
theorem centered [AddCommGroup C] (hp : ∀ j, 0 < P.field j) (hσ : ∑ c, σ c = 0) :
    magnetization σ ⬝ᵥ Ω.x = 0 := by
  have h (b : C) : magnetization σ ⬝ᵥ Ω.x =
      ∑ a : J → C, (∑ i, σ (a i + b)) * Ω.x a := by
    let τ := (Equiv.refl J).arrowCongr (Equiv.addRight b)
    rw [dotProduct,← Equiv.sum_comp τ]
    refine sum_congr rfl fun a _ => ?_
    rw [show Ω.x (τ a) = Ω.x a from Ω.colours hp (Equiv.addRight b) a]
    rfl
  have hs := sum_congr (s₁ := univ) rfl fun b _ => h b
  rw [sum_const,card_univ,nsmul_eq_mul,sum_comm] at hs
  have hh (a : J → C) : ∑ b, (∑ i, σ (a i+b)) * Ω.x a = 0 := by
    rw [← sum_mul,sum_comm]
    have he (i : J) : ∑ b, σ (a i+b) = 0 := (Equiv.sum_comp (Equiv.addLeft (a i)) σ).trans hσ
    simp only [he,sum_const_zero,zero_mul]
  simp only [hh,sum_const_zero] at hs
  exact (mul_eq_zero.mp hs).resolve_left (by positivity)

end Ground

end Quench.FK.Network
end
