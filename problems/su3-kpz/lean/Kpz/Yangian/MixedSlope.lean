import Kpz.Yangian.MixedSeparation

/-!
# Opposite slopes of an invariant variation

An affine function of the physical parameter cannot have a nonzero
slope supported on both independent registers if it is invariant and
has trace zero. The top two coefficients of the unitarity identity
then fix the entire variation of the adjoint.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.Yangian.Mixed

variable {α β γ : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
  {I J : Type}

open Kpz.Profile.Cut

def Monic (A : ℝ → Mat α) : Prop :=
  ∃ P, ∀ x : ℝ, A x = A 0 + (x:ℂ) • P + (x:ℂ)^2 • 1

def Affine (C : ℝ → Mat α) : Prop :=
  ∀ x : ℝ, C x = C 0 + (x:ℂ) • (C 1 - C 0)

lemma Monic.map {A : ℝ → Mat α} (h : Monic A) (F : Mat α →ₐ[ℂ] Mat β) :
    Monic (fun t => F (A t)) := by
  obtain ⟨P,hP⟩ := h
  refine ⟨F P,fun x => ?_⟩
  dsimp only
  rw [hP x,map_add,map_add,map_smul,map_smul,map_one]

omit [Fintype α] in
lemma Monic.star {A : ℝ → Mat α} (h : Monic A) : Monic (fun t => (A t)ᴴ) := by
  obtain ⟨P,hP⟩ := h
  refine ⟨Pᴴ,fun x => ?_⟩
  dsimp only
  rw [hP x,conjTranspose_add,conjTranspose_add,conjTranspose_smul,conjTranspose_smul,
    conjTranspose_one,star_pow,Complex.star_def,Complex.conj_ofReal]

lemma Monic.ad {A : ℝ → Mat α} (h : Monic A) (X : Mat α) :
    Affine (fun t => adM X (A t)) := by
  obtain ⟨P,hP⟩ := h
  intro x
  dsimp only
  rw [hP x,hP 1]
  simp only [map_add,map_smul,ad_apply X 1,one_mul,mul_one,sub_self,smul_zero,add_zero,
    Complex.ofReal_one,one_smul,add_sub_cancel_left]

omit [Fintype α] [DecidableEq α] in
lemma Affine.sub {A B : ℝ → Mat α} (h : Affine A) (g : Affine B) :
    Affine (fun t => A t - B t) := by
  intro x
  dsimp only
  rw [h x,g x]
  module

omit [Fintype α] [DecidableEq α] in
lemma Affine.constant {A : ℝ → Mat α} (h : Affine A) (h0 : A 1 - A 0 = 0) :
    ∀ t, A t = A 0 := by
  intro t
  rw [h t,h0,smul_zero,add_zero]

lemma adjoint_constant {A H : ℝ → Mat α} (h : Monic A) (hh : Affine H)
    (Z : Mat α) (he : ∀ t, H t * A t + (A t)ᴴ * Z = 0) :
    ∀ t, H t = -Z := by
  obtain ⟨P,hP⟩ := h
  let Y := H 1 - H 0
  have e (x : ℝ) :
      (H 0 * A 0 + (A 0)ᴴ * Z) + (x:ℂ) • (Y * A 0 + H 0 * P + Pᴴ * Z) +
      (x:ℂ)^2 • (H 0 + Y * P + Z) + (x:ℂ)^3 • Y = 0 := by
    have hx := he x
    rw [hh x,hP x,conjTranspose_add,conjTranspose_add,conjTranspose_smul,
      conjTranspose_smul,conjTranspose_one,star_pow,Complex.star_def,Complex.conj_ofReal] at hx
    change (H 0 + (x:ℂ) • Y) * _ + _ = 0 at hx
    simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,mul_one,one_mul] at hx
    linear_combination (norm := module) hx
  have e₀ := e 0
  have e₁ := e 1
  have e₂ := e 2
  have e₃ := e (-1)
  push_cast at e₀ e₁ e₂ e₃
  have hy : Y = 0 := by
    linear_combination (norm := module) (1/6:ℂ) • (e₂ - 3 • e₁ + 3 • e₀ - e₃)
  have hz : H 0 = -Z := by
    simp only [hy,zero_mul] at e₀ e₁ e₃
    linear_combination (norm := module) (1/2:ℂ) • (e₁ + e₃ - 2 • e₀)
  exact fun t => (hh.constant hy t).trans hz

lemma left_injective [Nonempty β] : Function.Injective (left α β γ) := by
  intro A B h
  apply ext_entry
  intro i j
  have e := congrArg (fun X => trR (entry i j X)) h
  simpa only [left,entry_extend,auxHom_apply,trR_kron_one] using e

lemma right_injective [Nonempty α] : Function.Injective (right α β γ) := by
  intro A B h
  apply ext_entry
  intro i j
  have e := congrArg (fun X => entry i j X) h
  exact kron_left_injective (ι:=α) e

lemma shared [Nonempty β] (A : PairM α γ) (B : PairM β γ)
    (h : left α β γ A = right α β γ B) :
    ∃ Z : Mat γ, left α β γ A = lastOnly α β γ Z := by
  let Z : Mat γ := Matrix.of fun i j => ntr (entry i j B)
  refine ⟨Z,ext_entry fun i j => ?_⟩
  have e := congrArg (fun X => trR (entry i j X)) h
  simp only [left,right,entry_extend,auxHom_apply,siteHom_apply,trR_kron,ntr_one,one_smul] at e
  rw [entry_extend,entry_site,e,map_smul,map_one]
  rfl

lemma shared_zero [Nonempty α] [Nonempty β] [Nonempty γ] {N : ℕ} {G : LieAlg N}
    (V : Rep G γ) (T : Fin N → PairM α β) {A : PairM α γ} {B : PairM β γ}
    (h : left α β γ A = right α β γ B)
    (ht : trace (left α β γ A) = 0)
    (hc : ∀ a, Commute (left α β γ A) (pair (T a) (V.T a))) :
    left α β γ A = 0 := by
  obtain ⟨Z,he⟩ := shared A B h
  apply center _ ht
  obtain ⟨z,hz⟩ := V.irred Z (by
    intro a
    have e := ad_eq_zero (hc a).eq
    rw [he,right_pair] at e
    exact sub_eq_zero.mp (kron_left_injective (ι:=α × β)
      (e.trans (map_zero (siteHom (α × β) γ)).symm)))
  exact ⟨z,by rw [he,hz,map_smul,map_one]⟩

end Kpz.Yangian.Mixed
