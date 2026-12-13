module

public import Quench.Network.Lines

/-!
# The first two distinct eigenvalues of the full finite matrix
-/

@[expose] public section
noncomputable section

open Finset

namespace Quench.FK.Network.Fourier

open scoped Classical
open Potts Matrix Filter Topology

variable {J E : Type*} {Q : ℕ} [NeZero Q] [Fintype J] [DecidableEq J]
local notation "R" => ZMod Q
local notation "X" => J → R

variable [Fintype E] {P : Network J E} {s : ZMod Q}

variable {e : ℝ} {v : (J → ZMod Q) → ℂ}


variable (Ω : Ground P (ZMod Q)) {σ : ZMod Q → ℝ}

def isLevel (P : Network J E) (C : Type*) [Fintype C] [DecidableEq C] (e : ℝ) :=
  ∃ v : (J → C) → ℂ, v ≠ 0 ∧ (P.H C).map Complex.ofReal *ᵥ v = (e:ℂ) • v

theorem ground_least : IsLeast {e | isLevel P R e} Ω.energy := by
  refine ⟨⟨vac Ω,?_,vac_eigen Ω⟩,?_⟩
  · intro hz
    have h := vac_zero Ω
    rw [hz,mulVec_zero] at h
    exact h rfl
  rintro e ⟨v,hv,he⟩
  exact Eigen.lower Ω he hv

theorem first_least (L : Ω.First σ) :
    IsLeast {e | Ω.energy < e ∧ isLevel P R e} L.level := by
  refine ⟨⟨L.excited,fun a => (L.vector a:ℂ),?_,complexify L.eigen⟩,?_⟩
  · intro hz
    exact vector_ne Ω L (funext fun i => congrArg Complex.re (congrFun hz i))
  rintro e ⟨he,v,hv,h⟩
  obtain ⟨x,hx,hh⟩ := real_part hv h
  exact L.minimal hx hh he

theorem separation (L : Ω.First σ) (hc : P.Connected) (hp : ∀ j, 0 < P.field j)
    (hq : 2 ≤ q R) (hσ : ∑ a, σ a = 0) (hσ₀ : σ ≠ 0)
    (hv : v ≠ 0) (he : Eigen P e v) (h : Ω.energy < e)
    (hi : ∀ a b, v (fun i => a i + b) = v a) :
    Real.exp (L.level-e) ≤ 1-Slab.reset P R := by
  obtain ⟨hr,hi'⟩ := complex_eigen_iff.mp he
  by_cases hz : (fun a => (v a).re) = 0
  · refine L.separation Ω hc hp hq hσ hσ₀ ?_ hi' h
      (fun a b => congrArg Complex.im (hi a b))
    exact fun hw => hv (funext fun a => Complex.ext (congrFun hz a) (congrFun hw a))
  exact L.separation Ω hc hp hq hσ hσ₀ hz hr h (fun a b => congrArg Complex.re (hi a b))

theorem full_matrix [Nonempty J] (hc : P.Connected) (hp : ∀ j, 0 < P.field j)
    (hq : 2 ≤ Q) :
    ∃ a b : ℝ, IsLeast {e | isLevel P R e} a ∧
      IsLeast {e | a < e ∧ isLevel P R e} b ∧
      Module.finrank ℂ (space P Q b) = Q - 1 ∧
      ∀ (e : ℝ) (v : X → ℂ), a < e → v ≠ 0 → Eigen P e v →
        (∀ x c, v (fun i => x i+c) = v x) → Real.exp (b-e) ≤ 1-Slab.reset P R := by
  let : Fact (1 < Q) := ⟨hq⟩
  have hq' : 2 ≤ q R := by rw [q,ZMod.card]; exact_mod_cast hq
  have hσ := spin_center (one_ne_zero (α := R))
  obtain ⟨G⟩ := P.ground_exists (C := R) hp
  obtain ⟨L⟩ := G.first_exists hp hq' hσ (spin_ne _)
  refine ⟨G.energy,L.level,ground_least G,first_least G L,
    multiplicity G L hc hp hq' hσ (spin_ne _),?_⟩
  exact fun _ _ h hv he => separation G L hc hp hq' hσ (spin_ne _) hv he h

end Quench.FK.Network.Fourier
end
