module

public import Quench.Network.SectorHeat
public import Quench.Network.Components

/-!
# A simple lowest vector with strictly positive Fourier coordinates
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

open NormedSpace

/-- The energy in this definition is measured in the original
Hamiltonian. Its Fourier generator has eigenvalue shift minus energy. -/
structure Lowest (P : Network J E) (s : R) where
  energy : ℝ
  v : Sector J s → ℝ
  pos : ∀ i, 0 < v i
  eigen : block P s *ᵥ v = (P.shift - energy) • v
  simple : ∀ w : Sector J s → ℝ, block P s *ᵥ w = (P.shift - energy) • w →
    ∃ c : ℝ, w = c • v

theorem lowest_exists [Nonempty J] (hc : P.Connected) (s : R) : Nonempty (Lowest P s) := by
  let : Nonempty (Sector J s) := inhabited _
  let M := exp ((1:ℝ) • block P s)
  have hM : ∀ i j, 0 < M i j := fun i j => block_positive hc i j _ one_pos
  obtain ⟨v,b,hv,_,he⟩ := Perron.exists_positive hM
  have hm : Commute M (block P s) := ((Commute.refl _).smul_left (1:ℝ)).exp_left
  obtain ⟨a,ha⟩ := Perron.commute hM hv he hm
  refine ⟨⟨P.shift-a,v,hv,?_,?_⟩⟩
  · rw [sub_sub_cancel]
    exact ha
  intro w hw
  rw [sub_sub_cancel] at hw
  exact Perron.simple hM hv (Heat.exp_eigen ha 1) (Heat.exp_eigen hw 1)

namespace Lowest

variable (F : Lowest P s) {e : ℝ} {v : Sector J s → ℂ}

theorem minimum (hv : v ≠ 0)
    (h : (block P s).map Complex.ofReal *ᵥ v = (↑(P.shift-e) : ℂ) • v) :
    F.energy ≤ e := by
  obtain ⟨x,hx,he⟩ := real_part hv h
  have ht := Perron.form_bound (block_nonneg P s) F.pos F.eigen
    (by rw [block_symm];exact F.eigen) x
  rw [he,dotProduct_smul,smul_eq_mul] at ht
  exact (sub_le_sub_iff_left _).mp ((mul_le_mul_iff_left₀ (Heat.norm_pos hx)).mp ht)

def vec (k : Sector J s) := (F.v k : ℂ)

theorem eigen_complex : (block P s).map Complex.ofReal *ᵥ F.vec =
    (↑(P.shift-F.energy):ℂ) • F.vec := complexify F.eigen

theorem unique (h : (block P s).map Complex.ofReal *ᵥ v = (↑(P.shift-F.energy):ℂ) • v) :
    ∃ c : ℂ, v = c • F.vec := simple_complex F.simple h

end Lowest

end Quench.FK.Network.Fourier
end
