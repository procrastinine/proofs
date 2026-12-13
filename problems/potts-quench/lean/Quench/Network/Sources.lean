module

public import Quench.Network.Divergence

/-!
# The energy cost of a prescribed source on a finite network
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


variable [Fintype E] [DecidableEq E] (P : Network J E)
local notation "Y" => E → R

variable {P} {k : J → ZMod Q}

theorem Lowest.edge (F : Lowest P (total k)) :
    edgeGenerator P k *ᵥ (F.v ∘ source P k) =
      (P.shift-F.energy) • (F.v ∘ source P k) := by
  funext b
  rw [edge_action,F.eigen]
  rfl

def realLevels {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) : Set ℝ :=
  {e | ∃ v : ι → ℂ, v ≠ 0 ∧ M.map Complex.ofReal *ᵥ v = (e:ℂ) • v}

theorem Lowest.edge_minimum (F : Lowest P (total k)) :
    IsLeast (realLevels (edgeHamiltonian P k)) F.energy := by
  let u := F.v ∘ source P k
  have hp (b) : 0 < u b := F.pos _
  have he : edgeGenerator P k *ᵥ u = (P.shift-F.energy) • u := F.edge
  constructor
  · have h : edgeHamiltonian P k *ᵥ u = F.energy • u := by
      rw [edgeHamiltonian,sub_mulVec,smul_mulVec,one_mulVec,he,sub_smul,sub_sub_cancel]
    refine ⟨fun b => (u b:ℂ),?_,complexify h⟩
    intro h
    exact (hp 0).ne' (congrArg Complex.re (congrFun h 0))
  rintro e ⟨v,hv,h⟩
  obtain ⟨x,hx,h⟩ := real_part hv h
  rw [edgeHamiltonian,sub_mulVec,smul_mulVec,one_mulVec] at h
  have he' : edgeGenerator P k *ᵥ x = (P.shift-e) • x := by
    rw [sub_smul,← h,sub_sub_cancel]
  have hf := Perron.form_bound (edge_nonneg P k) hp he
    (by rw [edge_symm];exact he) x
  rw [he',dotProduct_smul,smul_eq_mul] at hf
  exact (sub_le_sub_iff_left _).mp ((mul_le_mul_iff_left₀ (Heat.norm_pos hx)).mp hf)

variable [Nonempty J]

/-- Any sources with nonzero total cost the *first gap*, independently
of their number, relative positions and values. Zero total costs nothing. -/
theorem source_energy (hc : P.Connected) (hp : ∀ j, 0 < P.field j)
    (hq : 2 ≤ Q) :
    ∃ a b : ℝ, IsLeast {e | isLevel P R e} a ∧
      IsLeast {e | a < e ∧ isLevel P R e} b ∧
      ∀ k : X, IsLeast (realLevels (edgeHamiltonian P k)) (if total k = 0 then a else b) := by
  let : Fact (1 < Q) := ⟨hq⟩
  have hq' : 2 ≤ q R := by rw [q,ZMod.card]; exact_mod_cast hq
  obtain ⟨G⟩ := P.ground_exists (C := R) hp
  obtain ⟨L⟩ := G.first_exists hp hq' (spin_center (one_ne_zero (α := R))) (spin_ne _)
  refine ⟨G.energy,L.level,ground_least G,first_least G L,fun k => ?_⟩
  obtain ⟨F⟩ := lowest_exists hc (total k)
  suffices F.energy = (if total k = 0 then G.energy else L.level) by
    rw [← this]
    exact F.edge_minimum
  split_ifs with h
  · generalize total k = s at F h
    subst s
    exact F.vacuum G
  · exact F.level G hc hp hq' h L

end Quench.FK.Network.Fourier
end
