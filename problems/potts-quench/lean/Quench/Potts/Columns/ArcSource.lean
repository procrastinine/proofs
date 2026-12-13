module

public import Quench.Potts.Columns.ArcLimit
public import Quench.Kubo.Brillouin

/-!
# Fixed spatial fields on both sides of the detector
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Spatial.Arcs

open Heat Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] {n m p l k : ℕ} {a b c β : ℝ}
local notation "X" => (Fin n → C)

open Kubo

def cutField {A : Type*} (g : ℤ → A) (n : ℕ) : Fin n → A := fun i => g (signedIndex i)

def rightField {A : Type*} (g : ℤ → A) (k : ℕ) : Fin (k+1) → A := fun i => g i.val

def leftField {A : Type*} (g : ℤ → A) (k : ℕ) : Fin k → A := fun i => g ((i.val:ℤ)-k)

def Supported {A : Type*} (z : A) (g : ℤ → A) (k : ℕ) :=
  ∀ x : ℤ, k < x.natAbs → g x = z

theorem pad_eq {A : Type*} {z : A} {g : ℤ → A} (h : Supported z g k) (l : ℕ) :
    cutField g ((k+1)+(l+k)) = pad z (rightField g k) (leftField g k) l := by
  funext i
  unfold pad
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    refine congrArg g ?_
    simp only [signedIndex,Fin.val_castAdd]
    split_ifs <;> omega
  | right i =>
    rw [Fin.append_right]
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      apply h
      simp only [signedIndex,Fin.val_natAdd,Fin.val_castAdd]
      split_ifs <;> omega
    | right i =>
      rw [Fin.append_right]
      refine congrArg g ?_
      simp only [signedIndex,Fin.val_natAdd]
      split_ifs <;> omega

variable [Nonempty C]

theorem finite_block (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (s : ℝ)
    {u g : ℤ → C → ℝ} (hu : Supported (fun _ => 1) u k)
    (hg : Supported (fun _ => 0) g k) :
    ∃ x, Tendsto (fun n => blockMean a b c s (cutField u n) (cutField g n)) atTop (𝓝 x) := by
  obtain ⟨x,hx⟩ := cauchy_map_iff_exists_tendsto.mp
    (local_cauchy ha hb hc s (rightField u k) (rightField g k) (leftField u k) (leftField g k))
  refine ⟨x,(tendsto_add_atTop_iff_nat (k+1+k)).mp ?_⟩
  refine hx.congr fun l => ?_
  rw [show l+(k+1+k) = (k+1)+(l+k) by omega,pad_eq hu,pad_eq hg]
  rfl

end Quench.Potts.Spatial.Arcs
end
