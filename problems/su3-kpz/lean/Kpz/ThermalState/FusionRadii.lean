import Kpz.ThermalState.FusionSlotLog

/-!
# Finite Laurent expansions in the pole radius
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


/-- An atom indexed by k represents two poles at ±ik/2. The zero atom
disappears as a rational function, but records the boundary source. -/
abbrev Atoms := ℤ →₀ ℂ

def atom (k : ℤ) : Atoms := Finsupp.single k 1

def read (z : ℂ) : Atoms →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ (fun k => pairPhase ((k:ℝ)/2) z)

/-- Multiplication of a Laurent polynomial by t+t⁻¹. -/
def Z : Atoms →ₗ[ℂ] Atoms :=
  Finsupp.lmapDomain ℂ ℂ (Equiv.addRight (1:ℤ)) +
  Finsupp.lmapDomain ℂ ℂ (Equiv.addRight (-1:ℤ))

lemma Z_apply (x : Atoms) (k : ℤ) : Z x k = x (k-1) + x (k+1) := by
  simp only [Z, LinearMap.add_apply,Finsupp.add_apply,Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_equiv_apply]
  change x (k-1) + x (k- -1) = _
  rw [sub_neg_eq_add]

lemma Z_single (k : ℤ) (c : ℂ) :
    Z (Finsupp.single k c) = Finsupp.single (k+1) c + Finsupp.single (k-1) c := by
  simp only [Z,LinearMap.add_apply,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
  rfl

lemma read_apply (x : Atoms) (z : ℂ) :
    read z x = ∑ k ∈ x.support, x k * pairPhase ((k:ℝ)/2) z := rfl

lemma read_atom (z : ℂ) (k : ℤ) : read z (atom k) = pairPhase ((k:ℝ)/2) z := by
  rw [read,atom,Finsupp.linearCombination_single,one_smul]

lemma read_origin (z : ℂ) : read z (atom 0) = 0 := by
  simp [read_atom,pairPhase]

lemma shift_phase (z : ℂ) (k : ℤ) :
    pairPhase ((k:ℝ)/2) (z+tip) + pairPhase ((k:ℝ)/2) (z-tip) =
      pairPhase (((k+1:ℤ):ℝ)/2) z + pairPhase (((k-1:ℤ):ℝ)/2) z := by
  unfold pairPhase phaseDerivative tip
  push_cast
  ring_nf

lemma read_Z (z : ℂ) (x : Atoms) :
    read z (Z x) = read (z+tip) x + read (z-tip) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add];ring
  | single k c =>
    rw [Z_single,map_add]
    simp only [read,Finsupp.linearCombination_single,smul_eq_mul,← mul_add,shift_phase]

def Supported (x : Atoms) (j : ℤ) := ∀ k, k < j → x k = 0

namespace Supported

variable {j : ℤ} {x y : Atoms}

lemma mono (h : Supported x j) {k : ℤ} (hk : k ≤ j) : Supported x k :=
  fun _ hr => h _ (hr.trans_le hk)

lemma add (h : Supported x j) (h' : Supported y j) : Supported (x+y) j :=
  fun k hk => by rw [Finsupp.add_apply,h _ hk,h' _ hk,add_zero]

lemma sub (h : Supported x j) (h' : Supported y j) : Supported (x-y) j :=
  fun k hk => by rw [Finsupp.sub_apply,h _ hk,h' _ hk,sub_zero]

lemma smul (h : Supported x j) (c : ℂ) : Supported (c • x) j :=
  fun k hk => by rw [Finsupp.smul_apply,h _ hk,smul_zero]

lemma atom {k : ℤ} (h : j ≤ k) : Supported (Fusion.atom k) j :=
  fun r hr => by simp [Fusion.atom,(hr.trans_le h).ne']

lemma zero (j : ℤ) : Supported 0 j := fun _ _ => rfl

lemma sum {ι : Type} {s : Finset ι} {f : ι → Atoms}
    (h : ∀ i ∈ s, Supported (f i) j) : Supported (∑ i ∈ s, f i) j := by
  intro k hk
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i hi => h i hi k hk

lemma shift (h : Supported x j) : Supported (Z x) (j-1) :=
  fun k hk => by rw [Z_apply,h (k-1) (by omega),h (k+1) (by omega),add_zero]

end Supported

end Kpz.ThermalState.Fusion
