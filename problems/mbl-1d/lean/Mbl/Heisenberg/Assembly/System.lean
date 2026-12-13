module

public import Mbl.Heisenberg.Assembly.Problem

/-!
# Data for the initial changes of basis

A system contains the reductions for all candidate cuts and the spectral
solutions for every adjacent pair. For a fixed choice of cuts we obtain
one diagonal energy term per core and one remaining error per cut. The
middle field of a cut is included with the core to its left.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Windows

open Matrix Finset Mbl.Memory
open scoped Matrix.Norms.L2Operator

variable {b : Grid} (w : Windows b) {r : ℕ} {u : ℝ} {mesh : Mesh u r}

abbrev Choice := ℤ → Fin w.t

abbrev Solutions (u : ℝ) (hu : 2^20 ≤ u) (hB : (2:ℝ)^(6*b.B) ≤ u)
    (red : ∀ k j, (w.cut k j).Reduction u) (mesh : Mesh u r) :=
  ∀ (k : ℤ) (hk : k ∈ b.cells) (i j : Fin w.t) (z : Config (w.controls k i j)),
    CoreSolution (w.problem u hu hB red k hk i j z) mesh

structure Inputs (u : ℝ) where
  hu : 2^20 ≤ u
  hB : (2:ℝ)^(6*b.B) ≤ u
  red : ∀ k j, (w.cut k j).Reduction u

def System (u : ℝ) (mesh : Mesh u r) :=
  Σ d : w.Inputs u, w.Solutions u d.hu d.hB d.red mesh

namespace System

variable {w} (D : w.System u mesh)

def inputs : w.Inputs u := (show Σ d : w.Inputs u, w.Solutions u d.hu d.hB d.red mesh from D).1
include D
theorem hu : 2^20 ≤ u := D.inputs.hu
theorem hB : (2:ℝ)^(6*b.B) ≤ u := D.inputs.hB
omit D
def red : ∀ k j, (w.cut k j).Reduction u := D.inputs.red
def sol : w.Solutions u D.hu D.hB D.red mesh :=
  (show Σ d : w.Inputs u, w.Solutions u d.hu d.hB d.red mesh from D).2

end System

theorem exists_system (hr : 1 ≤ r) (hu : 2^20 ≤ u) (hB : (2:ℝ)^(6*b.B) ≤ u)
    (hpow : (corePower r : ℝ) ≤ u) (mesh : Mesh u r) (hc : CleanReduction) (he : CoreEstimate) :
    Nonempty (w.System u mesh) := by
  have hcut (k : ℤ) (j : Fin w.t) : Nonempty ((w.cut k j).Reduction u) := by
    refine hc u _ hu w.mpos ?_
    have hb := w.size_lower
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show 3*(w.cut k j).m+2 ≤ 6*b.B by rw [cut_width]; omega)).trans hB
  let red := fun k j => (hcut k j).some
  refine ⟨⟨⟨hu,hB,red⟩,fun k hk i j z => ?_⟩⟩
  exact (he u r hu hr hpow _ _ _ (w.fields_pow k hk i j hB)
    (w.problem u hu hB red k hk i j z) mesh).some

def middle (k : ℤ) (j : Fin w.t) := if k < b.n then (w.cut k j).mid else ∅

lemma middle_controls (k : ℤ) (i j : Fin w.t) :
    w.middle k j ⊆ w.controls k i j := subset_union_right

lemma controls_volume (k : ℤ) (hk : k ∈ b.cells) (i j : Fin w.t) :
    w.controls k i j ⊆ b.volume :=
  (w.controls_fields k i j).trans (w.fields_volume k hk i j)

lemma middle_volume (k : ℤ) (hk : k ∈ b.cells) (j : Fin w.t) :
    w.middle k j ⊆ b.volume :=
  (w.middle_controls k j j).trans (w.controls_volume k hk j j)

lemma cut_volume (k : ℤ) (hk : k ∈ b.cells) (j : Fin w.t) : (w.cut k j).strip ⊆ b.volume :=
  (w.cut_strip k hk j).trans (fun _ hz => (b.mem_span.mp hz).1)

def middleEnergy (k : ℤ) (hk : k ∈ b.cells) (j : Fin w.t)
    (ω : Sample) (s : Config b.volume) : ℝ :=
  energy (w.middle k j) 1 ω (restrictConfig (w.middle_volume k hk j) s)

namespace System

variable {w} (D : w.System u mesh)

def good (σ : w.Choice) (k : ℤ) (ω : Sample) : Prop :=
  ∀ hk : k ∈ b.cells, ω ∈ w.active u k (σ (k-1)) (σ k) ∧
    ∀ z, ω ∉ (D.sol k hk (σ (k-1)) (σ k) z).fault

def coreEnergy (k : ℤ) (hk : k ∈ b.cells) (i j : Fin w.t) (ω : Sample)
    (s : Config b.volume) : ℝ :=
  (D.sol k hk i j (restrictConfig (w.controls_volume k hk i j) s)).E ω
    (restrictConfig (w.core_volume k hk i j) s)

def E (σ : w.Choice) (k : ℤ) (ω : Sample) (s : Config b.volume) : ℝ :=
  if hk : k ∈ b.cells then
    D.coreEnergy k hk (σ (k-1)) (σ k) ω s + w.middleEnergy k hk (σ k) ω s
  else 0

def localGate (k : ℤ) (hk : k ∈ b.cells) (i j : Fin w.t) (ω : Sample) : Op b.volume :=
  controlled (w.disjoint k i j) (w.support_volume k hk i j) (fun z => (D.sol k hk i j z).U ω)

def gate (σ : w.Choice) (k : ℤ) (ω : Sample) : Op b.volume :=
  if hk : k ∈ b.cells then D.localGate k hk (σ (k-1)) (σ k) ω else 1

def remainder (σ : w.Choice) (k : ℤ) (ω : Sample) : Op b.volume :=
  if hk : k ∈ b.cells ∧ k < b.n then
    embed (w.cut_volume k hk.1 (σ k)) ((D.red k (σ k)).F.op ω)
  else 0

def P (σ : w.Choice) (k : ℤ) (ω : Sample) : Op b.volume :=
  coords (D.gate σ k ω * D.gate σ (k+1) ω) (D.remainder σ k ω)

def diagonal (σ : w.Choice) (ω : Sample) (s : Config b.volume) : ℝ :=
  ∑ k ∈ b.cells, D.E σ k ω s

def gap (σ : w.Choice) (ω : Sample) (s t : Config b.volume) : ℝ :=
  D.diagonal σ ω s - D.diagonal σ ω t

/-- Logarithmic regularity and error exponents. -/
def K (_D : w.System u mesh) : ℝ := (↑(1000*corePower r) : ℝ) * Real.log u

def Q (_D : w.System u mesh) : ℝ := (w.m : ℝ)*Real.log u

end System
end Mbl.Heisenberg.Rotation.Windows
