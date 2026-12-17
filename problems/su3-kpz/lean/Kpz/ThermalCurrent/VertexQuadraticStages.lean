import Kpz.ThermalCurrent.VertexQuadraticTop

/-!
# Consecutive Cartan projections from the adjoint representation

A level consists of an irreducible representation and a specified
highest column. Restriction to the Cartan subspace supplies the next
level with both an isometry and its exact action on the highest
column. This fixes the phases simultaneously along the chain.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Filter Kpz.ThermalVertex Kpz.ThermalRegister

variable {I I₀ L J : Type} [Fintype I] [Fintype I₀] [Fintype L] [Fintype J]
    {m s t : ℕ} {ω ρ : L → ℝ} {ν : Fin (m+1) → L → ℝ}
    {Γ : LongRoots I L} {Γ₀ : LongRoots I₀ L}
    {U : RootBasis V L J} {W : Rep G (Fin n)} {R : RootBasis W L J}

open Branching
open scoped ComplexOrder

namespace ShortRoot

variable {η ξ μ : L → ℝ} {X Y : One d}
    {x : Matrix (Fin d) Unit ℂ} {z w : Matrix Unit (Fin d) ℂ}


variable {E F : One d} {u : L → ℝ} {i j k p : J} {y : Matrix (Fin d) Unit ℂ}


variable {θ ν τ : L → ℝ} {h : ℝ} {r m' : ℕ}

open Reduction
open Kpz.ThermalRegister.Casimir
open PairSpectrum

variable {b : Matrix (Fin n) Unit ℂ} {a₀ : L → ℝ}


structure Stage (G : LieAlg N) where
  n : ℕ
  nz : NeZero n
  A : Rep G (Fin n)
  v : Matrix (Fin n) Unit ℂ
  ne : v ≠ 0

attribute [instance] Stage.nz

namespace Stage

def trivial (G : LieAlg N) : Rep G (Fin 1) where
  T _ := 0
  herm _ := by simp
  comm _ _ := by simp
  irred M _ := by
    refine ⟨M 0 0, ?_⟩
    ext i j
    fin_cases i
    fin_cases j
    simp
  cT := 0
  trace_orth _ _ := by simp [ntr]

def first (G : LieAlg N) : Stage G where
  n := 1
  nz := inferInstance
  A := trivial G
  v := Matrix.of fun _ _ => 1
  ne hn := one_ne_zero (congrArg (fun x => x 0 ()) hn : (1:ℂ) = 0)

def HasTop (U : RootBasis V L J) (hv : V.cT ≠ 0) (θ : L → ℝ) (j : ℕ)
    (Z : Stage G) : Prop :=
  (onRep U hv Z.A).HighestColumn ((j:ℝ) • θ) Z.v

theorem first_top (U : RootBasis V L J) (hv : V.cT ≠ 0) (θ : L → ℝ) :
    HasTop U hv θ 0 (first G) := by
  constructor
  · exact (first G).ne
  · intro i
    change (first G).A.lc (eVec U i) * (first G).v = 0
    simp [(first G).A.lc_apply,show (first G).A.T = fun _ => 0 from rfl]
  intro i
  change (first G).A.lc (hVec U i) * (first G).v = _
  simp [(first G).A.lc_apply,show (first G).A.T = fun _ => 0 from rfl]

structure Link (B : Rep G (Fin N)) (t : Matrix (Fin N) Unit ℂ) (Z Z' : Stage G) where
  E : Matrix (Fin N × Fin Z.n) (Fin Z'.n) ℂ
  iso : Eᴴ * E = 1
  intertwines : ∀ i, Z'.A.T i * Eᴴ = Eᴴ * generators B Z.A i
  sends : E * Z'.v = tensorColumn t Z.v

variable {hv : V.cT ≠ 0} {B : Rep G (Fin N)} {t : Matrix (Fin N) Unit ℂ}
    {Z : Stage G}

theorem next [NeZero N] [Nonempty J] (H : RootFrame U ρ)
    (ht : (onRep U hv B).HighestColumn θ t) (hg : θ ≠ 0)
    (hz : HasTop U hv θ s Z) :
    ∃ Z' : Stage G, HasTop U hv θ (s+1) Z' ∧ Nonempty (Link B t Z Z') := by
  have ha := onRep_matches U hv B
  have hz' := onRep_matches U hv Z.A
  have hu := ha.frame H (nontrivial ht hg)
  have hr := hz'.frame H
  obtain ⟨P,hP,hs⟩ := cartan_block hu hr (ha.common hz' hv) ht hz
  obtain ⟨m,hm,E,he,hp⟩ := projection_isometry hP.herm hP.idem hP.nonzero
  obtain ⟨A,hA⟩ := block_rep hP he hp (generators_herm B Z.A) (tensor_brackets B Z.A)
  let u := tensorColumn t Z.v
  let w := Eᴴ * u
  have hu' : E * w = u := by rw [show w = Eᴴ*u from rfl,← Matrix.mul_assoc,hp]; exact hs
  have hn : w ≠ 0 := by
    intro hw
    exact tensorColumn_ne ht.nonzero Z.ne (hu'.symm.trans (by rw [hw,Matrix.mul_zero]))
  refine ⟨⟨m,hm,A,w,hn⟩,⟨hn,fun i => ?_,fun a => ?_⟩,⟨⟨E,he,hA,hu'⟩⟩⟩
  · change A.lc (eVec U i) * (Eᴴ * tensorColumn t Z.v) = 0
    rw [← Matrix.mul_assoc,restrict_lc hA,tensor_lc,matching_eVec hv ha,
      matching_eVec hv hz',Matrix.mul_assoc,joint_column,ht.raised,hz.raised]
    have h0 : tensorColumn (0 : Matrix (Fin N) Unit ℂ) Z.v +
        tensorColumn t (0 : Matrix (Fin Z.n) Unit ℂ) = 0 := by
      ext
      simp [tensorColumn]
    rw [h0,Matrix.mul_zero]
  change A.lc (hVec U a) * (Eᴴ * tensorColumn t Z.v) =
    (((((s+1:ℕ):ℝ) • θ) a):ℂ) • (Eᴴ * tensorColumn t Z.v)
  rw [← Matrix.mul_assoc,restrict_lc hA,tensor_lc,matching_hVec hv ha,
    matching_hVec hv hz',Matrix.mul_assoc,joint_column,ht.cartan,hz.cartan,← Matrix.mul_smul]
  congr 1
  ext
  simp [tensorColumn]
  ring

theorem tower [NeZero N] [Nonempty J] (H : RootFrame U ρ)
    (ht : (onRep U hv B).HighestColumn θ t) (hg : θ ≠ 0) :
    ∃ Z : ℕ → Stage G, Z 0 = first G ∧ (∀ j, HasTop U hv θ j (Z j)) ∧
      ∀ j, Nonempty (Link B t (Z j) (Z (j+1))) := by
  let M := fun j => {P : Stage G // HasTop U hv θ j P}
  have h (j : ℕ) (z : M j) : ∃ z' : M (j+1), Nonempty (Link B t z.val z'.val) := by
    obtain ⟨w,hw,he⟩ := next H ht hg z.property
    exact ⟨⟨w,hw⟩,he⟩
  choose f hf using h
  let seq : ∀ j, M j := Nat.rec ⟨first G,first_top U hv θ⟩ f
  exact ⟨fun j => (seq j).val,rfl,fun j => (seq j).property,fun j => hf j (seq j)⟩

end Stage
end ShortRoot
end Kpz.ThermalCurrent
