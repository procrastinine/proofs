import Kpz.ThermalCurrent.VertexRootMatching
import Kpz.ThermalCurrent.VertexRootTop
import Kpz.ThermalCurrent.VertexRootSectors

/-!
# Single-factor data for a cominuscule family

The physical input gives a highest column and its Levi branching
rule. Each auxiliary power supplies the analogous single-factor
data for itself and its dual. Their two lists of orthogonal roots
may differ. Neither representation needs any tensor decomposition
as input.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Filter Reduction Kpz.ThermalVertex Kpz.ThermalRegister

variable {I I₀ L J : Type} [Fintype L] [Fintype J]
    {m s t : ℕ} {ω ρ : L → ℝ} {ν : Fin (m+1) → L → ℝ}
    {Γ : LongRoots I L} {Γ₀ : LongRoots I₀ L}
    {U : RootBasis V L J} {W : Rep G (Fin n)} {R : RootBasis W L J}

structure SiteBase (U : RootBasis V L J) (ω ρ μ : L → ℝ)
    (Γ : LongRoots I L) (Γ₀ : LongRoots I₀ L) : Prop where
  frame : RootFrame U ρ
  highest : ∃ x, U.HighestColumn μ x
  minuscule : ∀ j, 0 ≤ ω ⬝ᵥ U.rootWeight j ∧ ω ⬝ᵥ U.rootWeight j ≤ 1
  pairing : ∀ i, ω ⬝ᵥ Γ.γ i = 1
  positive : ∀ i, 0 ≤ ρ ⬝ᵥ Γ.γ i
  dual_positive : ∀ i, 0 ≤ ρ ⬝ᵥ Γ₀.γ i

structure RootInput (U : RootBasis V L J) (ω ρ : L → ℝ) (ν : Fin (m+1) → L → ℝ)
    (Γ : LongRoots I L) (Γ₀ : LongRoots I₀ L) : Prop extends SiteBase U ω ρ (ν 0) Γ Γ₀ where
  labels : ∀ i, ω ⬝ᵥ (ν 0 - ν i) = (i.val : ℝ)
  simple : ∀ η, Module.finrank ℂ (U.leviHighest U.H U.E ω η) ≤ 1
  weights : ∀ η, 0 < Module.finrank ℂ (U.leviHighest U.H U.E ω η) → ∃ i, η = ν i

variable [Fintype I] [Fintype I₀]

structure AuxInput (U : RootBasis V L J) (R : RootBasis W L J) (s : ℕ)
    (ω : L → ℝ) (Γ : LongRoots I L) (Γ₀ : LongRoots I₀ L) : Prop where
  matching : Matching R V U.H U.E
  highest : ∃ x, R.HighestColumn ((s:ℝ) • ω) x
  simple : ∀ η, Module.finrank ℂ (R.leviHighest R.H R.E ω η) ≤ 1
  weights : ∀ η, 0 < Module.finrank ℂ (R.leviHighest R.H R.E ω η) →
    ∃ y : I → ℕ, (∀ i, y i ≤ s) ∧ η = (s:ℝ) • ω - Γ.lower (fun i => y i)
  dual_simple : ∀ η, Module.finrank ℂ (PowerPair.DualLevi R ω η) ≤ 1
  dual_weights : ∀ η, 0 < Module.finrank ℂ (PowerPair.DualLevi R ω η) →
    ∃ y : I₀ → ℕ, (∀ i, y i ≤ s) ∧ η = Γ₀.lower (fun i => y i) - (s:ℝ) • ω

namespace SiteBase

variable {μ : L → ℝ} [Nonempty I] (h : SiteBase U ω ρ μ Γ Γ₀)
include h

omit [Fintype I] [Fintype I₀] in
lemma nonzero : ω ≠ 0 := by
  intro hz
  obtain ⟨i⟩ := ‹Nonempty I›
  have hi := h.pairing i
  rw [hz,zero_dotProduct] at hi
  exact zero_ne_one hi

omit [Fintype I] [Fintype I₀] in
theorem ray : DominantRay ω ρ := by
  constructor
  · obtain ⟨a,ha⟩ := Function.ne_iff.mp h.nonzero
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg (ω i))
      ⟨a,mem_univ _,mul_self_pos.mpr ha⟩
  have he : 0 ≤ (∑ j, U.rootWeight j) ⬝ᵥ ω := by
    rw [sum_dotProduct]
    exact sum_nonneg fun j _ => by rw [dotProduct_comm]; exact (h.minuscule j).1
  rw [h.frame.half,smul_dotProduct,smul_eq_mul] at he
  linarith

variable [Nonempty J] (g : AuxInput U R s ω Γ Γ₀) (hs : 1 ≤ s)
include g hs

theorem auxiliary : RootFrame R ρ := by
  obtain ⟨x,hx⟩ := g.highest
  exact g.matching.frame h.frame
    (Reduction.nontrivial hx (smul_ne_zero (by positivity) h.nonzero))

theorem same : R.rootWeight = U.rootWeight :=
  g.matching.same h.frame.positive.ne' (h.auxiliary g hs).faithful

theorem columns : PowerColumns W U.rootWeight ρ ((s:ℝ) • ω) := by
  obtain ⟨x,hx⟩ := g.highest
  exact ⟨R,x,h.same g hs,h.auxiliary g hs,hx⟩

variable [NeZero n]

theorem register : Nonempty (LaxData.Sectors W.T) := by
  obtain ⟨x,hx⟩ := g.highest
  exact Reduction.register (h.auxiliary g hs) hs hx g.dual_simple

theorem dual (Sec : LaxData.Sectors W.T) : Nonempty (PowerDual (A:=W) Sec s Γ₀ ρ) := by
  obtain ⟨x,hx⟩ := g.highest
  obtain ⟨wt,q⟩ := dual_highest (h.auxiliary g hs) Sec
  exact PowerPair.dual_of_levi (h.auxiliary g hs) hs hx q g.dual_simple g.dual_weights

theorem exchange {n' : ℕ} [NeZero n'] {W' : Rep G (Fin n')} {R' : RootBasis W' L J}
    (g' : AuxInput U R' t ω Γ Γ₀) (ht : s ≤ t) : AuxiliaryPair W W' := by
  have q := g.matching.common g'.matching h.frame.positive.ne'
  obtain ⟨F,inst,P,wt,D⟩ := q.product (h.auxiliary g hs)
  obtain ⟨x,hx⟩ := g.highest
  obtain ⟨y,hy⟩ := g'.highest
  obtain ⟨e⟩ := PowerPair.exchange_of_levi (h.auxiliary g hs) (h.auxiliary g' (hs.trans ht))
    ((h.same g hs).trans (h.same g' (hs.trans ht)).symm)
    hs ht hx hy D h.pairing h.positive g'.simple g.weights
  exact AuxiliaryPair.of_cominuscule e

end SiteBase

namespace RootInput

variable [Nonempty I] [Nonempty J] [NeZero n]
    (h : RootInput U ω ρ ν Γ Γ₀) (g : AuxInput U R s ω Γ Γ₀) (hs : 1 ≤ s)
include h g hs

theorem physical [NeZero d] :
    ∃ (F : Type) (_ : Fintype F) (P : PairSpectrum W V F) (root : F)
      (wt : F → L → ℝ), P.HighestSectors R U.H U.E wt ∧
      wt root = (s:ℝ) • ω + ν 0 ∧ Nonempty (PowerSite P root s ω ρ ν) := by
  obtain ⟨x,hx⟩ := g.highest
  obtain ⟨y,hy⟩ := h.highest
  obtain ⟨F,inst,P,r,wt,q,ht⟩ := g.matching.physical (h.auxiliary g hs) hx hy
  refine ⟨F,inst,P,r,wt,q,ht,PowerPair.site_of_levi (h.auxiliary g hs) hs (h.same g hs)
    hx q h.weights h.simple ht h.labels (fun j => ?_)⟩
  rw [abs_of_nonneg (h.minuscule j).1]
  exact (h.minuscule j).2

end RootInput
end Kpz.ThermalCurrent
