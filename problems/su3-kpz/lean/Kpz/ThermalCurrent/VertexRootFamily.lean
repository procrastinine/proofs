import Kpz.ThermalCurrent.VertexPowerBranch

/-!
# A cominuscule family from fixed root and Levi data

Start with a fixed physical representation and an auxiliary
highest weight sω. Only the Levi restrictions of single factors
need weight tables. For each product we use a decomposition into
highest sectors, without any assumption on its eigenvalue gaps,
multiplicities, coordinate positions, or dimension growth.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Filter Kpz.ThermalRegister Kpz.ThermalVertex

variable {S : Kpz.LaxFamily.Setting N d} {D : ℕ → ℕ} [∀ s, NeZero (D s)]
    {A₀ : ∀ s, Rep S.𝔤 (Fin (D s))}
    {X : ∀ s, 1 ≤ s → AbsorbingGraph S (A₀ s)}
    {L I J : Type} [Fintype L] [Fintype I] [Fintype J] {m : ℕ}
    {U : RootBasis S.V L J} {R : ∀ s, 1 ≤ s → RootBasis (A₀ s) L J}
    {ω ρ : L → ℝ} {ν : Fin (m+1) → L → ℝ} {Γ Γ' : LongRoots I L}

/-- The physical table is fixed. The permitted weights of a power
and its dual use possibly different orthogonal roots, related in standard examples by the longest Levi Weyl element. -/
structure RootFamily (X : ∀ s, 1 ≤ s → AbsorbingGraph S (A₀ s))
    (U : RootBasis S.V L J) (R : ∀ s, 1 ≤ s → RootBasis (A₀ s) L J)
    (ω ρ : L → ℝ) (ν : Fin (m+1) → L → ℝ) (Γ Γ' : LongRoots I L) : Prop where
  frame : RootFrame U ρ
  same : ∀ s hs, (R s hs).rootWeight = U.rootWeight
  faithful : ∀ s hs j, (R s hs).E j ≠ 0
  highest : ∀ s hs, ∃ x, (R s hs).HighestColumn ((s:ℝ) • ω) x
  minuscule : ∀ j, 0 ≤ ω ⬝ᵥ U.rootWeight j ∧ ω ⬝ᵥ U.rootWeight j ≤ 1
  pairing : ∀ i, ω ⬝ᵥ Γ.γ i = 1
  positive : ∀ i, 0 ≤ ρ ⬝ᵥ Γ.γ i
  dual_positive : ∀ i, 0 ≤ ρ ⬝ᵥ Γ'.γ i
  labels : ∀ i, ω ⬝ᵥ (ν 0 - ν i) = (i.val : ℝ)
  site_simple : ∀ η, Module.finrank ℂ (U.leviHighest U.H U.E ω η) ≤ 1
  site_table : ∀ η, 0 < Module.finrank ℂ (U.leviHighest U.H U.E ω η) → ∃ i, η = ν i
  power_simple : ∀ s hs η, Module.finrank ℂ
    ((R s hs).leviHighest (R s hs).H (R s hs).E ω η) ≤ 1
  power_table : ∀ s hs η, 0 < Module.finrank ℂ
    ((R s hs).leviHighest (R s hs).H (R s hs).E ω η) →
    ∃ y : I → ℕ, (∀ i, y i ≤ s) ∧ η = (s:ℝ) • ω - Γ.lower (fun i => y i)
  dual_simple : ∀ s hs η, Module.finrank ℂ (PowerPair.DualLevi (R s hs) ω η) ≤ 1
  dual_table : ∀ s hs η, 0 < Module.finrank ℂ (PowerPair.DualLevi (R s hs) ω η) →
    ∃ y : I → ℕ, (∀ i, y i ≤ s) ∧ η = Γ'.lower (fun i => y i) - (s:ℝ) • ω
  physical : ∀ᶠ s : ℕ in atTop, ∀ hs, ∃ wt,
    (X s hs).P.HighestSectors (R s hs) U.H U.E wt ∧
      wt (X s hs).root = (s:ℝ) • ω + ν 0
  dual : ∀ᶠ s : ℕ in atTop, ∀ hs, ∃ wt,
    (PowerPair.dualSpectrum (A₀ s) (X s hs).Sec).HighestSectors (R s hs)
      (fun a => -((R s hs).H a)ᵀ) (fun i => -((R s hs).E i)ᵀ) wt
  products : ∀ s t, ∀ hs : 1 ≤ s, ∀ ht : s < t, ∃ (F : Type) (_ : Fintype F)
    (P : PairSpectrum (A₀ s) (A₀ t) F) (wt : F → L → ℝ),
    P.HighestSectors (R s hs) (R t (hs.trans ht.le)).H (R t (hs.trans ht.le)).E wt

namespace RootFamily

variable (h : RootFamily X U R ω ρ ν Γ Γ')
include h

theorem auxiliary (s : ℕ) (hs : 1 ≤ s) : RootFrame (R s hs) ρ where
  faithful := h.faithful s hs
  distinct := by rw [h.same]; exact h.frame.distinct
  chamber := by
    obtain ⟨u,hu⟩ := h.frame.chamber
    refine ⟨u,fun j => ?_⟩
    change 0 < u ⬝ᵥ (R s hs).rootWeight j
    rw [h.same]
    exact hu j
  short := by rw [h.same]; exact h.frame.short
  half := by rw [h.same]; exact h.frame.half

theorem columns (s : ℕ) (hs : 1 ≤ s) :
    PowerColumns (A₀ s) U.rootWeight ρ ((s:ℝ) • ω) := by
  obtain ⟨x,hx⟩ := h.highest s hs
  exact ⟨R s hs,x,h.same s hs,h.auxiliary s hs,hx⟩

variable [Nonempty I]

theorem ray : DominantRay ω ρ := by
  constructor
  · obtain ⟨i⟩ := ‹Nonempty I›
    have hn : ω ≠ 0 := by
      intro hz
      have hi := h.pairing i
      rw [hz,zero_dotProduct] at hi
      exact zero_ne_one hi
    obtain ⟨a,ha⟩ := Function.ne_iff.mp hn
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg (ω i))
      ⟨a,mem_univ _,mul_self_pos.mpr ha⟩
  have he : 0 ≤ (∑ j, U.rootWeight j) ⬝ᵥ ω := by
    rw [sum_dotProduct]
    exact sum_nonneg fun j _ => by rw [dotProduct_comm]; exact (h.minuscule j).1
  rw [h.frame.half,smul_dotProduct,smul_eq_mul] at he
  linarith

variable [Nonempty J] [NeZero d]

theorem power : PowerFamily X ω ρ ν Γ' where
  ray := h.ray
  casimir := by
    filter_upwards [eventually_ge_atTop 1] with s hs
    exact (h.columns s hs).casimir
  physical := by
    filter_upwards [h.physical] with s he hs
    obtain ⟨wt,hD,ht⟩ := he hs
    obtain ⟨x,hx⟩ := h.highest s hs
    exact PowerPair.site_of_levi (h.auxiliary s hs) hs (h.same s hs) hx hD
      h.site_table h.site_simple ht h.labels (fun j => by
        rw [abs_of_nonneg (h.minuscule j).1]
        exact (h.minuscule j).2)
  positive := h.dual_positive
  dual := by
    filter_upwards [h.dual] with s he hs
    obtain ⟨wt,hD⟩ := he hs
    obtain ⟨x,hx⟩ := h.highest s hs
    exact PowerPair.dual_of_levi (h.auxiliary s hs) hs hx hD (h.dual_simple s hs)
      (h.dual_table s hs)
  products := by
    intro s t hs ht
    obtain ⟨F,inst,P,wt,hD⟩ := h.products s t hs ht
    have h' := hs.trans ht.le
    obtain ⟨x,hx⟩ := h.highest s hs
    obtain ⟨y,hy⟩ := h.highest t h'
    exact ⟨F,inst,P,PowerPair.exchange_of_levi (h.auxiliary s hs) (h.auxiliary t h')
      ((h.same s hs).trans (h.same t h').symm) hs ht.le hx hy hD
      h.pairing h.positive (h.power_simple t h') (h.power_table s hs)⟩

omit [NeZero d] in
theorem dimension : ∀ᶠ s : ℕ in atTop, D s ≤ (s+1)^(2*Fintype.card J) :=
  PowerColumns.dimension (A:=A₀) (w:=U.rootWeight) BoundedGaps.identity (by
    filter_upwards [eventually_ge_atTop 1] with s hs
    exact h.columns s hs) h.ray

theorem graded
    (hr : ∀ᶠ s in atTop, GradedReal S (A₀ s))
    (ha : ∃ T : ℝ, 0 < T ∧ ∀ᶠ s : ℕ in atTop, ∀ hs,
      (X s hs).M ≤ T*(s:ℝ)^2*Real.log (2*s)) :
    GradedHyp X := by
  refine h.power.graded hr ⟨2*Fintype.card J,?_⟩ ha
  simpa only [Fintype.card_fin] using h.dimension

end RootFamily
end Kpz.ThermalCurrent
