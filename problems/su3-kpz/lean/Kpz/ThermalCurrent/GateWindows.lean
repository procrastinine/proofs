import Kpz.ThermalCurrent.GatePackets
import Kpz.ThermalTransport.BlockWindows

/-!
# A criterion for the upper current bound using only finite intervals

The two block estimates are used on different subintervals of the
same equilibrium state. Locality of the end perturbation and bounds
on register propagation suffice to turn the finite estimates into
a statement on the infinite chain. No formula for the gate, relation
between its eigenvalues, or restriction on the Lie type is imposed.
-/


noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Filter Topology Kpz.ThermalTransport Kpz.ThermalState.Block ScalarBlock

variable [NeZero d] {η : Bond d} {β : ℝ} {v : Fin N → ℝ}
    {ι : ℕ → Type} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] [∀ s, Nonempty (ι s)]
    {A : ∀ s, Rep G (ι s)} {R : ∀ s, 1 ≤ s → Gate (ι s) d}


/-- Both orientations of a finite sweep must lose their dependence
on the incoming register. The constants may depend on temperature. -/
def BufferBounds (η : Bond d) (β : ℝ) (R : ∀ s, 1 ≤ s → Gate (ι s) d) : Prop :=
  ∃ K : ℝ, ∃ P : ℕ, 0 < K ∧ ∀ s hs,
    BufferDecay K P s (weightedStep η β (R s hs)) ∧
    BufferDecay K P s (reverseWeight η β (R s hs))

/-- The physical hypotheses on a family used for averaging. All the
matrix and interval conditions precede the thermodynamic limit. -/
structure AveragingGates (η : Bond d) (β : ℝ) (V : Rep G (Fin d)) (v : Fin N → ℝ)
    (A : ∀ s, Rep G (ι s)) (R : ∀ s, 1 ≤ s → Gate (ι s) d) : Prop where
  rotation : ∀ s hs, Rotates (R s hs) (A s) V
  slide : ∃ B : ℝ, 0 ≤ B ∧ ∀ s hs, ∃ T : Train η (R s hs), T.B * s ≤ B
  commutes : ∀ s t hs ht, (R s hs).Trow * (R t ht).Trow = (R t ht).Trow * (R s hs).Trow
  propagation : BufferBounds η β R
  loss : SingletonLoss η β V v A R
  inside : ∃ C θ : ℝ, ∃ p : ℕ, 0 ≤ C ∧ 0 ≤ θ ∧ θ < 1 ∧
    ∀ᶠ s : ℕ in atTop, ∀ hs, InsideBound η β (V.act v) (R s hs) s C θ p
  outside : ∃ D : ℝ, ∃ e : ℕ, 0 ≤ D ∧
    ∀ᶠ s : ℕ in atTop, ∀ hs, OutsideBound η β (V.act v) (R s hs) s D e

namespace GateBounds

variable {g : GibbsLimit η β}

theorem cuts (g : GibbsLimit η β) (hc : η.Conserves (V.act v))
    (hp : 0 < g.susceptibility (V.act v))
    (hr : ∀ s hs, Rotates (R s hs) (A s) V)
    (T : ∀ s hs, Train η (R s hs))
    (he : ∀ s hs, Summable (weightedStep η β (R s hs))) :
    ∃ H : ℕ → g.PhysicalCut (V.act v),
      ∀ s hs, Realizes (R s hs) ((A s).act v) (H s) := by
  have h (s : ℕ) (hs : 1 ≤ s) : ∃ C : g.PhysicalCut (V.act v),
      Realizes (R s hs) ((A s).act v) C := by
    obtain ⟨C,h₁,h₂,h₃⟩ := (fresh (he s hs)).physicalCut (T s hs) g hc hp
      (charge (hr s hs) v)
    exact ⟨C,h₁,h₂,h₃⟩
  have h' (s : ℕ) : ∃ C : g.PhysicalCut (V.act v), ∀ hs,
      Realizes (R s hs) ((A s).act v) C := by
    by_cases hs : 1 ≤ s
    · obtain ⟨C,hC⟩ := h s hs
      exact ⟨C,fun _ => hC⟩
    · obtain ⟨C,_⟩ := h 1 le_rfl
      exact ⟨C,fun hh => (hs hh).elim⟩
  choose H hH using h'
  exact ⟨H,hH⟩

theorem register {B K : ℝ} {P s : ℕ} {R₀ : Gate α d} [Nonempty α]
    {q : One d} {Q : Matrix α α ℂ} {C : g.PhysicalCut q}
    (hC : Realizes R₀ Q C) (hs : 1 ≤ s) (hb : 0 ≤ B) (T : Train η R₀)
    (hT : T.B * s ≤ B) (hk : 0 < K) (h₁ : BufferDecay K P s (weightedStep η β R₀))
    (h₂ : BufferDecay K P s (reverseWeight η β R₀)) :
    C.RegisterBound Set.univ
      (max K (correctionBound η (β/2)^8 * Real.exp (trainRate η (β/2)*B))) P s :=
  ⟨hC.isometry,α,_,_,inferInstance,R₀,T,hC.action,(price T hs hb hT β).trans (le_max_right ..),
    enlarge h₁ hs hk (le_max_left ..),enlarge h₂ hs hk (le_max_left ..),
    fun _ _ _ => Set.mem_univ _,fun _ _ _ => Set.mem_univ _⟩

end GateBounds

theorem AveragingGates.packets (h : AveragingGates η β V v A R)
    (g : GibbsLimit η β) {b : Two d}
    (he : η.h = toCfg b) (hi : Invariant V b) (hv : V.act v ≠ 0) :
    g.PhysicalPackets (V.act v) := by
  obtain ⟨K,P,hK,hP⟩ := h.propagation
  obtain ⟨B,hB,hT⟩ := h.slide
  choose T ht using hT
  have hp := g.susceptibility_positive _ (V.trace_act v) hv
  have hsum (s : ℕ) (hs : 1 ≤ s) :=
    (hP s hs).1.summable hK hs (weightedStep_nonneg η β (R s hs))
  obtain ⟨H,hH⟩ := GateBounds.cuts g (invariant_conserves he hi v) hp h.rotation T hsum
  obtain ⟨F,_,hf⟩ := GateBounds.packet hp hsum h.loss hH
  have hR (s : ℕ) (hs : 1 ≤ s) := GateBounds.register (hH s hs) hs hB
    (T s hs) (ht s hs) hK (hP s hs).1 (hP s hs).2
  refine GibbsLimit.physicalPackets_of_blocks H (hK.trans_le (le_max_left ..)) hR ?_
    (fun k s hs => Eventually.of_forall (hf s hs k)) ?_
  · intro s t hs ht'
    exact GibbsLimit.PhysicalCut.row_commute (T s hs) (T t ht') _ _
      (hH s hs).action (hH t ht').action (h.commutes s t hs ht')
  obtain ⟨C,θ,p,hC,hθ,hθ',hI⟩ := h.inside
  obtain ⟨D,e,hD,hO⟩ := h.outside
  refine ⟨B,C,D,θ,p,e,hB,hC,hD,hθ,hθ',?_⟩
  filter_upwards [eventually_ge_atTop 1,hI,hO] with s hs h₁ h₂
  exact ⟨ι s,_,_,inferInstance,R s hs,T s hs,
    CurrentSymmetry.of_rotates he hi (h.rotation s hs) v,(hH s hs).action,ht s hs,h₁ hs,Or.inl (h₂ hs)⟩

end Kpz.ThermalCurrent
