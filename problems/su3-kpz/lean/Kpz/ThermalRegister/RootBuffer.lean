import Kpz.ThermalRegister.GradedUniform
import Kpz.ThermalRegister.SpectralGraded
import Kpz.ThermalCurrent.GateWindows

/-!
# Thermal buffers for general Yangian tensor graphs

A dual tensor product with bounded root coordinates and a tracial
absorption estimate suffice for the register bound. No assumption
on the number of eigenvalues of the physical gate is needed.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}


open Real Kpz.ThermalTransport

variable [Nonempty α] {R : Gate α d} {M : ℝ}

/-- A physical gate obtained from normalized spectral labels. -/
def SpectralAt {G : LieAlg N} (A : Rep G α) (V : Rep G (Fin d))
    (u : ℝ) (R : Gate α d) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (P : PairSpectrum A V J)
    (root : J) (z : ℝ → J → ℂ) (h : P.Labels root z), R = spectralGate h u

/-- The tracial bound is independent of the sector labelling. -/
theorem Absorbs.reorder (h : Absorbs (A:=A) Sec R M) (Q : LaxData.Sectors A.T) :
    Absorbs (A:=A) Q R M := by
  obtain ⟨hM,m,hz,hp,ht,hb⟩ := h
  obtain ⟨e,he,heq⟩ := SectorOrder.reorder Q Sec
  refine ⟨hM,fun i => m (e i),(congrArg m he).trans hz,fun _ => hp _,?_,fun _ => hb _⟩
  intro j hj
  have ha := ht (e j) (he ▸ e.injective.ne hj)
  rw [← Equiv.sum_comp e] at ha
  simpa only [heq] using ha

variable {I : Type} [Fintype I] {κ : ℝ} {q : I → ℝ}

/-- The End(A) test concerns only the coordinate steps along
the edges of the split-Casimir graph. -/
def DualChart {G : LieAlg N} (A : Rep G α) (s : ℕ) (κ : ℝ) (q : I → ℝ) : Prop :=
  ∃ (Sec : LaxData.Sectors A.T) (e : Fin (Sec.k+1) → ℝ)
    (hc : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X),
    Nonempty (RootSteps (endSpectrum Sec e hc) s κ q)

variable [NeZero d] {η : Bond d} {γ : ℕ → Type}
  [∀ s, Fintype (γ s)] [∀ s, DecidableEq (γ s)] [∀ s, Nonempty (γ s)]
  {A₀ : ∀ s, Rep S.𝔤 (γ s)} {R₀ : ∀ s, 1 ≤ s → Gate (γ s) d}

/-- The tracial comparison is only at rapidity zero. Both thermal
sweep directions have the same scale s² log(2s) as that comparison. -/
theorem root_buffer_from (m : ℕ) (he : η.h = toCfg S.h) (β : ℝ)
    (hκ : 0 < κ) (hq : ∀ i, 0 < q i)
    {p : ℕ} (hd : ∀ s, m ≤ s → 1 ≤ s → Fintype.card (γ s) ≤ (s+1)^p)
    (hr : ∀ s hs, SpectralAt (A₀ s) S.V 0 (R₀ s hs))
    (hD : ∀ s, m ≤ s → 1 ≤ s → DualChart (A₀ s) s κ q)
    {T : ℝ} (hT : 0 < T)
    (habs : ∀ s hs, m ≤ s → ∃ Sec : LaxData.Sectors (A₀ s).T,
      Absorbs (A:=A₀ s) Sec (R₀ s hs) (T*(s:ℝ)^2*log (2*s))) :
    ∃ K : ℝ, ∃ p' : ℕ, 0 < K ∧ ∀ s hs, m ≤ s →
      BufferDecay K p' s (weightedStep η β (R₀ s hs)) ∧
      BufferDecay K p' s (reverseWeight η β (R₀ s hs)) := by
  obtain ⟨l,hl⟩ := RootSteps.uniform S.𝔤 hκ hq
  obtain ⟨c,H,hc,hH,h⟩ := thermal_rate η β
  let r := Fintype.card I
  let K := max 1 (max (cost η β H * (2*T)^(2*r)) (T/c))
  have hk : cost η β H * (2*T)^(2*r) ≤ K := (le_max_left ..).trans (le_max_right ..)
  have hk' : T/c ≤ K := (le_max_right ..).trans (le_max_right ..)
  refine ⟨K,degree (max p l) r,zero_lt_one.trans_le (le_max_left ..),fun s hs hms => ?_⟩
  obtain ⟨J,inst,P,root,z,hz,heq⟩ := hr s hs
  obtain ⟨Sec,e,hcas,⟨C⟩⟩ := hD s hms hs
  obtain ⟨Q,hQ⟩ := habs s hs hms
  rw [heq] at hQ ⊢
  let L := C.leading hκ hq
  have hb : GradeBounds (A:=A₀ s) Sec L.grade L.D (((s:ℝ)+1)^l) r :=
    ⟨fun i => Nat.sub_le _ _,fun i => (hl C i).1,fun i => (hl C i).2⟩
  have hd' : Fintype.card (γ s) ≤ (s+1)^(max p l) :=
    (hd s hms hs).trans (Nat.pow_le_pow_right (by omega) (le_max_left ..))
  exact (spectral_graded hz 0 L).buffer hb he (spectral_rotates hz 0)
    (kernel_same η β Sec (spectral_skew_zero hz)) hc hH.le h hs
    (pow_le_pow_right₀ (by simp) (le_max_right ..)) hd' hT (hQ.reorder Sec) hk hk'

/-- The tracial comparison is only at rapidity zero. Both thermal
sweep directions have the same scale s² log(2s) as that comparison. -/
theorem root_buffer (he : η.h = toCfg S.h) (β : ℝ)
    (hκ : 0 < κ) (hq : ∀ i, 0 < q i)
    {p : ℕ} (hd : ∀ s, 1 ≤ s → Fintype.card (γ s) ≤ (s+1)^p)
    (hr : ∀ s hs, SpectralAt (A₀ s) S.V 0 (R₀ s hs))
    (hD : ∀ s, 1 ≤ s → DualChart (A₀ s) s κ q)
    {T : ℝ} (hT : 0 < T)
    (habs : ∀ s hs, ∃ Sec : LaxData.Sectors (A₀ s).T,
      Absorbs (A:=A₀ s) Sec (R₀ s hs) (T*(s:ℝ)^2*log (2*s))) :
    BufferBounds η β R₀ := by
  obtain ⟨K,l,hk,hb⟩ := root_buffer_from 0 he β hκ hq (p:=p)
    (fun s _ => hd s) hr (fun s _ => hD s) hT (fun s hs _ => habs s hs)
  exact ⟨K,l,hk,fun s hs => hb s hs (Nat.zero_le _)⟩

end Kpz.ThermalRegister
