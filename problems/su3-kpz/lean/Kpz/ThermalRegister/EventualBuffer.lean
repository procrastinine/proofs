import Kpz.ThermalRegister.FixedBuffer

/-!
# Allowing exceptional initial widths in a Yangian family

The root chart and polynomial estimates are needed only eventually.
At any remaining width an individual finite tracial hitting bound
suffices. Both choices lead to one common decay estimate.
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


open Real Filter Kpz.ThermalTransport

variable {I : Type} [Fintype I] {κ : ℝ} {q : I → ℝ}
  [NeZero d] {η : Bond d} {γ : ℕ → Type}
  [∀ s, Fintype (γ s)] [∀ s, DecidableEq (γ s)] [∀ s, Nonempty (γ s)]
  {A₀ : ∀ s, Rep S.𝔤 (γ s)} {R₀ : ∀ s, 1 ≤ s → Gate (γ s) d}

theorem root_buffer_eventually (he : η.h = toCfg S.h) (β : ℝ)
    (hκ : 0 < κ) (hq : ∀ i, 0 < q i)
    {p : ℕ} (hd : ∀ᶠ s : ℕ in atTop, Fintype.card (γ s) ≤ (s+1)^p)
    (hr : ∀ s hs, SpectralAt (A₀ s) S.V 0 (R₀ s hs))
    (hD : ∀ᶠ s : ℕ in atTop, DualChart (A₀ s) s κ q)
    {T : ℝ} (hT : 0 < T)
    (habs : ∀ᶠ s : ℕ in atTop, ∀ hs, ∃ Sec : LaxData.Sectors (A₀ s).T,
      Absorbs (A:=A₀ s) Sec (R₀ s hs) (T*(s:ℝ)^2*log (2*s)))
    (hfinite : ∀ s hs, ∃ (M : ℝ) (Sec : LaxData.Sectors (A₀ s).T),
      Absorbs (A:=A₀ s) Sec (R₀ s hs) M) :
    BufferBounds η β R₀ := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 (hd.and (hD.and habs))
  obtain ⟨K,l,hk,hb⟩ := root_buffer_from m he β hκ hq (p:=p)
    (fun s hms _ => (hm s hms).1) hr (fun s hms _ => (hm s hms).2.1) hT
    (fun s hs hms => (hm s hms).2.2 hs)
  have hh (s : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ hs,
      BufferDecay C 1 s (weightedStep η β (R₀ s hs)) ∧
      BufferDecay C 1 s (reverseWeight η β (R₀ s hs)) := by
    by_cases hs : 1 ≤ s
    · obtain ⟨M,Sec,ht⟩ := hfinite s hs
      obtain ⟨J,inst,P,root,z,hz,heq⟩ := hr s hs
      have hrot : Rotates (R₀ s hs) (A₀ s) S.V := heq ▸ spectral_rotates hz 0
      have hsk : (R₀ s hs).Rᴴ = -(R₀ s hs).R := heq ▸ spectral_skew_zero hz
      obtain ⟨C,hC,h₁,h₂⟩ := fixed_buffer η β hs hrot hsk ht
      exact ⟨C,hC,fun _ => ⟨h₁,h₂⟩⟩
    exact ⟨1,one_pos,fun h => (hs h).elim⟩
  choose C hC ht using hh
  let K' := max K (∑ s ∈ range m, C s)
  refine ⟨K',max 1 l,hk.trans_le (le_max_left ..),fun s hs => ?_⟩
  by_cases hms : m ≤ s
  · obtain ⟨h₁,h₂⟩ := hb s hs hms
    exact ⟨raise_buffer h₁ hs hk (le_max_left ..) (le_max_right ..),
      raise_buffer h₂ hs hk (le_max_left ..) (le_max_right ..)⟩
  have hle : C s ≤ K' := le_trans (single_le_sum (f:=C)
    (fun s _ => (hC s).le) (mem_range.mpr (lt_of_not_ge hms))) (le_max_right ..)
  exact ⟨raise_buffer (ht s hs).1 hs (hC s) hle (le_max_left ..),
    raise_buffer (ht s hs).2 hs (hC s) hle (le_max_left ..)⟩

end Kpz.ThermalRegister
