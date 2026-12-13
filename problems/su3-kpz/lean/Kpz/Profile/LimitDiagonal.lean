import Kpz.Profile.LimitSpectrum
import Kpz.Profile.LimitPhysical
import Kpz.Profile.LimitRectangles

/-!
# Cut identities in an actual rectangular spectrum

The spectral theorem enters here through the diagonal action of the
two tracial products. The cut formula itself follows from the spectral
gradient identity and interchange of the finite rectangular rows.
-/
noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory

namespace Kpz.Profile.Cut

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Scatter Kpz.LaxFamily

lemma ChargeSpectrum.trace_square [IsMarkovKernel κ] (D : ChargeSpectrum q κ)
    (hh : q.IsHermitian) : (trace (q * q)).re = d := by
  let v : D.space := ⟨qv q 0,D.charge⟩
  have he : ⟪D.transform v,D.transform v⟫_ℂ = 1 := by
    rw [L2.inner_def]
    calc
      _ = ∫ _ : ℝ × Ω, (1 : ℂ) ∂brillouin ⊗ₘ κ := by
        apply integral_congr_ae
        filter_upwards [D.normalized] with p hp
        change D.transform v p = 1 at hp
        rw [RCLike.inner_apply,hp,map_one,mul_one]
      _ = _ := by simp
  rw [D.transform.inner_map_map] at he
  change ⟪qv q 0,qv q 0⟫_ℂ = 1 at he
  rw [inner_qv_qv_self hh] at he
  have hc : chi q = 1 := Complex.ofReal_injective (he.trans Complex.ofReal_one.symm)
  rwa [chi,div_eq_iff (Nat.cast_ne_zero.mpr (NeZero.ne d)),one_mul] at hc

variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℝ}

omit [DecidableEq ι] in
lemma scale_trace (A : Matrix ι ι ℂ) (N : ℝ) :
    (tauA (((N:ℂ)⁻¹ * (N:ℂ)⁻¹) • A)).re = (tauA A).re / N^2 := by
  classical
  rw [tauA_smul,← Complex.ofReal_inv,← Complex.ofReal_mul,Complex.re_ofReal_mul]
  ring

omit [DecidableEq ι] in
lemma scale_self (A : Matrix ι ι ℂ) (N : ℝ) :
    (tauA (((N:ℂ)⁻¹ • A) * ((N:ℂ)⁻¹ • A))).re = (tauA (A*A)).re / N^2 := by
  rw [smul_mul_smul_comm,scale_trace]

omit [DecidableEq ι] in
lemma scale_mixed (A B W : Matrix ι ι ℂ) (N : ℝ) :
    (tauA (Wᴴ * ((N:ℂ)⁻¹ • A) * W * ((N:ℂ)⁻¹ • B))).re =
      (tauA (Wᴴ*A*W*B)).re / N^2 := by
  rw [mul_smul_comm _ Wᴴ,smul_mul_assoc,smul_mul_smul_comm,scale_trace]

variable {X : Type*} [MeasurableSpace X] {F : ℝ × Ω → X → ℂ}
  {n : ℕ} (S : Kpz.LaxFamily.Setting n d) (hS : IsDefiningSU S)
  {a : ι → ℕ} (ha : ∀ i, a i ≤ d) (ha₁ : ∀ i, 1 ≤ a i)
  (l : ι → RowLabel) {L M : List ι} {D : ChargeSpectrum q κ}

theorem cut_identities (hq : q.IsHermitian) (ht : trace q = 0) (hN : 0 < N)
    (hl : (L ++ M).Nodup) {sign : Set X} (hs : MeasurableSet sign) {s : Sample X}
    (hL : Diagonal D (listRow S hS ha ha₁ l N L) (leftProduct sign F s))
    (hM : Diagonal D (listRow S hS ha ha₁ l N M) (rightProduct sign F s)) :
    CutIdentities N κ F s (blockUnitary (exteriorGates ha l N) L M)
      ((N:ℂ)⁻¹ • exteriorCharge ha l N q L) ((N:ℂ)⁻¹ • exteriorCharge ha l N q M) := by
  have hb := physical_boundary S hS ha ha₁ l N hq ht hl.of_append_left
  have hb' := physical_boundary S hS ha ha₁ l N hq ht hl.of_append_right
  refine ⟨sign,hs,?_,?_,?_⟩
  · rw [hb.overlap hL hb hL, hb.self,scale_self]
  · rw [hb'.overlap hM hb' hM, hb'.self,scale_self]
  · rw [hb.overlap hL hb' hM,physical_mixed S hS ha ha₁ l N hq ht hN hl,scale_mixed]

/-- The complex form of the collapse identity. -/
theorem full_cut_pairing (hq : q.IsHermitian) (ht : trace q = 0) (hN : 0 < N)
    (hl : (L ++ M).Nodup) {f g : ℝ × Ω → ℂ}
    (hL : Diagonal D (listRow S hS ha ha₁ l N L) f)
    (hM : Diagonal D (listRow S hS ha ha₁ l N M) g) :
    let W := blockUnitary (exteriorGates ha l N) L M
    (∫ p, spectralPair f g p ∂brillouin ⊗ₘ κ) =
      tauA (Wᴴ * exteriorCharge ha l N q L * W * exteriorCharge ha l N q M) :=
  ((physical_boundary S hS ha ha₁ l N hq ht hl.of_append_left).full_pairing hL
    (physical_boundary S hS ha ha₁ l N hq ht hl.of_append_right) hM).trans
    (physical_mixed S hS ha ha₁ l N hq ht hN hl)

theorem full_cut_norm (hq : q.IsHermitian) (ht : trace q = 0) (hl : L.Nodup)
    {f : ℝ × Ω → ℂ} (hL : Diagonal D (listRow S hS ha ha₁ l N L) f) :
    (∫ p, spectralPair f f p ∂brillouin ⊗ₘ κ) =
      tauA (exteriorCharge ha l N q L * exteriorCharge ha l N q L) := by
  have hb := physical_boundary S hS ha ha₁ l N hq ht hl
  exact (hb.full_pairing hL hb hL).trans hb.self

end Kpz.Profile.Cut
