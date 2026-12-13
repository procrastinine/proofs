import Kpz.Profile.WaveOrthogonality

/-!
# Fourier coefficients of spectral multipliers

Integer shifts of the charge test each Fourier mode of a multiplier.
For one sign the shift is applied on the right, and for the other
sign it is applied on the left. Invariance of the spectral subspace
under the left shift alone is therefore sufficient.
-/
noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


variable {D : ChargeSpectrum q κ} {M : Hs d →L[ℂ] Hs d} {F : ℝ × Ω → ℂ}

lemma ChargeSpectrum.shifted (D : ChargeSpectrum q κ) (m : ℕ) :
    Sh (-(m:ℤ)) (qv q 0) ∈ D.space := by
  induction m with
  | zero => simpa only [Nat.cast_zero,neg_zero,Sh_zero] using D.charge
  | succ m ih =>
    rw [show -((m+1:ℕ):ℤ) = -1 + -(m:ℤ) by omega, ← Sh_add]
    exact D.shift _ ih

lemma ChargeSpectrum.shifted_value (D : ChargeSpectrum q κ) (m : ℕ) :
    ∀ᵐ p ∂brillouin ⊗ₘ κ,
      D.transform ⟨Sh (-(m:ℤ)) (qv q 0),D.shifted m⟩ p = Fibre.ph p.1 (-(m:ℤ)) := by
  induction m with
  | zero =>
    have he : (⟨Sh (-((0:ℕ):ℤ)) (qv q 0),D.shifted 0⟩ : D.space) =
        ⟨qv q 0,D.charge⟩ := Subtype.ext (by simp [Sh_zero])
    rw [he]
    simp only [Nat.cast_zero,neg_zero,Fibre.ph_zero]
    exact D.normalized
  | succ m ih =>
    let z : D.space := ⟨Sh (-(m:ℤ)) (qv q 0),D.shifted m⟩
    have he : (⟨Sh (-((m+1:ℕ):ℤ)) (qv q 0),D.shifted (m+1)⟩ : D.space) =
        ⟨Sh (-1) z.val,D.shift _ z.2⟩ := Subtype.ext (by
      dsimp only [z]
      rw [Sh_add]
      congr 2
      omega)
    filter_upwards [ih,D.translate z] with p hp ht
    change D.transform z p = _ at hp
    rw [he,ht,hp,← ph_eq,← Fibre.ph_add]
    congr 1
    omega

lemma Diagonal.charge_value (g : Diagonal D M F) :
    ∀ᵐ p ∂brillouin ⊗ₘ κ, D.transform ⟨M (qv q 0),g.stable _ D.charge⟩ p = F p := by
  filter_upwards [g.action ⟨_,D.charge⟩,D.normalized] with p hp hn
  exact hp.trans (by rw [hn,mul_one])

theorem Diagonal.coefficient (g : Diagonal D M F) (hM : ShComm M) (m : ℤ) :
    (∫ p, Fibre.ph p.1 m * F p ∂brillouin ⊗ₘ κ) =
      ⟪qv q 0,M (Sh m (qv q 0))⟫_ℂ := by
  have hleft (j : ℕ) :
      (∫ p, Fibre.ph p.1 (j:ℤ) * F p ∂brillouin ⊗ₘ κ) =
        ⟪qv q 0,M (Sh (j:ℤ) (qv q 0))⟫_ℂ := by
    let z : D.space := ⟨Sh (-(j:ℤ)) (qv q 0),D.shifted j⟩
    let w : D.space := ⟨M (qv q 0),g.stable _ D.charge⟩
    have h := D.transform.inner_map_map z w
    rw [L2.inner_def] at h
    have he : ⟪z,w⟫_ℂ = ⟪qv q 0,M (Sh (j:ℤ) (qv q 0))⟫_ℂ := by
      change ⟪Sh (-(j:ℤ)) (qv q 0),M (qv q 0)⟫_ℂ = _
      rw [Fibre.inner_Sh_left,neg_neg,hM]
    refine Eq.trans (integral_congr_ae ?_) (h.trans he)
    filter_upwards [D.shifted_value j,g.charge_value] with p hp hg
    change D.transform z p = _ at hp
    change D.transform w p = _ at hg
    rw [RCLike.inner_apply,hp,hg,Fibre.conj_ph,neg_neg,mul_comm]
  have hright (j : ℕ) :
      (∫ p, Fibre.ph p.1 (-(j:ℤ)) * F p ∂brillouin ⊗ₘ κ) =
        ⟪qv q 0,M (Sh (-(j:ℤ)) (qv q 0))⟫_ℂ := by
    let z : D.space := ⟨Sh (-(j:ℤ)) (qv q 0),D.shifted j⟩
    let w : D.space := ⟨M z.val,g.stable _ z.2⟩
    let e : D.space := ⟨_,D.charge⟩
    have h := D.transform.inner_map_map e w
    rw [L2.inner_def] at h
    refine Eq.trans (integral_congr_ae ?_) h
    filter_upwards [D.shifted_value j,g.action z,D.normalized] with p hp hg hn
    change D.transform z p = _ at hp
    change D.transform w p = _ at hg
    change D.transform e p = _ at hn
    rw [RCLike.inner_apply,hg,hp,hn,map_one,mul_one,mul_comm]
  rcases le_total 0 m with h | h
  · simpa only [Int.toNat_of_nonneg h] using hleft m.toNat
  simpa only [Int.toNat_of_nonneg (neg_nonneg.mpr h),neg_neg] using hright (-m).toNat

end Kpz.Profile.Cut
