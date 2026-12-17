import Kpz.Yangian.Automatic
import Kpz.LaxChain.RowCoefficient

/-!
# Equivariance of the one-site divergence

The commutator with a bond telescopes if its value on the pair
is a difference of identical one-site observables. The traceless
representative of that observable is its right partial trace.
When the bond is invariant and the defect from telescoping vanishes
on one spin, simplicity makes it vanish on all generators.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Yangian

variable {N d : ℕ} {G : LieAlg N} (V : Rep G (Fin d)) (h : Two d)

def source : One d →ₗ[ℂ] Two d := (adM h).comp (oriented V)

def flux : Module.End ℂ (One d) := trRL.comp (source V h)

def defect : One d →ₗ[ℂ] Two d := source V h - contrast.comp (flux V h)

lemma source_apply (M : One d) : source V h M = adM h (oriented V M) := rfl

lemma flux_apply (M : One d) : flux V h M = trR (source V h M) := rfl

lemma defect_apply (M : One d) :
    defect V h M = source V h M - contrast (flux V h M) := rfl

lemma flux_traceless (M : One d) : ntr (flux V h M) = 0 := by
  rw [flux_apply, Kpz.LaxChain.ntr_trR, source_apply, ad_apply, ntr_comm_zero]

lemma trR_total (T : One d) (Z : Two d) :
    trR (adM (total T) Z) = adM T (trR Z) := by
  simp only [ad_apply, total_apply, add_mul, mul_add, trR_sub, trR_add, trR_kron_mul,
    trR_mul_kron, trR_one_kron_comm]
  abel

variable {V h}

lemma flux_herm (hh : hᴴ = h) (a : Fin N) :
    (flux V h (V.T a))ᴴ = flux V h (V.T a) := by
  rw [flux_apply, ← trR_conjTranspose, source_apply, ad_apply, conjTranspose_sub,
    conjTranspose_mul, conjTranspose_mul, hh, oriented_star, neg_mul, mul_neg,
    neg_sub_neg]

lemma Invariant.source_ad (hi : Invariant V h) (a : Fin N) (M : One d) :
    source V h (adM (V.T a) M) = adM (total (V.T a)) (source V h M) := by
  rw [source_apply, source_apply, ← ad_oriented, ad_comm (hi.onSite a)]

lemma Invariant.flux_ad (hi : Invariant V h) (a : Fin N) (M : One d) :
    flux V h (adM (V.T a) M) = adM (V.T a) (flux V h M) := by
  rw [flux_apply, hi.source_ad, trR_total, flux_apply]

lemma Invariant.defect_ad (hi : Invariant V h) (a : Fin N) (M : One d) :
    defect V h (adM (V.T a) M) = adM (total (V.T a)) (defect V h M) := by
  rw [defect_apply, defect_apply, hi.source_ad, hi.flux_ad, ← ad_contrast, map_sub]

theorem Invariant.defect_all (hi : Invariant V h) {y : Fin N → ℝ} (hy : y ≠ 0)
    (hD : defect V h (V.act y) = 0) (a : Fin N) : defect V h (V.T a) = 0 := by
  let S : Submodule ℝ (Fin N → ℝ) :=
    { carrier := {v | defect V h (V.act v) = 0}
      add_mem' := fun {v w} hv hw => by
        change defect V h (V.act (v + w)) = 0
        rw [V.act_add, map_add, show defect V h (V.act v) = 0 from hv,
          show defect V h (V.act w) = 0 from hw, zero_add]
      zero_mem' := by simp [V.act_zero]
      smul_mem' := fun r v hv => by
        change defect V h (V.act (r • v)) = 0
        rw [V.act_smul, map_smul, show defect V h (V.act v) = 0 from hv, smul_zero] }
  have hstab : ∀ b, ∀ w ∈ S, (fun e => ∑ c, G.f b c e * w c) ∈ S := by
    intro b w hw
    have he := hi.defect_ad b (V.act w)
    rw [show defect V h (V.act w) = 0 from hw, map_zero, ad_apply, V.comm_act, map_smul] at he
    exact (smul_eq_zero.mp he).resolve_left Complex.I_ne_zero
  have htop : S = ⊤ := (G.simple S hstab).resolve_left (fun hbot => hy (by
    have hmem : y ∈ S := hD
    rw [hbot] at hmem
    exact (Submodule.mem_bot ℝ).mp hmem))
  have he : defect V h (V.act (Pi.single a 1)) = 0 :=
    show Pi.single a 1 ∈ S by rw [htop]; exact Submodule.mem_top
  rwa [V.act_single_smul, Complex.ofReal_one, one_smul] at he

theorem Invariant.source_sum (hi : Invariant V h)
    (hD : ∀ a, defect V h (V.T a) = 0) :
    ∑ a, total (V.T a) * contrast (flux V h (V.T a)) = 0 := by
  have hf (a : Fin N) : adM h (oriented V (V.T a)) = contrast (flux V h (V.T a)) :=
    sub_eq_zero.mp (hD a)
  have he := congrArg (adM h) (spin_pair_zero V)
  simp only [map_sum, ad_mul, fun a => ad_eq_zero (hi.onSite a), hf, zero_mul, zero_add,
    map_zero] at he
  exact he

end Kpz.Yangian
