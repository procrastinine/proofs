import Kpz.YangianEnergy.EdgeTaylor
import Kpz.YangianEnergy.SectorTrace
import Kpz.Yangian.RationalSquare

/-!
# A positive spectral expansion of the physical pair trace

The trace of the logarithmic derivative against q ⊗ q is a finite
positive sum of Lorentzians. Its masses are squared norms of the
blocks of the spin difference, divided by the adjoint Casimir.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Yangian

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Kpz.ThermalHierarchy SpinTrace
open scoped Matrix.Norms.Operator

namespace RationalSquare

variable (Q : RationalSquare V) (v : Fin N → ℝ)

def pairDensity (u : ℝ) : Two d := Complex.I • (deriv Q.R u * (Q.R u)ᴴ)

lemma pairDensity_op [NeZero d] (u : ℝ) :
    Q.pairDensity u = Q.S.pair.op (localEnergy Q.z u) := by
  have h : deriv Q.R u = Q.S.pair.op (fun j => deriv (fun t => Q.z t j) u) :=
    (Q.labels.op_hasDerivAt u).deriv
  rw [pairDensity, h, R, Q.S.pair.op_star, Q.S.pair.op_mul, PairSpectrum.op,
    PairSpectrum.op, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, localEnergy]; congr 1; ring

lemma pairDensity_inv [NeZero d] (u : ℝ) : Invariant V (Q.pairDensity u) := by
  rw [pairDensity_op]
  exact fun a => (Q.S.pair.op_inv _ a).eq

def pairWeight (e : Fin Q.size × Fin Q.size) : ℝ :=
  ms (Q.S.P e.1 * contrast (V.act v) * Q.S.P e.2) / G.Cadj

def pairFrequency (e : Fin Q.size × Fin Q.size) : ℝ :=
  frequency (Q.S.pair.x e.1 - Q.S.pair.x e.2)

lemma pairWeight_nonneg (e) : 0 ≤ Q.pairWeight v e :=
  div_nonneg (ms_nonneg _) G.Cadj_pos.le

lemma pairWeight_pos [NeZero d] (hv : V.act v ≠ 0) : ∃ e, 0 < Q.pairWeight v e := by
  obtain ⟨j,k,h⟩ := SpinTrace.positive Q.S.pair v hv
  exact ⟨(j,k), div_pos h G.Cadj_pos⟩

lemma pairFrequency_pos (e) : 0 < Q.pairFrequency e := frequency_pos _

lemma adjacent {j k : Fin Q.size}
    (h : Q.S.pair.P j * contrast (V.act v) * Q.S.pair.P k ≠ 0) :
    Q.S.pair.graph.Adj j k := by
  rw [Q.S.pair_graph]
  by_contra hn
  have ha (a) : Q.S.pair.P j * contrast (V.T a) * Q.S.pair.P k = 0 :=
    by_contra fun he => hn ⟨a,he⟩
  apply h
  simp only [Rep.act,map_sum,map_smul,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,
    smul_mul_assoc,ha,smul_zero,Finset.sum_const_zero]

lemma expansion [NeZero d] (u : ℝ) :
    ntr ((V.act v ⊗ₖ V.act v) * Q.pairDensity u) =
      ∑ e, (Q.pairWeight v e:ℂ) * peak (Q.pairFrequency e) u := by
  have h : (contrast (V.act v))ᴴ = contrast (V.act v) := by
    simp only [contrast_apply, conjTranspose_sub, conjTranspose_kronecker,
      V.act_herm, conjTranspose_one]
  have hs : Invariant V (Q.S.pair.op (localEnergy Q.z u)) :=
    fun a => (Q.S.pair.op_inv _ a).eq
  have hc : (G.Cadj:ℂ) ≠ 0 := by exact_mod_cast G.Cadj_pos.ne'
  apply mul_left_cancel₀ (show 4 * (G.Cadj:ℂ) ≠ 0 from mul_ne_zero (by norm_num) hc)
  rw [pairDensity_op, ← casimir hs, SpinTrace.weighted Q.S.pair _ h,
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change _ = 4 * (G.Cadj:ℂ) *
    (↑(ms (Q.S.pair.P j * contrast (V.act v) * Q.S.pair.P k) / G.Cadj) *
      peak (frequency (Q.S.pair.x j - Q.S.pair.x k)) u)
  by_cases hb : Q.S.pair.P j * contrast (V.act v) * Q.S.pair.P k = 0
  · simp [hb, ms_zero]
  rw [difference Q.labels (Q.adjacent v hb), Complex.ofReal_div]
  field_simp

theorem pair_taylor [NeZero d] (n : ℕ) :
    iteratedDeriv n (fun u => ntr ((V.act v ⊗ₖ V.act v) * Q.pairDensity u)) 0 =
      (n.factorial:ℂ) * ∑ e, (Q.pairWeight v e:ℂ) * (Gram.phase (Q.pairFrequency e) n).re := by
  simp_rw [Q.expansion v]
  exact peak_mixture _ _ n

end RationalSquare
end Kpz.Yangian
