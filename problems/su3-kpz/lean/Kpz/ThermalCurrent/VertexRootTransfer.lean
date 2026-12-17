import Kpz.ThermalCurrent.VertexRootOverlap
import Kpz.ThermalCurrent.VertexRootMatching
import Kpz.ThermalRegister.RootDirection
import Kpz.Yangian.AdjointNode

/-!
# Transport of Cartan and root generators

A faithful action determines Lie algebra coordinates for all of its
root generators. In every other representation the same coordinates
give a spanning family with the same adjoint weights.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent


namespace Extreme

open Kpz.ThermalRegister.Casimir

variable {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J : Type} [Fintype I] [Fintype J] {U : RootBasis V I J}
    {B : Rep G (Fin n)} {ω η ξ : I → ℝ} {x : Fin N → ℝ}

def send (V : Rep G (Fin d)) (B : Rep G (Fin n)) : One d →ₗ[ℂ] One n :=
  B.lc.comp (coords V)

def cartan (U : RootBasis V I J) (B : Rep G (Fin n)) (a : I) := send V B (U.H a)

def raiseOp (U : RootBasis V I J) (B : Rep G (Fin n)) (j : J) := send V B (U.E j)

lemma send_lc (hV : V.cT ≠ 0) (z : Fin N → ℂ) : send V B (V.lc z) = B.lc z := by
  rw [send,LinearMap.comp_apply,coords_lc hV]

lemma send_star (hV : V.cT ≠ 0) {M : One d} (hm : M ∈ lieImage V) :
    send V B Mᴴ = (send V B M)ᴴ := by
  obtain ⟨z,rfl⟩ := hm
  rw [V.lc_conjTranspose,send_lc hV,send_lc hV,B.lc_conjTranspose]

lemma send_mem (M : One d) : send V B M ∈ lieImage B :=
  LinearMap.mem_range_self _ _

lemma send_ad (hV : V.cT ≠ 0) {M : One d} (hm : M ∈ lieImage V) :
    adM (B.act x) (send V B M) = send V B (adM (V.act x) M) := by
  rw [send,LinearMap.comp_apply,LinearMap.comp_apply,ad_apply,B.comm_act_lc,ad_coords hV hm]

lemma cartan_star (hV : V.cT ≠ 0) (a : I) : (cartan U B a)ᴴ = cartan U B a := by
  rw [cartan,← send_star hV (U.cartan a),U.herm]

lemma send_linear (hV : V.cT ≠ 0) (hx : V.act x = U.linearH ω) :
    B.act x = ∑ a, (ω a:ℂ) • cartan U B a := by
  rw [B.act_eq_lc,← send_lc hV,← V.act_eq_lc,hx,RootBasis.linearH,map_sum]
  simp only [map_smul,cartan]

lemma raise_ad (hV : V.cT ≠ 0) (hx : V.act x = U.linearH ω) (j : J) :
    adM (B.act x) (raiseOp U B j) = (U.values ω j:ℂ) • raiseOp U B j := by
  rw [raiseOp,send_ad hV (U.root j),hx,U.linearH_eig,map_smul]

lemma lower_ad (hV : V.cT ≠ 0) (hx : V.act x = U.linearH ω) (j : J) :
    adM (B.act x) (raiseOp U B j)ᴴ = -(U.values ω j:ℂ) • (raiseOp U B j)ᴴ := by
  rw [raiseOp,← send_star hV (U.root j),send_ad hV (lieImage_star (U.root j)),hx]
  change send V B (adM (U.linearH ω) (U.F j)) = _
  rw [linearH_lower,map_smul]
  rfl

lemma send_span (hV : V.cT ≠ 0) {M : Submodule ℂ (One n)}
    (hc : ∀ a, cartan U B a ∈ M) (he : ∀ i, raiseOp U B i ∈ M)
    (hf : ∀ i, (raiseOp U B i)ᴴ ∈ M) : lieImage B ≤ M := by
  have ht (b : Fin N) : B.T b ∈ M := by
    have hh : send V B (V.T b) = B.T b := by
      have hg := send_lc (B:=B) hV (fun i => if b = i then 1 else 0)
      rwa [V.lc_single,B.lc_single,one_smul,one_smul] at hg
    have hv := congrArg (send V B) (U.spin_expansion b)
    simp only [map_smul,hh,map_add,map_sum] at hv
    rw [← inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hV) (B.T b),hv]
    refine M.smul_mem _ (M.add_mem (M.sum_mem fun a _ => M.smul_mem _ (hc a))
      (M.sum_mem fun j _ => M.add_mem (M.smul_mem _ (he j)) (M.smul_mem _ ?_)))
    rw [RootBrackets.F,send_star hV (U.root j)]
    exact hf j
  rintro _ ⟨z,rfl⟩
  rw [B.lc_apply]
  exact M.sum_mem fun b _ => M.smul_mem _ (ht b)

lemma matching {m : ℕ} {A : Rep G (Fin m)} {R : RootBasis A I J}
    (hV : V.cT ≠ 0) (h : Reduction.Matching R V U.H U.E) :
    Reduction.Matching R B (cartan U B) (raiseOp U B) := by
  refine ⟨fun a => ?_,fun i => ?_⟩
  · obtain ⟨z,hz,hz'⟩ := h.cartan a
    exact ⟨z,hz,by rw [cartan,← hz',send_lc hV]⟩
  obtain ⟨z,hz,hz'⟩ := h.positive i
  exact ⟨z,hz,by rw [raiseOp,← hz',send_lc hV]⟩

end Extreme
end Kpz.ThermalCurrent
