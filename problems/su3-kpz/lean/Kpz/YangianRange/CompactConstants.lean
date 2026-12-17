import Kpz.YangianRange.CompactSeparation
import Kpz.LaxFamily.SuAlg

/-!
# Coordinates of a compact matrix algebra

The same trace formula for structure constants applies to any
subalgebra with the induced metric. In an adapted basis the
real adjoint action preserves no proper nonzero subspace.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range.Compact

open Kpz.Setting Block

variable {N d m n L r o : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

variable {K : Space d} {T : Fin n → One d}

def actionMatrix (T : Fin n → One d) (b : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => suF T b j i

namespace Frame

variable (h : Frame K T)
include h

lemma range_sum {X : One d} (hx : X ∈ K) : ∃ v, suEmb T v = X := by
  obtain ⟨v,hv⟩ := h.span _ hx
  exact ⟨v,by simpa only [suEmb_apply,Complex.coe_smul] using hv⟩

lemma sum_mem (v : Fin n → ℝ) : suEmb T v ∈ K := by
  rw [suEmb_apply]
  simp only [Complex.coe_smul]
  exact K.sum_mem (fun i _ => K.smul_mem _ (h.mem _))

variable [NeZero d]

lemma trace (i j : Fin n) : Matrix.trace (T i * T j) = if i=j then (1/2:ℂ) else 0 := by
  have hh := h.pair i j
  rw [ntr,Fintype.card_fin,metric] at hh
  have hd : (d:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  apply mul_left_cancel₀ (inv_ne_zero hd)
  rw [hh,mul_ite,mul_zero]
  push_cast
  rfl

lemma coeff (v : Fin n → ℝ) (a : Fin n) :
    2 * Matrix.trace (suEmb T v * T a) = (v a : ℂ) := by
  rw [suEmb_apply,Finset.sum_mul,Matrix.trace_sum]
  simp_rw [smul_mul_assoc,Matrix.trace_smul,h.trace,smul_eq_mul,mul_ite,mul_zero]
  rw [Finset.sum_ite_eq',ite_eq_left (mem_univ a)]
  ring

lemma injective : Function.Injective (suEmb T) := by
  intro x y e
  funext a
  apply Complex.ofReal_injective
  rw [← h.coeff x a,← h.coeff y a,e]

lemma generator (hk : Algebra K) (a b : Fin n) :
    rot (T a) (T b) = suEmb T (suF T a b) := by
  obtain ⟨v,hv⟩ := h.range_sum (hk.bracket _ (h.mem a) _ (h.mem b))
  have he : suF T a b = v := by
    funext i
    have hu := h.coeff v i
    rw [hv,rot_apply,ad_apply,smul_mul_assoc,Matrix.trace_smul,smul_eq_mul] at hu
    rw [suF,show (-2:ℂ) * Complex.I * _ = 2 * (-Complex.I *
        Matrix.trace ((T a * T b - T b * T a) * T i)) from by ring,hu,Complex.ofReal_re]
  rw [he,hv]

lemma action (hk : Algebra K) (a : Fin n) (v : Fin n → ℝ) :
    rot (T a) (suEmb T v) = suEmb T (actionMatrix T a *ᵥ v) := by
  rw [suEmb_apply,map_sum]
  simp only [map_smul,h.generator hk]
  simp only [Complex.coe_smul,← map_smul (suEmb T),← map_sum (suEmb T)]
  apply congrArg (suEmb T)
  funext i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,actionMatrix,
    of_apply,mul_comm]

lemma stable (hk : Algebra K) {S : Submodule ℝ (Fin n → ℝ)}
    (hs : ∀ a, ∀ v ∈ S, actionMatrix T a *ᵥ v ∈ S) :
    Stable K (S.map (suEmb T)) where
  sub := by
    rintro X ⟨v,_,rfl⟩
    exact h.sum_mem _
  fixed := by
    rintro X hx Y ⟨v,hv,rfl⟩
    obtain ⟨w,rfl⟩ := h.range_sum hx
    rw [rot_skew,suEmb_apply w,map_sum]
    simp only [map_smul]
    simp only [rot_skew (suEmb T v),h.action hk,Complex.coe_smul]
    exact (S.map _).neg_mem ((S.map _).sum_mem fun i _ => (S.map _).smul_mem _
      ((S.map _).neg_mem ⟨_,hs i v hv,rfl⟩))

lemma simple (hk : Algebra K) (hv : ∀ a, V.T a ∈ K) (S : Submodule ℝ (Fin n → ℝ))
    (hs : ∀ a, ∀ v ∈ S, actionMatrix T a *ᵥ v ∈ S) : S = ⊥ ∨ S = ⊤ := by
  rcases hk.simple hv (h.stable hk hs) with hb | ht
  · left
    apply bot_unique
    intro v hvs
    have he : suEmb T v ∈ S.map (suEmb T) := ⟨v,hvs,rfl⟩
    rw [hb,Submodule.mem_bot] at he
    exact (Submodule.mem_bot ℝ).mpr (h.injective (he.trans (map_zero _).symm))
  right
  apply top_unique
  intro v _
  obtain ⟨w,hw,e⟩ := show suEmb T v ∈ S.map (suEmb T) by rw [ht]; exact h.sum_mem _
  exact h.injective e ▸ hw

end Frame
end Kpz.Yangian.Range.Compact
