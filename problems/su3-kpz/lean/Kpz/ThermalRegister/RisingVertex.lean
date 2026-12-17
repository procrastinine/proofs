import Kpz.ThermalRegister.RisingTrace
import Kpz.ThermalRegister.RisingSkew

/-!
# Uniform control of all sparse events for a quadratic vertex

A term in which a fresh site is also traced enjoys two powers of 1/s.
One comes from a commutator with a normalized generator, and the other
from the spin projection computed using the cubic trace identity.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent.Quadratic

open Sparse

variable {α τ : Type} [Fintype α] [DecidableEq α] [Fintype τ] [DecidableEq τ]
    {N d s n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}
    (P : Quadratic V α s h)

variable [NeZero d] [Nonempty α]
    {Y : Joint α d n} {D K u : ℝ} {i : Fin n}

def skewCost (V : Rep G (Fin d)) (h : ℝ) :=
  2 * N * ‖cubicMoment V h‖ * spinCost V h + (h/2)*partCost V h

def localRadius (V : Rep G (Fin d)) (h : ℝ) :=
  2 * ((4 * baseRadius V h) * (2*partCost V h))

lemma skewCost_nonneg (hv : 0 < V.cT) (hh : 0 < h) : 0 ≤ skewCost V h := by
  have ha := spinCost_pos hv hh
  have hb := partCost_one hv hh
  unfold skewCost
  positivity

lemma localRadius_ge (hv : 0 < V.cT) (hh : 0 < h) :
    4 * baseRadius V h ≤ localRadius V h := by
  unfold localRadius
  nlinarith [baseRadius_one V h,partCost_one hv hh]

omit [Nonempty α] in
lemma skew_trace (hk : SpinSkew V) (hf : (SU α i).Comm Y) (u : ℝ) (j : Bool) :
    (SU α i).ptr (skewProduct (P.partA u i) (thA i (P.scaled j)) Y) =
      amplitude V s h u • (∑ a, skewProduct
        (auxHom α _ (P.letter false a)) (auxHom α _ (P.letter j a)) Y) +
      constantPart s h j • (SU α i).ptr (adM (P.partA u i) Y) := by
  rw [P.vertex_sum,skew_linear,MU.ptr_add,MU.ptr_sum,MU.ptr_smul,Finset.smul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by rw [skew_monomial hf,P.project_gate hk,skew_smul]

lemma skew_one (hv : 0 < V.cT) (hs : 1 ≤ s)
    (hy : Growth (P.directions (Cfg d n)) (2*baseRadius V h) D K Y)
    (i : Fin n) (j : Bool) (a : Fin N) :
    Growth (P.directions (Cfg d n)) (2*baseRadius V h) (D+4*baseRadius V h)
      (2 * ((s:ℝ)⁻¹*(D*K)*spinCost V h)) (skewProduct
        (auxHom α _ (P.letter false a)) (auxHom α _ (P.letter j a)) Y) := by
  have h₁ := (P.differentiated hs hy false a).mul (P.letter_cost hv hs i j a).reg
  have h₂ := (P.differentiated hs hy j a).mul (P.letter_cost hv hs i false a).reg
  exact (h₁.sub h₂).mono (le_of_eq (by ring)) (le_of_eq (by ring))

lemma skew_cost (hv : 0 < V.cT) (hk : SpinSkew V) (hs : 1 ≤ s) (hu : (s:ℝ) ≤ u)
    (hy : Growth (P.directions (Cfg d n)) (2*baseRadius V h) D K Y)
    (hf : (SU α i).Comm Y) (j : Bool) :
    Growth (P.directions (Cfg d n)) (2*baseRadius V h) (D+4*baseRadius V h)
      (((s:ℝ)⁻¹)^2 * skewCost V h * (D+4*baseRadius V h)*K)
        ((SU α i).ptr (skewProduct (P.partA u i) (thA i (P.scaled j)) Y)) := by
  rw [P.skew_trace hk hf]
  have hD := hy.radius
  have hK := hy.nonneg
  have hT := spinCost_pos hv P.pos
  have hC := partCost_one hv P.pos
  have hA := baseRadius_pos V h
  have he := Growth.sum (s:=univ) hy.rate (by positivity)
    (fun a _ => P.skew_one hv hs hy i j a)
  have he' := (P.part_cost hv hs hu i).1.erase hy
  refine ((he.smul _).add (he'.smul _)).mono le_rfl ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  calc
    _ ≤ ((s:ℝ)⁻¹*‖cubicMoment V h‖) *
        (N * (2 * ((s:ℝ)⁻¹*((D+4*baseRadius V h)*K)*spinCost V h))) +
        ((s:ℝ)⁻¹*(h/2))*((s:ℝ)⁻¹*partCost V h*(D+4*baseRadius V h)*K) := by
      gcongr ?_ * (_ * (_ * (_ * (?_ * _) * _))) + ?_ * _
      · exact amplitude_bound V P.pos hs hu
      · linarith
      · exact shift_bound P.pos j
    _ = _ := by unfold skewCost; ring

lemma vertex_cost (hv : 0 < V.cT) (hk : SpinSkew V) (hs : 1 ≤ s) (hu : (s:ℝ) ≤ u)
    (i : Fin n) :
    VertexCosts (P.directions (Cfg d n)) (2*baseRadius V h) (s:ℝ)⁻¹ (P.gate u) i
      (4*baseRadius V h) (localRadius V h) (2*partCost V h) (2*skewCost V h) := by
  have hr := baseRadius_one V h
  have hq := localRadius_ge hv P.pos
  have hc := partCost_one hv P.pos
  have ht := skewCost_nonneg hv P.pos
  have ha := P.parts hs u i
  have hb : ((P.gate u).Rg i)ᴴ = P.partA u i - Complex.I • P.partB u i := by
    rw [ha,conjTranspose_add,conjTranspose_smul,P.partA_herm,P.partB_herm,
      Complex.star_def,Complex.conj_I,neg_smul,sub_eq_add_neg]
  obtain ⟨h₁,h₂⟩ := P.part_cost hv hs hu i
  refine ⟨ha.symm ▸ ?_,hb.symm ▸ ?_,by linarith,le_rfl,by positivity,
    _,_,ha,hb,?_⟩
  · exact (h₁.add (h₂.smul Complex.I)).mono le_rfl (by rw [Complex.norm_I]; linarith)
  · exact (h₁.sub (h₂.smul Complex.I)).mono le_rfl (by rw [Complex.norm_I]; linarith)
  intro D K Y hy hf
  rw [partB,skew_sub,MU.ptr_sub,MU.ptr_smul,MU.ptr_smul]
  have hD := hy.radius
  have hK := hy.nonneg
  have hA := P.skew_cost hv hk hs hu hy hf
  have hl := (hA false).nonneg
  refine (((hA false).smul _).sub ((hA true).smul _)).mono (by gcongr) ?_
  obtain ⟨_,h₃,_,h₄⟩ := scalar_bounds P.pos hs hu
  calc
    _ ≤ 2*(((s:ℝ)⁻¹)^2 * skewCost V h * (D+4*baseRadius V h)*K) := by
      rw [two_mul]
      exact add_le_add (mul_le_of_le_one_left hl h₃) (mul_le_of_le_one_left hl h₄)
    _ = ((s:ℝ)⁻¹)^2*(2*skewCost V h)*(D+4*baseRadius V h)*K := by ring
    _ ≤ _ := by
      gcongr
      nlinarith

def localRules (hv : 0 < V.cT) (hk : SpinSkew V) (hs : 1 ≤ s) (hu : (s:ℝ) ≤ u) :
    LocalRules (P.gate u) (localRadius V h)
      ((s:ℝ)⁻¹*(2*partCost V h + 2*skewCost V h + 1)) := by
  refine VertexCosts.localRules (fun n => P.directions (Cfg d n)) ?_
    (fun i => P.vertex_cost hv hk hs hu i)
  intro n X
  exact Growth.constant _ (by have := baseRadius_pos V h; positivity) le_rfl
    (norm_siteHom _ _) (fun _ => aux_site_comm _ _)

end Kpz.ThermalCurrent.Quadratic

