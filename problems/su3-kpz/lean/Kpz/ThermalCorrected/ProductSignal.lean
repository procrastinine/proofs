import Kpz.ThermalCorrected.ProductLower
import Kpz.ThermalCorrected.BondGrowth
import Kpz.ThermalOrder.ChainSignal

/-!
# A field on the physical sites of a current measurement

A local perturbation at the boundary affects the evolution of a
central bond only after a propagation time. Since the field acts
on the physical sites alone, the comparison of the two expectations
before this time costs just the error in the evolved operator.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n N r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {η : Bond d} {B β t v C ρ : ℝ}

open Weighted Kpz.ThermalCurrent

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {p q : One d} {k : ℝ} {H D W : M ι}

open Kpz.ThermalCorrected

theorem field_pair_control {b : Bool} {w : ℕ} {X : Joint α d (edges n+1)}
    (hp : pᴴ = p) (hx : InBall (endSite b (edges n)) (2*w) X)
    (hh : Xᴴ = X) (hb : ‖X‖ ≤ B) (J : Two d) (i j : Fin (edges n))
    (hj : Inside n (r+w) j)
    (hv : 0 < v) (hc : 4*‖η.h‖ ≤ v) (hB : 2*B ≤ v)
    (ht : 0 ≤ t) (hk : speedFor v*t ≤ r) :
    ‖gibbs (fieldMatrix η p α (edges n)) 1 (siteHom α _ (place i J) *
        evo (free η α (edges n)+X) t (siteHom α _ (place j J))) -
      gibbs (fieldEnergy η 0 p (edges n)) 1
        (place i J * evo (η.HZ 0 (edges n+1)) t (place j J))‖ ≤
      ‖toCfg J‖^2*(3/4)^r := by
  have hs : OnSites (univ.filter (fun y => (offset (endSite b (edges n)) y).natAbs ≤ 2*w)) X :=
    fun y hy => hx y (lt_of_not_ge fun h => hy (mem_filter.mpr ⟨mem_univ _,h⟩))
  have hsep (u : ℝ) : Commute X (siteHom α _ (probeAt η J j r u)) := by
    refine hs.commute_physical fun y hy => (probeAt_support η J j r u) y ?_
    have h := (mem_filter.mp hy).2
    unfold Inside at hj
    cases b <;> simp only [offset,endSite,ite_true,ite_false,Bool.false_eq_true,
      Fin.val_last,Fin.val_castSucc] at h ⊢ <;> omega
  have h₁ := evolution_of_separation hh hb J j (r:=r) (by unfold Inside at *; omega) hsep
    hv hc hB ht le_rfl hk
  rw [← gibbs_hom (siteHom α _) (fieldEnergy η 0 p (edges n)) _ 1,map_mul,
    fieldMatrix,← gibbs_sub,← mul_sub]
  refine (norm_gibbs_le _ _ _ (fieldMatrix_herm η hp _ _)).trans
    ((norm_mul_le _ _).trans ((mul_le_mul ((norm_siteHom _ _).trans (norm_place J i))
      h₁ (norm_nonneg _) (norm_nonneg _)).trans_eq ?_))
  ring

theorem tracks_product (G : GibbsLimit η 0 p) (hc : η.Conserves q)
    (hp : 0 < G.susceptibility q) (hq : qᴴ = q) :
    Tracks η q 1 (some p) (G.charge q hc hp).spectrum.symm (G.susceptibility q) := by
  intro B
  let v := max 1 (max (4*‖η.h‖) (2*B))
  have hv : 0 < v := zero_lt_one.trans_le (le_max_left ..)
  have hη : 4*‖η.h‖ ≤ v := (le_max_left ..).trans (le_max_right ..)
  have hb : 2*B ≤ v := (le_max_right ..).trans (le_max_right ..)
  obtain ⟨S,C,hs,hc',h⟩ := Kpz.ThermalOrder.chain_signal_close G hc hp hq (speedFor v)
  refine ⟨S,C,hs,hc',fun a ha => ?_⟩
  filter_upwards [h a ha] with r hr
  intro ι _ _ _ k T H K W hx ht htr
  have hf : FieldView η q p B r (r^a) k H K W := hx.weights
  obtain ⟨α,_,_,_,n,w,b,X,i,f,hX,hh,hB,hi,hcomm,rfl,rfl,rfl⟩ := hf
  refine Signal.map (hr hi.weaken (by rw [conjTranspose_add,free_herm,hh])
    (fieldMatrix_herm η G.real _ _) hcomm (index_star _ (density_star η hq) i)
    (fun l hl m hm t ht' hv' => ?_) k T ht htr) f
  simpa only [indexOp,density_eq] using
    field_pair_control G.real hX hh hB (density η q) (i l) (i m) (hi.inside m hm) hv hη hb ht' hv'

theorem product_response (G : GibbsLimit η 0 p) (hc : η.Conserves q)
    (hp : 0 < G.susceptibility q) (hq : qᴴ = q)
    (h : LargeWaves η q 1 (some p)) :
    FiniteResponse (G.charge q hc hp).spectrum.symm :=
  h.response_of_tracks G hc hp (tracks_product G hc hp hq)

end Kpz.ThermalTransport.FiniteRow
