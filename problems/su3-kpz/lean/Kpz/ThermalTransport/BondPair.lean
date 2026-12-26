import Kpz.ThermalState.Measurement
import Kpz.ThermalTransport.Volume
import Kpz.ThermalTransport.Representation

/-!
# Infinite-volume correlations of bond observables

The two-time connected correlation is constructed from the
infinite-chain Gibbs representation. We compare it with a bulk
measurement on one fixed interior interval. This construction
does not use the ordered-pair identity.
-/

noncomputable section

open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting Kpz.Singlet
open Kpz.Rows Kpz.Yangian Kpz.ThermalState
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport

variable {d n m o r : ℕ} [NeZero d] {η : Bond d} {t K β C ρ M : ℝ}

/-- A two-site density at the origin. -/
def bondDensity (X : Two d) : Loc d :=
  ⟨emb 0 2 (toCfg X),mem_Loc_of_mem (emb_mem 0 (toCfg X))⟩

theorem inBox_bond (X : Two d) (x : ℤ) (i : Fin (edges n)) (hi : (i.val:ℤ) = (n:ℤ)+1+x) :
    inBox n 0 (translate x (bondDensity X)) = place i X := by
  rw [place_apply,← Bond.padL_shift 0 (-(n+1:ℤ)),padL_apply]
  change toMat (0-(n+1:ℤ)) (edges n+1) (Sh x (emb 0 2 (toCfg X))) = _
  rw [Sh_emb,show 0 + -(n+1:ℤ) + (i.val:ℤ) = 0+x by omega,sub_eq_add_neg]

theorem inBox_origin (X : Two d) :
    inBox n 0 (bondDensity X) = place (middle n) X := by
  have hz : translate 0 (bondDensity X) = bondDensity X := Subtype.ext (Sh_zero _)
  rw [← hz,inBox_bond X 0 (middle n) (by simp [middle])]

lemma openPair_eq (η : Bond d) (β t : ℝ) (X W : Two d) (hx : Xᴴ = X)
    (x : ℤ) (b : Fin (edges n)) (hb : (b.val:ℤ) = (n:ℤ)+1+x) :
    openPair η β n (bondDensity X) (translate x (bondDensity W)) t =
      connected (bondEnergy η (univ : Finset (Fin (edges n)))) β (place (middle n) X)
        (evo (bondEnergy η (univ : Finset (Fin (edges n)))) t (place b W)) := by
  rw [openPair,covariance,inBox_bond W x b hb,inBox_origin,place_star,hx,chainH,HZ_all]

theorem fieldPair_eq (η : Bond d) (β t : ℝ) (f : Kpz.Yangian.One d) (X W : Two d) (hx : Xᴴ = X)
    (x : ℤ) (b : Fin (edges n)) (hb : (b.val:ℤ) = (n:ℤ)+1+x) :
    fieldPair η β f n (bondDensity X) (translate x (bondDensity W)) t =
      connected (fieldEnergy η β f (edges n)) 1 (place (middle n) X) (evo (chainH η n) t (place b W)) := by
  rw [fieldPair,covariance,inBox_bond W x b hb,inBox_origin,place_star,hx]

namespace GibbsLimit

variable {f : Kpz.Yangian.One d} (G : GibbsLimit η β f)

def bondPair (X W : Two d) (t : ℝ) (x : ℤ) :=
  ⟪G.form.embed (bondDensity X),G.form.T x (G.form.U t (G.form.embed (bondDensity W)))⟫_ℂ

/-- The correlations of the open chains in the state with a field converge to those of the infinite chain. -/
theorem tendsto_fieldPair (X W : Two d) (t : ℝ) (x : ℤ) :
    Tendsto (fun n => fieldPair η β f n (bondDensity X) (translate x (bondDensity W)) t)
      atTop (𝓝 (G.bondPair X W t x)) := by
  rw [bondPair,G.form.commute,G.form.T_embed]
  exact G.tendsto_field_pair ..

theorem tendsto_bondPair (G : GibbsLimit η β) (X W : Two d) (t : ℝ) (x : ℤ) :
    Tendsto (fun n => openPair η β n (bondDensity X) (translate x (bondDensity W)) t)
      atTop (𝓝 (G.bondPair X W t x)) := by
  simpa only [fieldPair_zero] using G.tendsto_fieldPair X W t x

theorem fieldPair_measurement (B : Buffer M) (hβ : correctionBound η β ≤ M)
    (hc : 2*B.change ≤ C) (hq : 3/4 ≤ ρ) (hq' : B.q⁻¹ ≤ ρ) (X W : Two d)
    (hx : Xᴴ = X) (i j : Fin m) (hl : 1+r ≤ j.val) (hr : j.val+(1+r) ≤ m)
    (hk : 0 < K) (hK : 4*‖η.h‖ ≤ K) (ht : 0 ≤ t) (hv : speedFor K*t ≤ r) :
    ‖G.bondPair X W t ((j.val:ℤ)-i.val) - fieldProbe η β f X W i j r t‖ ≤
      (4+3*C)*‖toCfg X‖*‖toCfg W‖*ρ^r := by
  refine le_of_tendsto ((G.tendsto_fieldPair X W t _).sub_const _).norm ?_
  filter_upwards [eventually_ge_atTop (m+3*r+2)] with n hn
  let o := n+1-i.val
  let b : Fin (edges n) := ⟨o+j.val,by unfold edges o; omega⟩
  have hb : (b.val:ℤ) = (n:ℤ)+1+((j.val:ℤ)-i.val) := by dsimp [b,o]; omega
  rw [fieldPair_eq η β t f X W hx _ b hb,chainH,HZ_all]
  exact open_field_measurement G.conserved G.real B hβ hc hq hq' X W i j (middle n) b (o:=o)
    (by simp only [middle,o]; omega) rfl (by dsimp [o]; omega)
    (by unfold edges o; omega) hl hr hk hK ht hv

theorem bondPair_measurement (G : GibbsLimit η β) (B : Buffer M) (hβ : correctionBound η β ≤ M)
    (hc : 2*B.change ≤ C) (hq : 3/4 ≤ ρ) (hq' : B.q⁻¹ ≤ ρ) (X W : Two d)
    (hx : Xᴴ = X) (i j : Fin m) (hl : 1+r ≤ j.val) (hr : j.val+(1+r) ≤ m)
    (hk : 0 < K) (hK : 4*‖η.h‖ ≤ K) (ht : 0 ≤ t) (hv : speedFor K*t ≤ r) :
    ‖G.bondPair X W t ((j.val:ℤ)-i.val) - bulkProbe η β X W i j r t‖ ≤
      (4+3*C)*‖toCfg X‖*‖toCfg W‖*ρ^r := by
  simpa only [fieldProbe_zero] using
    G.fieldPair_measurement B hβ hc hq hq' X W hx i j hl hr hk hK ht hv

end GibbsLimit
end Kpz.ThermalTransport
