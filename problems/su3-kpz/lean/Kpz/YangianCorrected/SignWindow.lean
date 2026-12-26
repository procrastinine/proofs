import Kpz.YangianCorrected.RotorSign
import Kpz.YangianCorrected.SpinParity
import Kpz.YangianCorrected.RotorFrame

/-!
# The central sign on a window

Passing the extra register through a string of doublets flips it once
per doublet. Thus on a window of one parity the effect is a single fixed
power of the flip, independently of the chart.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile
open Kpz.Profile.Scatter (hs_smul hs_mul_left hs_mul_right hs_adjoint hs_sub)
open scoped Matrix.Norms.L2Operator Kronecker IsMulCommutative
namespace Kpz.Yangian.Corrected
open Fundamental Strings
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K δ C ε : ℝ} {α ω ν : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype ω] [DecidableEq ω] [Fintype ν] [DecidableEq ν]

namespace Rotor

theorem sign_ribbon (K : ℝ) (l : Sites ω) :
    (sign K).ribbon l = auxHom (Fin 2) _ (flip ^ l.length) := by
  rw [ribbon]
  induction l with
  | nil => simp [along]
  | cons x l ih =>
    obtain ⟨i,b,u⟩ := x
    cases b
    · rw [along,ih,sign_at,flatten_scalar,amplify_first,List.length_cons,pow_succ,map_mul]
    · rw [along,ih,sign_at,flatten_scalar,amplify_first,List.length_cons,pow_succ',map_mul]

end Rotor

namespace StringAtlas
open Rotor
variable {S J : Triple (Mat ω)} {W : StringAtlas S J}

theorem length_sites (W : StringAtlas S J) (e : W.atlas.E) :
    (W.sites e).length = Fintype.card (W.atlas.chart e).κ := by
  have hu : ((W.sites e).map Prod.fst).toFinset = univ := by ext x; simp [W.full e x]
  rw [← Finset.card_univ,← hu,List.toFinset_card_of_nodup (W.nodup e),List.length_map]

theorem follows_sign (W : StringAtlas S J) (K C : ℝ) {n : ℕ} (hp : Spin.Pure S n) :
    W.Follows (Rotor.sign K) C 0 (auxHom (Fin 2) ω (Rotor.flip^n)) := by
  refine ⟨(Probe.aux_bound _).trans (flip_pow_norm _),fun e => ⟨1,by simp,?_⟩⟩
  rw [sign_ribbon,length_sites,one_smul,mul_zero]
  by_cases h : W.q e = 0
  · simp [h]
  have hh := hp.chart W.atlas e h
  rw [auxHom_apply,auxHom_apply,← mul_kronecker_mul,← mul_kronecker_mul,mul_one,one_mul,
    Matrix.one_mul,Matrix.mul_one,flip_pow,flip_pow]
  simp only [hh,sub_self,norm_zero,le_refl]

/-- Adding the register to a window matrix. -/
def mark (U : PairM α ω) (n : ℕ) : PairM (α × Fin 2) ω :=
  extendStar ω (auxStar α (Fin 2)) U * auxHom (α × Fin 2) ω (siteHom α (Fin 2) (Rotor.flip^n))

theorem Follows.doubled {G : Rotor α K δ} {U : PairM α ω} (hu : W.Follows G C ε U)
    {n : ℕ} (hp : Spin.Pure S n) (hC : 0 ≤ C) (hδ : 0 ≤ δ) (he : 0 ≤ ε) :
    W.Follows (G.doubled hδ) C ε (mark U n) := by
  have h := hu.combine (W.follows_sign K C hp) hC hδ le_rfl he le_rfl
  rw [add_zero ε,extendRect_square,extendRect_square,extendStar_aux] at h
  have hc {u v : ℝ} {D : Rotor (α × Fin 2) K u} (e : u = v) (hh : W.Follows D C ε (mark U n)) :
      W.Follows (e ▸ D : Rotor (α × Fin 2) K v) C ε (mark U n) := by subst v; exact hh
  exact hc (add_zero δ) h

end StringAtlas
end Kpz.Yangian.Corrected
