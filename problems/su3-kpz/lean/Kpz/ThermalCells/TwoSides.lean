import Kpz.ThermalCells.Balance
import Kpz.ThermalTransport.BondPair
import Kpz.ThermalTransport.Density
import Kpz.ThermalTransport.Momentum
import Kpz.ThermalState.Embedding
import Kpz.YangianEnergy.OpenCut

/-!
# The two contributions to a site derivative

Each site of a blocked chain contains several spin operators. An
individual spin need not commute with the bond even after adding
its translate. The derivative therefore uses two different bond
observables. Only the sum over a cell will be conserved.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalState Kpz.Yangian Kpz.Yangian.Periodic
open scoped InnerProductSpace Kronecker

namespace Kpz.ThermalTransport

variable {d m : ℕ} [NeZero d] {η : Bond d} {h : Two d} {β : ℝ}

def incoming (h : Two d) (q : One d) :=
  Complex.I • adM h ((1 : One d) ⊗ₖ q)

def outgoing (h : Two d) (q : One d) :=
  -Complex.I • adM h (q ⊗ₖ (1 : One d))

def bondMap (d : ℕ) [NeZero d] : Two d →ₗ[ℂ] Loc d where
  toFun := bondDensity
  map_add' A B := by
    apply Subtype.ext
    change emb 0 2 (toCfg (A+B)) = _
    rw [toCfg_add,emb_add]
    rfl
  map_smul' z A := by
    apply Subtype.ext
    change emb 0 2 (toCfg (z • A)) = _
    rw [toCfg_smul,emb_smul]
    rfl

lemma bondMap_left (q : One d) :
    bondMap d (q ⊗ₖ (1 : One d)) = spinDensity q := by
  apply Subtype.ext
  change emb 0 2 (toCfg _) = qv q 0
  rw [toCfg_kron_one,emb_loc]
  simp

lemma neighbors (η : Bond d) (b : ℤ) :
    η.HZ b 3 = padL d b 3 0 2 η.h + padL d b 3 1 2 η.h := by
  have he := η.HZ_shift 0 b 3
  have h₀ := Bond.padL_shift 0 b 3 0 2 η.h
  have h₁ := Bond.padL_shift 0 b 3 1 2 η.h
  simp only [zero_add] at he h₀ h₁
  rw [he,h₀,h₁,HZ_bonds η 2,Fin.sum_univ_two]
  rfl

lemma local_split (he : η.h = toCfg h) (q : One d) :
    Complex.I • η.Kloc (spinDensity q) =
      translate (-1) (bondDensity (incoming h q)) - bondDensity (outgoing h q) := by
  let b : ℤ := 0-1
  have hs (o : ℕ) (j : Fin 2) (ho : o+2 ≤ 3) (hj : (1:Fin 3).val = o+j.val) :
      adM (padL d b 3 o 2 η.h) (loc (1:Fin 3) q) =
        padL d b 3 o 2 (adM η.h (loc j q)) := by
    rw [Bond.loc_three_padL o ho j 1 hj b,ad_apply,ad_apply,map_sub,
      padL_mul ho,padL_mul ho]
  have hc : adM (η.HZ b 3) (loc (1:Fin 3) q) =
      padL d b 3 0 2 (adM η.h (loc 1 q)) + padL d b 3 1 2 (adM η.h (loc 0 q)) := by
    rw [neighbors,← hs 0 1 (by decide) rfl,← hs 1 0 (by decide) rfl,
      ad_apply,ad_apply,ad_apply,Matrix.add_mul,Matrix.mul_add]
    abel
  apply Subtype.ext
  change Complex.I • η.Kfun (qv q 0) =
    Sh (-1) (emb 0 2 (toCfg (incoming h q))) - emb 0 2 (toCfg (outgoing h q))
  rw [η.Kfun_eq (qv_mem 0) (b:=0-1) (L:=3) le_rfl (by norm_num),η.KΛ_eq_emb,
    Bond.toMat_three,← ad_apply,hc,emb_add,emb_padL (by decide),emb_padL (by decide),
    smul_add,Sh_emb,incoming,outgoing,toCfg_smul,toCfg_smul,emb_smul,emb_smul,
    ad_apply,ad_apply,ad_apply,ad_apply,he,toCfg_sub,toCfg_sub,toCfg_mul,toCfg_mul,
    toCfg_mul,toCfg_mul,toCfg_one_kron,toCfg_kron_one,neg_smul,sub_neg_eq_add]
  simp

namespace GibbsLimit

variable {f : One d} (G : GibbsLimit η β f)

def probe : Two d →ₗ[ℂ] G.form.H := G.form.embed.comp (bondMap d)

theorem probe_left (q : One d) :
    G.probe (q ⊗ₖ (1 : One d)) = G.form.embed (spinDensity q) := by
  rw [probe,LinearMap.comp_apply,bondMap_left]

theorem probe_mem (X : Two d) : G.probe X ∈ G.equilibrium.core := G.embed_local _

theorem spin_derivative (he : η.h = toCfg h) (q : One d) (t : ℝ) :
    HasDerivAt (fun s => G.equilibrium.U s (G.form.embed (spinDensity q)))
      (G.equilibrium.U t (G.equilibrium.T (-1) (G.probe (incoming h q)) -
        G.probe (outgoing h q))) t := by
  have hf := G.form.deriv (spinDensity q) t
  rw [← map_smul,local_split he,map_sub,← G.form.T_embed] at hf
  exact hf

end GibbsLimit
end Kpz.ThermalTransport
