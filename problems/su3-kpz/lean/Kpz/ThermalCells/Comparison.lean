import Kpz.ThermalCells.PeriodicCone
import Kpz.ThermalTransport.BondPair
import Kpz.YangianEnergy.SeamDecay

/-!
# Interior correlation estimates for a Gibbs state on a ring

One set of constants controls both open and periodic intervals
at any fixed finite inverse temperature. It depends only on the
bond interaction, the on-site dimension and the temperature.
-/

noncomputable section

open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting Kpz.Singlet
open Kpz.Rows Kpz.ThermalState Kpz.ThermalTransport
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator

namespace Kpz.Yangian.Periodic

variable {d n m o r : ℕ} [NeZero d] {h : Two d} {hh : hᴴ = h} {β t : ℝ}

structure Comparison (hh : hᴴ = h) (β : ℝ) where
  M : ℝ
  B : Buffer M
  static : correctionBound (openBond hh) β ≤ M
  half : correctionBound (openBond hh) (β/2) ≤ M
  K : ℝ
  pos : 0 < K
  cost : 4*‖h‖ ≤ K
  C : ℝ
  change : 2*B.change ≤ C
  ρ : ℝ
  lower : 3/4 ≤ ρ
  buffer : B.q⁻¹ ≤ ρ
  upper : ρ < 1
  inside : ∀ {f : One d}, (openBond hh).Conserves f → fᴴ = f →
    ∀ {n m o r : ℕ} (hL : 4 ≤ n+1),
    3*r+2 ≤ o → o+m+(3*r+1) ≤ n →
    FieldWindowError (openBond hh) β f (ringEnergy hL h β f) o m (C*ρ^r)

namespace Comparison

theorem exists_comparison (hh : hᴴ = h) (β : ℝ) : Nonempty (Comparison hh β) := by
  let η := openBond hh
  let M := max (correctionBound η β) (correctionBound η (β/2))
  have hβ : correctionBound η β ≤ M := le_max_left ..
  obtain ⟨B⟩ := buffer_exists ((one_le_correctionBound η β).trans hβ)
  obtain ⟨C,σ,hc,hσ,hs,he⟩ := seam_uniform_field d ‖h‖ |β| (norm_nonneg _)
  let ρ := max (3/4) (max B.q⁻¹ σ)
  have hr : σ ≤ ρ := (le_max_right ..).trans (le_max_right ..)
  have hq : B.q⁻¹ ≤ ρ := (le_max_left ..).trans (le_max_right ..)
  have hl : ρ < 1 := max_lt (by norm_num) (max_lt (inv_lt_one_of_one_lt₀ B.rate) hs)
  refine ⟨⟨M,B,hβ,le_max_right ..,4*‖h‖+1,by positivity,by linarith,
    C+2*B.change,by linarith,ρ,le_max_left ..,hq,hl,?_⟩⟩
  intro f hf hf' n m o r hL hl hr' A
  let X := padL d 0 (n+1) o (m+1) A
  have hp : Before (n+1-r) X := Before.weaken (pad_before A) (by omega)
  have ha : After r X := After.weaken (pad_after A) (by omega)
  have hx : ‖X‖ ≤ ‖A‖ := Kpz.Experiment.norm_padL_le (by omega) _ _
  have ht := he hh le_rfl le_rfl hf hf' hL hp ha
  have hu := FieldWindowError.chain hf hf' B hβ hl hr' A
  have hc' := B.change_pos
  have hq' := B.qpos
  rw [add_mul,add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (gibbs (fieldEnergy η β f n) 1 X) _).trans (add_le_add (ht.trans ?_) (hu.trans ?_))
  · gcongr
  gcongr

variable (D : Comparison hh β)

theorem chain_cost : 4*‖(openBond hh).h‖ ≤ D.K :=
  (mul_le_mul_of_nonneg_left (toCfg_norm h) (by norm_num : (0:ℝ) ≤ 4)).trans D.cost

theorem nonneg : 0 ≤ D.C := (by have := D.B.change_pos; positivity : 0 ≤ 2*D.B.change).trans D.change

theorem rate_pos : 0 < D.ρ := lt_of_lt_of_le (by norm_num) D.lower

variable {f : One d}

theorem measured (hf : (openBond hh).Conserves f) (hf' : fᴴ = f)
    (hL : 4 ≤ n+1) (X W : Two d) (i j : Fin m) (a b : Fin n)
    (ha : a.val = o+i.val) (hb : b.val = o+j.val)
    (ho : 3*r+2 ≤ o) (hp : o+m+(3*r+1) ≤ n)
    (hl : 1+r ≤ j.val) (hr : j.val+(1+r) ≤ m)
    (ht : 0 ≤ t) (hv : speedFor D.K*t ≤ r) :
    ‖connected (ringEnergy hL h β f) 1 (link hL X a.castSucc)
        (evo (hamiltonian hL h) t (link hL W b.castSucc)) -
      fieldProbe (openBond hh) β f X W i j r t‖ ≤
        (4+3*D.C)*‖toCfg X‖*‖toCfg W‖*D.ρ^r := by
  rw [link_open,link_open]
  refine (D.inside hf hf' hL ho hp).dynamic hf hf' (ringEnergy_herm hL hh β hf')
     D.nonneg D.lower X W i j a b
    (by omega) ha hb hl hr hv ?_
  exact truncate_time hL hh (supported_place W b) D.pos D.cost
    (by simp only [Fin.val_castSucc]; omega) (by simp only [Fin.val_castSucc]; omega) ht

theorem measurement_error (G : GibbsLimit (openBond hh) β f) (hL : 4 ≤ n+1)
    (X W : Two d) (hx : Xᴴ=X) (a b : Fin n)
    (ha : 4*r+4 ≤ a.val) (hb : 4*r+4 ≤ b.val)
    (ha' : a.val + (4*r+4) ≤ n) (hb' : b.val + (4*r+4) ≤ n)
    (ht : 0 ≤ t) (hv : speedFor D.K*t ≤ r) :
    ‖connected (ringEnergy hL h β f) 1 (link hL X a.castSucc)
        (evo (hamiltonian hL h) t (link hL W b.castSucc)) -
      G.bondPair X W t ((b.val:ℤ)-a.val)‖ ≤
        2*((4+3*D.C)*‖toCfg X‖*‖toCfg W‖)*D.ρ^r := by
  let o := 3*r+2
  let m := n-2*o
  let i : Fin m := ⟨a.val-o,by unfold m o; omega⟩
  let j : Fin m := ⟨b.val-o,by unfold m o; omega⟩
  have he : (b.val:ℤ)-a.val = (j.val:ℤ)-i.val := by simp only [i,j,o]; omega
  have hl : 1+r ≤ j.val := by simp only [j,o]; omega
  have hr : j.val+(1+r) ≤ m := by simp only [j,m,o]; omega
  have h₁ := D.measured (o:=o) G.conserved G.real hL X W i j a b (by simp only [i,o]; omega)
    (by simp only [j,o]; omega) le_rfl (by unfold m o;omega) hl hr ht hv
  have h₂ := G.fieldPair_measurement D.B D.static D.change D.lower D.buffer X W hx
    i j hl hr D.pos D.chain_cost ht hv
  rw [he,mul_assoc 2,two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (fieldProbe _ _ _ _ _ _ _ _ _) _).trans
    (add_le_add h₁ ?_)
  rw [norm_sub_rev]
  exact h₂

end Comparison
end Kpz.Yangian.Periodic
