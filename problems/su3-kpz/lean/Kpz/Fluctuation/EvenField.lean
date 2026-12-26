import Kpz.Fluctuation.LinearProbe

/-!
# Symmetry of the two-time covariance

The exact finite-scale charge response is even in time. In the
fluctuation limit this says that evolution paired between linear
probes is symmetric, including probes of different colours.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

open Kpz.Transport Kpz.Fibre Kpz.Profile.Cut Kpz.ZeroMomentum

variable {q : Mat (Fin d)} {b : ℕ → ℤ} {t : ℝ} {X Y : ℕ → Hs d}

open UniformSpace

open Kpz.ModeExclusion.Quantum

variable {Z : ℕ → Hs d} {F : Window d L}

variable {A B : Operator d}

open MeasureTheory WeakDual
open scoped IsMulCommutative ENNReal CompactlySupported

variable {V : Space d ≃ₗᵢ[ℂ] Space d}

variable {M : ℕ → ℕ} (hb : Located b) (hL : Sized L)

variable {c : ℕ → ℤ} {r : Mat (Fin d)} {v w : Space d}

lemma even_pair (hd : 2 ≤ d) (hr : rᴴ = r) (hr' : trace r = 0)
    (hh : qᴴ = q) (ht : trace q = 0) (x y : ℤ) (t : ℝ) :
    ⟪qv r x,U t (qv q y)⟫_ℂ = ⟪U t (qv r x),qv q y⟫_ℂ := by
  by_cases hq : q = 0
  · subst q
    simp [qv,loc_zero,emb_zero]
  rw [(swapBond d).inner_U_left,Nonlinear.mixed hd hh hq ht hr hr',
    Nonlinear.mixed hd hh hq ht hr hr',ct_neg]

lemma even_block (hd : 2 ≤ d) (hr : rᴴ = r) (hr' : trace r = 0)
    (hh : qᴴ = q) (ht : trace q = 0) (b c : ℕ → ℤ) (L R : ℕ → ℕ) (t : ℝ) (N : ℕ) :
    ⟪field r b L N,physical d t N (field q c R N)⟫_ℂ =
    ⟪physical d t N (field r b L N),field q c R N⟫_ℂ := by
  simp only [field,physical,qL,map_smul,map_sum,inner_smul_left,inner_smul_right,
    sum_inner,inner_sum,even_pair hd hr hr' hh ht]

lemma even_linear (hd : 2 ≤ d) (hc : Located c) (hR : Sized R)
    (hr : rᴴ = r) (hr' : trace r = 0) (hh : qᴴ = q) (ht : trace q = 0) (t : ℝ) :
    ⟪linearField hb hL hr',flow hd t (linearField hc hR ht)⟫_ℂ =
    ⟪flow hd t (linearField hb hL hr'),linearField hc hR ht⟫_ℂ := by
  have h₁ := strong_field hb hL hr'
  have h₂ := strong_field hc hR ht
  rw [flow_apply,flow_apply,linearField,linearField,evolution_vec,evolution_vec]
  exact tendsto_nhds_unique ((h₁.vec_inner (physical_strong hd t h₂)).congr
    (even_block hd hr hr' hh ht _ _ _ _ _)) ((physical_strong hd t h₁).vec_inner h₂)

theorem LinearProbe.symmetric (hd : 2 ≤ d) (hv : LinearProbe v) (hw : LinearProbe w)
    (t : ℝ) : ⟪v,flow hd t w⟫_ℂ = ⟪flow hd t v,w⟫_ℂ := by
  obtain ⟨b,L,hb,_,l,rfl⟩ := hv
  obtain ⟨c,R,hc,_,m,rfl⟩ := hw
  induction l with
  | nil => simp [Pulse.sumField_nil]
  | cons p l ih =>
    rw [Pulse.sumField_cons,map_add,inner_add_left,inner_add_left,ih]
    congr 1
    clear ih
    induction m with
    | nil => simp [Pulse.sumField_nil]
    | cons q m ih =>
      rw [Pulse.sumField_cons,map_add,inner_add_right,inner_add_right,ih]
      exact congrArg (fun z => z+_)
        (even_linear hb ⟨_,p.scales⟩ hd hc ⟨_,q.scales⟩ p.herm (trace_zero p.centered)
          q.herm (trace_zero q.centered) t)

theorem LinearProbe.distance_symm (hd : 2 ≤ d) (hv : LinearProbe v) (hw : LinearProbe w)
    (t : ℝ) : ‖flow hd t w - v‖^2 = ‖flow hd t v - w‖^2 := by
  rw [norm_sub_rev _ v,norm_sub_sq (𝕜:=ℂ),norm_sub_sq (𝕜:=ℂ),LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map,hv.symmetric hd hw]

end Kpz.Fluctuation
