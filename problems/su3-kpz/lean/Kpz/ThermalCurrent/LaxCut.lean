import Kpz.ThermalCurrent.Applications
import Kpz.ThermalTransport.FreshRun
import Kpz.Profile.WaveSymmetric
import Kpz.Rows.ChargeLax

/-!
# Physical rows at nonzero temperature for two-eigenvalue Lax families

For a fixed auxiliary width and any real rapidity the tracial sector
chain supplies the absorption needed for a thermal cut. In particular
this constructs the row and transported charge by actual sweeps in
the permutation and exterior-power chains. The convergence rates here
can depend on the individual gate.
-/

noncomputable section

open Filter Topology Matrix

namespace Kpz.ThermalCurrent

open Kpz.ThermalTransport Kpz.ThermalState Kpz.Yangian Kpz.Lax Kpz.LaxFamily
  Kpz.Setting Kpz.CurrentBound Kpz.Rows Kpz.Profile

variable {N d s : ℕ} [NeZero d] {η : Bond d} {β : ℝ}
    {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {q : One d} {G : GibbsLimit η β}

/-- The realization specifies the actual unitary matrix used in the
finite sweeps and the spin carried by its register. -/
structure Realizes (R : Gate α d) (Q : Matrix α α ℂ) (C : G.PhysicalCut q) : Prop where
  isometry : ∀ x, ‖C.T x‖ = ‖x‖
  action : ∀ a, Tendsto (fun n => G.form.embed (finiteSweep R a n))
    atTop (𝓝 (C.T (G.form.embed a)))
  spin : Tendsto (fun n => (((Real.sqrt (G.susceptibility q))⁻¹:ℝ):ℂ) •
    G.form.embed (finiteRegister R Q n)) atTop (𝓝 C.b)

omit [Nonempty α] in
/-- The physical thermal cut is unique, even if constructed using
different approximations of the boundary perturbations. -/
theorem Realizes.unique {R : Gate α d} {Q : Matrix α α ℂ} {C C' : G.PhysicalCut q}
    (h : Realizes R Q C) (h' : Realizes R Q C') : C = C' := by
  have hb := tendsto_nhds_unique h.spin h'.spin
  have hT : C.T = C'.T := by
    refine ContinuousLinearMap.ext fun x => DenseRange.induction_on G.form.dense x
      (isClosed_eq C.T.continuous C'.T.continuous) (fun a => ?_)
    exact tendsto_nhds_unique (h.action a) (h'.action a)
  cases C with
  | mk A ha =>
    cases C' with
    | mk A' ha' =>
      cases A
      cases A'
      simp only at hb hT
      subst_vars
      rfl

/-- An interval identity with bounded one-site end terms and tracial
absorption suffice for a thermal isometry, even without specifying a
spin or assuming a multiplicity-free sector decomposition. -/
theorem thermal_row (G : GibbsLimit η β) {R : Gate α d}
    (T : Train η R) {C c L : ℝ} (ha : R.Absorbs C c L) (hc : 0 < c) (hL : 0 < L) :
    ∃ A : G.Row R, (∀ x, ‖A.op x‖ = ‖x‖) ∧
      (∀ t, A.op * G.form.U t = G.form.U t * A.op) ∧
      (∀ m v, G.form.T m (A.op v) = A.op (G.form.T m v)) ∧
      (∀ a, Tendsto (fun n => G.form.embed (finiteSweep R a n)) atTop
        (𝓝 (A.op (G.form.embed a)))) := by
  have h := (fresh_of_absorbs η β ha hc hL).buffered
  obtain ⟨A⟩ := (h.sweepLimit T G).row
  exact ⟨A,h.isometry T G A,h.time T A,A.spatial,A.finite_limit⟩

/-- In the presence of a conserved charge the same row gives the
strongly convergent charge insertion and the flux identity. -/
theorem thermal_cut (G : GibbsLimit η β) {R : Gate α d}
    (T : Train η R) {C c L : ℝ} (ha : R.Absorbs C c L) (hc : 0 < c) (hL : 0 < L)
    {Q : Matrix α α ℂ} (hη : η.Conserves q) (hp : 0 < G.susceptibility q)
    (hg : Commute R.R (auxHom α (Fin d) Q + siteHom α (Fin d) q)) :
    ∃! D : G.PhysicalCut q, Realizes R Q D := by
  obtain ⟨D,h₁,h₂,h₃⟩ := (fresh_of_absorbs η β ha hc hL).physicalCut T G hη hp hg
  have h : Realizes R Q D := ⟨h₁,h₂,h₃⟩
  exact ⟨D,h,fun _ h' => h'.unique h⟩

variable {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type}
  [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] {F : LaxData S ι}

/-- Both orientations are absorbed at any real rapidity. -/
theorem lax_absorption [Nonempty (ι s)] (h1 : F.R1) (h5 : F.R5) (hs : 1 ≤ s) (u : ℝ) :
    ∃ L : ℝ, 0 < L ∧
      (laxGate F h1 s hs u).Absorbs (Real.sqrt 2) (Real.log 2/2) L ∧
      (inverseGate (laxGate F h1 s hs u)).Absorbs (Real.sqrt 2) (Real.log 2/2) L := by
  obtain ⟨_,A,hA⟩ := h5
  obtain ⟨P,_,m,hm0,hm,hsup,hM⟩ := hA s hs
  have ha := (hm 0).trans (hM 0)
  refine ⟨_,?_,real_rapidity_absorption h1 hs u P m hm0 hm hsup hM⟩
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num)
    (div_nonneg ha (sq_nonneg _))) one_pos

/-- A fixed row works for every unperturbed Gibbs state of this bond.
Only the two-eigenvalue and Sutherland identities and the sector
estimate are used. -/
theorem lax_cut [Nonempty (ι s)] (G : GibbsLimit η β) (he : η.h = toCfg S.h)
    (h1 : F.R1) (h2 : F.R2) (h5 : F.R5) (hs : 1 ≤ s) (u : ℝ)
    {v : Fin N → ℝ} (hv : S.V.act v ≠ 0) :
    ∃ C : G.PhysicalCut (S.V.act v),
      Realizes (laxGate F h1 s hs u) ((F.aux s).act v) C := by
  obtain ⟨L,hL,ha,_⟩ := lax_absorption h1 h5 hs u
  have hg := suthGate_lax F h1 h2 hs u
  have ht : SuthGate (laxGate F h1 s hs u) η := by
    refine ⟨?_,hg.real_part,hg.site_trace⟩
    obtain ⟨M,w,hm,h⟩ := hg.sutherland
    exact ⟨M,w,he.trans hm,h⟩
  obtain ⟨C,hc,hb,hq⟩ := cut_of_absorbs G ht ha
    (half_pos (Real.log_pos (by norm_num : (1:ℝ)<2))) hL
    (invariant_conserves he S.h_inv v) (G.susceptibility_positive _ (S.V.trace_act v) hv)
    (chargeGate_lax F h1 hs u v).comm
  exact ⟨C,hc,hb,hq⟩

omit [NeZero d] in
theorem auxiliary_act (hS : IsDefiningSU S) (v : Fin N → ℝ) :
    (symAux S hS s).act v = QA s (S.V.act v) := by
  rw [Rep.act,QA,Rep.act,QLin.Q_sum]
  simp_rw [QLin.Q_smul]
  rfl

/-- The actual symmetric-power sweep of the swap chain yields a
thermal isometry and its cut, at every width, rapidity and finite
inverse temperature. -/
theorem permutation_cut (hd : 2 ≤ d) (hh : q.IsHermitian) (ht : trace q = 0) (hn : q ≠ 0)
    (β : ℝ) (hs : 1 ≤ s) (u : ℝ) :
    ∃ C : (GibbsLimit.canonical (swapBond d) β).PhysicalCut q,
      Realizes (symGate s u) (QA s q) C := by
  obtain ⟨S,hS,hP,_⟩ := permutation_exists hd
  obtain ⟨v,rfl⟩ := Profile.Scatter.exists_site_charge hS hh ht
  have he : (swapBond d).h = toCfg S.h := by rw [hP,toCfg_swapM,swapBond_h]
  rw [← perm_gate_eq hS s hs u,← auxiliary_act hS v]
  exact lax_cut _ he (perm_R1 hS) (perm_R2 hS hP) (perm_R5 hS) hs u hn

omit [Nonempty α] in
lemma realize_eq {R : Gate α d} {Q : Matrix α α ℂ} {q' : One d}
    (he : q = q') (h : ∃ C : G.PhysicalCut q, Realizes R Q C) :
    ∃ C : G.PhysicalCut q', Realizes R Q C := by
  subst q'
  exact h

variable {n a : ℕ} [NeZero n]

/-- The exterior-power chain with any enumeration of its subsets.
The register is a symmetric power of the defining representation
and the matrix of the gate is given without Lie basis coordinates. -/
theorem exterior_cut (w : Fin n ≃ WIdx d a) (ha : 1 ≤ a) (had : a+1 ≤ d)
    (hh : q.IsHermitian) (ht : trace q = 0) (hn : q ≠ 0)
    (β : ℝ) (hs : 1 ≤ s) (u : ℝ) :
    ∃ R : Gate (SymIdx d s) n,
      R.R = ((Real.sqrt (u^2 + ((s:ℝ)+a)^2/4))⁻¹:ℂ) •
        ((u:ℂ) • 1 + Complex.I • (wXgl w s - (((s:ℂ)-a)/2) • 1)) ∧
      ∃ C : (GibbsLimit.canonical (exteriorBond w (by omega)) β).PhysicalCut (wedgeOf w q),
        Realizes R (QA s q) C := by
  have hd : 2 ≤ d := by omega
  obtain ⟨S,hS,_,_,_⟩ := permutation_exists hd
  obtain ⟨v,rfl⟩ := Profile.Scatter.exists_site_charge hS hh ht
  have hv' : v ≠ 0 := by
    intro hc
    exact hn (hc ▸ S.V.act_zero)
  let W := wedgeSetting w S.V hd ha had hS
  have hW : ∀ b, W.V.T b = wedgeOf w (S.V.T b) := fun b => rfl
  let F := wedgeData (S := W) S.V hd hS a
  have h1 : F.R1 := wedge_R1 (S := W) S.V hd hS w hW
  have h2 : F.R2 := wedge_R2 (S := W) S.V hd hS w hW rfl (by omega)
  have h5 : F.R5 := wedge_R5 (S := W) S.V hd hS w hW ha had
  have he : (exteriorBond w (by omega)).h = toCfg W.h := rfl
  have hx : (F.aux s).act v = QA s (S.V.act v) :=
    auxiliary_act (fund_isDefiningSU hd (show IsDefiningRep S.V from hS)) v
  refine ⟨laxGate F h1 s hs u,?_,?_⟩
  · rw [laxGate_R]
    have hz : F.Z s = _ := wedgeData_Z (S := W) S.V hd hS w hW s
    rw [← hz]
    rfl
  · have result := lax_cut (GibbsLimit.canonical _ β) he h1 h2 h5 hs u
      (W.V.act_ne_zero W.cV_pos _ hv')
    rw [hx] at result
    exact realize_eq (wedge_act (S := W) S.V w hW v) result

end Kpz.ThermalCurrent
