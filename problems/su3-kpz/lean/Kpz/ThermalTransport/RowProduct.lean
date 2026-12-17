import Kpz.ThermalTransport.Interior
import Kpz.ThermalTransport.Sweep
import Kpz.Rows.Commute

/-!
# Composition of thermal sweeps

Uniform bounds on finite intervals allow a row to act on any thermal
limit of tracial truncations supported in a left half-line. In particular,
finite products have the expected tracial representatives, so every
tracial row interchange holds on the thermal Hilbert space as well.
-/

noncomputable section
open Matrix Filter Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState Kpz.Yangian
open scoped Matrix.Norms.L2Operator Topology

namespace Kpz.ThermalTransport.GibbsLimit
open Auxiliary

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ} (G : GibbsLimit η β)
    {R : Gate α d} (T : Train η R)

theorem norm_translated_interior {m : ℕ} (a : ℤ) (M : Obs d (m+1)) :
    ‖G.form.embed ⟨emb a (m+1) M,emb_mem_Loc _ _ _⟩‖ = ‖G.interior m M‖ := by
  rw [← (G.form.T a).norm_map (G.interior m M)]
  change _ = ‖G.form.T a (G.form.embed ⟨emb 0 (m+1) M,emb_mem_Loc _ _ _⟩)‖
  rw [G.form.T_embed]
  congr 2
  apply Subtype.ext
  change _ = Sh a (emb 0 (m+1) M)
  rw [Sh_emb,zero_add]

theorem interior_compressed {m : ℕ} (M : Obs d (m+1)) :
    ‖G.interior m (R.TcU M)‖ ≤
      (correctionBound η (β/2)^8 * Real.exp (trainRate η (β/2)*T.B)) * ‖G.interior m M‖ := by
  rw [show 8 = 4+4 by rfl,pow_add]
  refine (G.interior_le _).trans ((mul_le_mul_of_nonneg_left
    ((T.compressed_variance β M).trans (mul_le_mul_of_nonneg_left
      (G.deviation_le_interior M) (Real.exp_pos _).le)) (by positivity)).trans_eq ?_)
  ring

theorem truncBox_compressed {v : Hs d} {c : ℤ} (hv : v ∈ HL (Set.Iic c)) :
    ∀ᶠ n in atTop, ‖G.form.embed (truncBox 0 n (R.Trow v))‖ ≤
      (correctionBound η (β/2)^8 * Real.exp (trainRate η (β/2)*T.B)) *
        ‖G.form.embed (truncBox 0 n v)‖ := by
  filter_upwards [eventually_ge_atTop c.natAbs] with n hn
  let M := toMat (0-(n:ℤ)) (2*n+1) v
  have hR : truncBox 0 n (R.Trow v) = ⟨emb (0-(n:ℤ)) (2*n+1) (R.TcU M),emb_mem_Loc _ _ _⟩ :=
    Subtype.ext (R.EL_Trow (HL_mono (Set.Iic_subset_Iic.mpr (by push_cast; omega)) hv))
  have hM : truncBox 0 n v = ⟨emb (0-(n:ℤ)) (2*n+1) M,emb_mem_Loc _ _ _⟩ :=
    Subtype.ext (truncate_eq _ _ _)
  rw [hR,hM,G.norm_translated_interior,G.norm_translated_interior]
  exact G.interior_compressed T M

variable {G}

include T in
theorem ProjectsTo.sweep {v : Hs d} {c : ℤ} {x : G.form.H} (h : G.ProjectsTo v x)
    (A : G.Row R) (hv : v ∈ HL (Set.Iic c)) :
    G.ProjectsTo (R.Trow v) (A.op x) := by
  apply projects_left (R.Trow_mem_Iic hv)
  let K := correctionBound η (β/2)^8 * Real.exp (trainRate η (β/2)*T.B)
  let a (m : ℕ) := truncBox 0 m v
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hd : Tendsto (fun m => K * ‖x-G.form.embed (a m)‖ +
      dist (A.op (G.form.embed (a m))) (A.op x)) atTop (𝓝 0) := by
    have hu := ((tendsto_const_nhds (x := x)).sub (h 0)).norm.const_mul K
    have he := (A.op.continuous.continuousAt.tendsto.comp (h 0)).dist
      (tendsto_const_nhds (x := A.op x))
    have hh := hu.add he
    rw [sub_self,norm_zero,mul_zero,dist_self,add_zero] at hh
    exact hh
  obtain ⟨m,hm⟩ := (hd.eventually (gt_mem_nhds hε)).exists
  have he := (((h.sub (G.projects_embed (a m))) 0).norm.const_mul K).add
    (((A.project (a m)) 0).dist (tendsto_const_nhds (x := A.op x)))
  have hs : v - (a m:Hs d) ∈ HL (Set.Iic (max c (m:ℤ))) := by
    refine Submodule.sub_mem _ (HL_mono (Set.Iic_subset_Iic.mpr (le_max_left _ _)) hv) ?_
    exact HL_mono ((Iv_subset_Iic _ _).trans
      (Set.Iic_subset_Iic.mpr (by push_cast; omega))) (EL_mem _ _)
  filter_upwards [he.eventually (gt_mem_nhds hm),G.truncBox_compressed T hs] with n hn hn'
  refine lt_of_le_of_lt ((dist_triangle _ (G.form.embed (truncBox 0 n (R.Trow (a m)))) _).trans
    (add_le_add_left ?_ _)) hn
  rw [dist_eq_norm,← map_sub,← map_sub,← map_sub]
  exact hn'

namespace Row

variable {γ : Type} [Fintype γ] [DecidableEq γ] [Nonempty γ] {S : Gate γ d}

include T in
theorem composition (A : G.Row R) (B : G.Row S) (a : Loc d) :
    G.ProjectsTo (R.Trow (S.Trow a)) (A.op (B.op (G.form.embed a))) := by
  obtain ⟨m,hm⟩ := a.2
  exact (B.project a).sweep T A (S.Trow_mem_Iic (HL_mono (Iv_subset_Iic _ _) hm))

include T in
theorem commute (T' : Train η S) (A : G.Row R) (B : G.Row S)
    (hRS : R.Trow * S.Trow = S.Trow * R.Trow) : Commute A.op B.op := by
  refine ContinuousLinearMap.ext fun x => DenseRange.induction_on G.form.dense x
    (isClosed_eq (A.op.continuous.comp B.op.continuous)
      (B.op.continuous.comp A.op.continuous)) (fun a => ?_)
  have hp := A.composition T B a
  have he : R.Trow (S.Trow a) = S.Trow (R.Trow a) := DFunLike.congr_fun hRS (a:Hs d)
  rw [he] at hp
  exact hp.unique (B.composition T' A a)

end Row
variable {q : One d}

/-- Recover the row data directly from the finite-sweep limit of the cut. -/
def PhysicalCut.row (C : G.PhysicalCut q)
    (h : ∀ a, Tendsto (fun n => G.form.embed (finiteSweep R a n)) atTop
      (𝓝 (C.T (G.form.embed a)))) : G.Row R where
  op := C.T
  contraction := C.contraction
  project a := by
    obtain ⟨r,hr⟩ := a.2
    refine projects_left (R.Trow_mem_Iic (HL_mono (Iv_subset_Iic _ _) hr)) ?_
    exact (h a).congr' ((finiteSweep_eq R a).mono fun n hn => by simp only [hn])

include T in
theorem PhysicalCut.row_commute
    {γ : Type} [Fintype γ] [DecidableEq γ] [Nonempty γ] {S : Gate γ d}
    (T' : Train η S) (C D : G.PhysicalCut q)
    (hC : ∀ a, Tendsto (fun n => G.form.embed (finiteSweep R a n)) atTop
      (𝓝 (C.T (G.form.embed a))))
    (hD : ∀ a, Tendsto (fun n => G.form.embed (finiteSweep S a n)) atTop
      (𝓝 (D.T (G.form.embed a))))
    (hRS : R.Trow * S.Trow = S.Trow * R.Trow) : Commute C.T D.T :=
  (C.row hC).commute T T' (D.row hD) hRS

end Kpz.ThermalTransport.GibbsLimit
