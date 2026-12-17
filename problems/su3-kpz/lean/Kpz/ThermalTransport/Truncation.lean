import Kpz.ThermalTransport.Gradient
import Kpz.Rows.ChargeRow

/-!
# Tracial truncations in the physical Gibbs space

A tracial observable need not define a thermal vector. Its conditional
expectations onto growing intervals do define local operators. We say
it has a thermal representative if these converge in the centered Gibbs
space for every fixed center. For observables supported on a left
half-line, convergence for one center suffices.
-/

noncomputable section

open Filter Kpz.Setting Kpz.Rows
open scoped Topology InnerProductSpace

namespace Kpz.ThermalTransport

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ}

/-- Tracial conditional expectation onto a finite interval. -/
def truncate (a : ℤ) (L : ℕ) : Hs d →ₗ[ℂ] Loc d where
  toFun v := ⟨EL (Iv a L) v,mem_Loc_of_mem (EL_mem _ _)⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- The truncation on a box with center b and radius n. -/
def truncBox (b : ℤ) (n : ℕ) : Hs d →ₗ[ℂ] Loc d :=
  truncate (b - (n:ℤ)) (2*n+1)

theorem truncate_eq (a : ℤ) (L : ℕ) (v : Hs d) :
    (truncate a L v : Hs d) = emb a L (toMat a L v) := (emb_toMat _ _).symm

theorem truncBox_shift (b m : ℤ) (n : ℕ) (v : Hs d) :
    truncBox (b+m) n (Sh m v) = translate m (truncBox b n v) := by
  apply Subtype.ext
  change (truncate (b+m-n) (2*n+1) (Sh m v) : Hs d) =
    Sh m (truncate (b-n) (2*n+1) v : Hs d)
  rw [truncate_eq,truncate_eq,Sh_emb,show b+m-(n:ℤ) = b-n+m by ring,toMat_Sh]

theorem truncate_left {v : Hs d} {c : ℤ} (hv : v ∈ HL (Set.Iic c))
    {a : ℤ} {L L' : ℕ} (h : c < a+L) (h' : c < a+L') :
    truncate a L v = truncate a L' v := by
  have he : Iv a L ∩ Set.Iic c = Iv a L' ∩ Set.Iic c := by
    ext x
    simp only [Set.mem_inter_iff,Iv,Set.mem_ofPred_eq,Set.mem_Iic]
    omega
  apply Subtype.ext
  change EL _ v = EL _ v
  calc
    _ = EL (Iv a L) (EL (Set.Iic c) v) := by rw [EL_of_mem hv]
    _ = _ := by rw [EL_EL_inter,he,← EL_EL_inter,EL_of_mem hv]

theorem truncBox_local (a : Loc d) (b : ℤ) :
    ∀ᶠ n in atTop, truncBox b n (a : Hs d) = a := by
  obtain ⟨r,hr⟩ := a.2
  filter_upwards [eventually_ge_atTop (r+b.natAbs)] with n hn
  exact Subtype.ext (EL_of_mem (HL_mono (Iv_subset (by omega) (by push_cast; omega)) hr))

namespace GibbsLimit

variable (G : GibbsLimit η β)

/-- Representation by the physical limits of tracial restrictions. -/
def ProjectsTo (v : Hs d) (x : G.form.H) : Prop :=
  ∀ b : ℤ, Tendsto (fun n => G.form.embed (truncBox b n v)) atTop (𝓝 x)

theorem projects_embed (v : Loc d) : G.ProjectsTo v (G.form.embed v) := by
  intro b
  apply tendsto_const_nhds.congr'
  exact (truncBox_local v b).mono fun n hn => by simp only [hn]

variable {G} {v w : Hs d} {x y : G.form.H}

theorem projects_left {c : ℤ} (hv : v ∈ HL (Set.Iic c))
    (h : Tendsto (fun n => G.form.embed (truncBox 0 n v)) atTop (𝓝 x)) :
    G.ProjectsTo v x := by
  intro b
  let f (n : ℕ) := ((n:ℤ)-b).toNat
  have hf : Tendsto f atTop atTop := by
    refine tendsto_atTop.2 fun N => ?_
    filter_upwards [eventually_ge_atTop (N+b.natAbs)] with n hn
    unfold f
    omega
  apply (h.comp hf).congr'
  filter_upwards [eventually_ge_atTop (b.natAbs+c.natAbs)] with n hn
  simp only [Function.comp_apply,truncBox]
  rw [show 0 - (f n:ℤ) = b - n by unfold f; omega]
  exact congrArg G.form.embed (truncate_left hv (by unfold f; push_cast; omega)
    (by push_cast; omega))

namespace ProjectsTo

theorem unique (h : G.ProjectsTo v x) (h' : G.ProjectsTo v y) : x = y :=
  tendsto_nhds_unique (h 0) (h' 0)

theorem add (hv : G.ProjectsTo v x) (hw : G.ProjectsTo w y) :
    G.ProjectsTo (v+w) (x+y) := by
  intro b
  simp only [map_add]
  exact (hv b).add (hw b)

theorem sub (hv : G.ProjectsTo v x) (hw : G.ProjectsTo w y) :
    G.ProjectsTo (v-w) (x-y) := by
  intro b
  simp only [map_sub]
  exact (hv b).sub (hw b)

theorem smul (hv : G.ProjectsTo v x) (z : ℂ) :
    G.ProjectsTo (z • v) (z • x) := by
  intro b
  simp only [map_smul]
  exact (hv b).const_smul z

theorem shift (hv : G.ProjectsTo v x) (m : ℤ) :
    G.ProjectsTo (Sh m v) (G.form.T m x) := by
  intro b
  apply (((G.form.T m).continuous.tendsto x).comp (hv (b-m))).congr'
  filter_upwards with n
  simp only [Function.comp_apply,G.form.T_embed,← truncBox_shift,sub_add_cancel]

end ProjectsTo
end GibbsLimit
end Kpz.ThermalTransport

