import Kpz.Fibre.Local
import Kpz.LaxChain.FibreBasic

/-!
# Fibres of bounded operators commuting with translations

sec:fibers.  For a bounded operator `M` on `ℋ` and a real `k`, the compressions
`J_{r,k}^* M J_{r,k}` to `𝒦_f` (`J_{r,k} = Jz k r`, the wave packets of `Kpz/Fibre/Anchor.lean`) are
bounded by `‖M‖` because `J_{r,k}` is isometric on `𝒦_f`; they are the Abel–Poisson means of the
fibres of `M`.

* `fibOp M k : Kf d →L[ℂ] Kf d`, **the fibre of `M` at `k`**: the weak limit of
  `J_{r,k}^* M J_{r,k}` as `r ↑ 1` along a fixed ultrafilter (`UF`).  It is defined for every `M`
  and every `k`, `‖fibOp M k‖ ≤ ‖M‖` (`norm_fibOp_le`), it is linear in `M`, `fibOp 1 k = 1`, and
  `fibOp (M^*) k = (fibOp M k)^*` (`fibOp_adjoint`).  Whenever the weak limit exists the
  ultrafilter plays no role (`inner_fibOp_of_tendsto`).
* `Fibred k M`: `M` commutes with `𝖲` and `M b` has a fibre (`HasFib`) for every `b ∈ 𝒦_f`.
  Then `M B` has the fibre `fibOp M k b` whenever `B` has the fibre `b`
  (`Fibred.hasFib_apply`: this is `(M B)[k] = M(k) B[k]`), products of fibred operators are
  fibred and `fibOp (M N) k = fibOp M k * fibOp N k` (`fibOp_mul`); the class is closed under
  sums, scalar multiples, powers, Fejér averages and products of them (`fibOp_prodOp`).
* `Fibred.of_basis`: it suffices that `M (e_w)` has a fibre for every anchored word `w`.
* `fibOp_comm`: if `V` and `V^*` are fibred and `M` commutes with `V`, then
  `fibOp M k` commutes with `fibOp V k` — for the fibre of *any* such `M`, fibred or not.  This
  is the statement "fibres of commuting decomposable operators commute" (sec:fibers) at every `k`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Fibre

open Kpz.Setting

variable {d : ℕ} [NeZero d]

/-! ### Limits along a fixed ultrafilter at `1⁻` -/

/-- A fixed ultrafilter finer than `𝓝[<] 1`. -/
def UF : Ultrafilter ℝ := Ultrafilter.of (𝓝[<] (1 : ℝ))

lemma UF_le : (UF : Filter ℝ) ≤ 𝓝[<] 1 := Ultrafilter.of_le _

/-- The limit of `f` along `UF`. -/
def ulim (f : ℝ → ℂ) : ℂ := limUnder (UF : Filter ℝ) f

/-- `f` is bounded near `1⁻`. -/
def Bdd (f : ℝ → ℂ) : Prop := ∃ C : ℝ, ∀ᶠ r in 𝓝[<] 1, ‖f r‖ ≤ C

lemma tendsto_ulim {f : ℝ → ℂ} (hf : Bdd f) : Tendsto f UF (𝓝 (ulim f)) := by
  obtain ⟨C, hC⟩ := hf
  have hball : Metric.closedBall (0 : ℂ) C ∈ (UF.map f : Filter ℂ) := by
    rw [Ultrafilter.coe_map, Filter.mem_map]
    exact Filter.mem_of_superset (UF_le hC) fun r hr => by simpa using hr
  obtain ⟨x, -, hx⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds (UF.map f)
    (le_principal_iff.2 hball)
  have ht : Tendsto f UF (𝓝 x) := by rwa [Ultrafilter.coe_map] at hx
  unfold ulim
  rwa [ht.limUnder_eq]

lemma ulim_eq {f : ℝ → ℂ} {L : ℂ} (h : Tendsto f (𝓝[<] 1) (𝓝 L)) : ulim f = L :=
  (h.mono_left UF_le).limUnder_eq

lemma norm_ulim_le {f : ℝ → ℂ} {C : ℝ} (h : ∀ᶠ r in 𝓝[<] 1, ‖f r‖ ≤ C) : ‖ulim f‖ ≤ C :=
  le_of_tendsto (tendsto_ulim ⟨C, h⟩).norm (UF_le h)

lemma ulim_add {f g : ℝ → ℂ} (hf : Bdd f) (hg : Bdd g) :
    ulim (fun r => f r + g r) = ulim f + ulim g :=
  ((tendsto_ulim hf).add (tendsto_ulim hg)).limUnder_eq

lemma ulim_const_mul (c : ℂ) {f : ℝ → ℂ} (hf : Bdd f) : ulim (fun r => c * f r) = c * ulim f :=
  ((tendsto_ulim hf).const_mul c).limUnder_eq

lemma ulim_conj {f : ℝ → ℂ} (hf : Bdd f) : ulim (fun r => conj (f r)) = conj (ulim f) :=
  ((Complex.continuous_conj.tendsto _).comp (tendsto_ulim hf)).limUnder_eq

lemma ulim_congr {f g : ℝ → ℂ} (h : f =ᶠ[𝓝[<] 1] g) : ulim f = ulim g := by
  unfold ulim limUnder
  rw [Filter.map_congr (UF_le h)]

/-- Functions whose difference tends to `0` have the same limit along `UF`. -/
lemma ulim_eq_of_sub {f g : ℝ → ℂ} (hf : Bdd f)
    (h : Tendsto (fun r => f r - g r) (𝓝[<] 1) (𝓝 0)) : ulim g = ulim f := by
  have h1 := (tendsto_ulim hf).sub (h.mono_left UF_le)
  rw [sub_zero] at h1
  refine Tendsto.limUnder_eq (h1.congr fun r => ?_)
  ring

/-! ### The fibre of an operator -/

/-- The compression `⟨J a, M J b⟩`. -/
def wf (M : Hs d →L[ℂ] Hs d) (k : ℝ) (a b : Hs d) (r : ℝ) : ℂ := ⟪Jz k r a, M (Jz k r b)⟫_ℂ

lemma norm_wf_le (M : Hs d →L[ℂ] Hs d) (k : ℝ) {a b : Hs d} (ha : a ∈ Kf d) (hb : b ∈ Kf d)
    {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : ‖wf M k a b r‖ ≤ ‖M‖ * ‖a‖ * ‖b‖ := by
  unfold wf
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_Jz k h0 h1 ha]
  have := M.le_opNorm (Jz k r b)
  rw [norm_Jz k h0 h1 hb] at this
  nlinarith [norm_nonneg a, norm_nonneg (M (Jz k r b))]

lemma bdd_wf (M : Hs d →L[ℂ] Hs d) (k : ℝ) {a b : Hs d} (ha : a ∈ Kf d) (hb : b ∈ Kf d) :
    Bdd (wf M k a b) :=
  ⟨‖M‖ * ‖a‖ * ‖b‖, by
    filter_upwards [ev_unit] with r hr using norm_wf_le M k ha hb hr.1.le hr.2⟩

lemma wf_add_left (M : Hs d →L[ℂ] Hs d) (k : ℝ) (a a' b : Hs d) (r : ℝ) :
    wf M k (a + a') b r = wf M k a b r + wf M k a' b r := by
  unfold wf; rw [map_add, inner_add_left]

lemma wf_add_right (M : Hs d →L[ℂ] Hs d) (k : ℝ) (a b b' : Hs d) (r : ℝ) :
    wf M k a (b + b') r = wf M k a b r + wf M k a b' r := by
  unfold wf; rw [map_add, map_add, inner_add_right]

lemma wf_smul_left (M : Hs d →L[ℂ] Hs d) (k : ℝ) (c : ℂ) (a b : Hs d) (r : ℝ) :
    wf M k (c • a) b r = conj c * wf M k a b r := by
  unfold wf; rw [map_smul, inner_smul_left]

lemma wf_smul_right (M : Hs d →L[ℂ] Hs d) (k : ℝ) (c : ℂ) (a b : Hs d) (r : ℝ) :
    wf M k a (c • b) r = c * wf M k a b r := by
  unfold wf; rw [map_smul, map_smul, inner_smul_right]

/-- The functional `a ↦ lim ⟨M J b, J a⟩` on `𝒦_f`. -/
def fibFun (M : Hs d →L[ℂ] Hs d) (k : ℝ) (b : Kf d) : Kf d →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun a => ulim fun r => conj (wf M k (a : Hs d) (b : Hs d) r)
      map_add' := fun a a' => by
        have e : (fun r => conj (wf M k ((a + a' : Kf d) : Hs d) (b : Hs d) r))
            = fun r => conj (wf M k (a : Hs d) (b : Hs d) r)
              + conj (wf M k (a' : Hs d) (b : Hs d) r) := by
          funext r; rw [Submodule.coe_add, wf_add_left, map_add]
        rw [e, ulim_add]
        · obtain ⟨C, hC⟩ := bdd_wf M k a.2 b.2
          exact ⟨C, hC.mono fun r hr => by rwa [RCLike.norm_conj]⟩
        · obtain ⟨C, hC⟩ := bdd_wf M k a'.2 b.2
          exact ⟨C, hC.mono fun r hr => by rwa [RCLike.norm_conj]⟩
      map_smul' := fun c a => by
        have e : (fun r => conj (wf M k ((c • a : Kf d) : Hs d) (b : Hs d) r))
            = fun r => c * conj (wf M k (a : Hs d) (b : Hs d) r) := by
          funext r; rw [Submodule.coe_smul, wf_smul_left, map_mul, Complex.conj_conj]
        rw [e, ulim_const_mul]
        · rfl
        · obtain ⟨C, hC⟩ := bdd_wf M k a.2 b.2
          exact ⟨C, hC.mono fun r hr => by rwa [RCLike.norm_conj]⟩ }
    (‖M‖ * ‖b‖) (fun a => by
      refine norm_ulim_le ?_
      filter_upwards [ev_unit] with r hr
      rw [RCLike.norm_conj]
      have := norm_wf_le M k a.2 b.2 hr.1.le hr.2
      rw [Submodule.coe_norm, Submodule.coe_norm] at *
      nlinarith [this])

lemma fibFun_apply (M : Hs d →L[ℂ] Hs d) (k : ℝ) (b a : Kf d) :
    fibFun M k b a = ulim fun r => conj (wf M k (a : Hs d) (b : Hs d) r) := rfl

lemma norm_fibFun_le (M : Hs d →L[ℂ] Hs d) (k : ℝ) (b : Kf d) : ‖fibFun M k b‖ ≤ ‖M‖ * ‖b‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- The vector `M(k) b`. -/
def fibVec (M : Hs d →L[ℂ] Hs d) (k : ℝ) (b : Kf d) : Kf d :=
  (InnerProductSpace.toDual ℂ (Kf d)).symm (fibFun M k b)

lemma inner_fibVec (M : Hs d →L[ℂ] Hs d) (k : ℝ) (a b : Kf d) :
    ⟪a, fibVec M k b⟫_ℂ = ulim (wf M k (a : Hs d) (b : Hs d)) := by
  rw [← inner_conj_symm (𝕜 := ℂ) a (fibVec M k b), fibVec, InnerProductSpace.toDual_symm_apply, fibFun_apply,
    ulim_conj, Complex.conj_conj]
  obtain ⟨C, hC⟩ := bdd_wf M k a.2 b.2
  exact ⟨C, hC⟩

/-- **The fibre `M(k)` of a bounded operator `M` at the wavevector `k`** (sec:fibers): the weak
limit along `UF` of the compressions `J_{r,k}^* M J_{r,k}` to `𝒦_f`. -/
def fibOp (M : Hs d →L[ℂ] Hs d) (k : ℝ) : Kf d →L[ℂ] Kf d :=
  LinearMap.mkContinuous
    { toFun := fibVec M k
      map_add' := fun b b' => by
        refine ext_inner_left ℂ fun a => ?_
        rw [inner_add_right, inner_fibVec, inner_fibVec, inner_fibVec,
          ← ulim_add (bdd_wf M k a.2 b.2) (bdd_wf M k a.2 b'.2)]
        congr 1; funext r; rw [Submodule.coe_add, wf_add_right]
      map_smul' := fun c b => by
        refine ext_inner_left ℂ fun a => ?_
        rw [RingHom.id_apply, inner_smul_right, inner_fibVec, inner_fibVec,
          ← ulim_const_mul c (bdd_wf M k a.2 b.2)]
        congr 1; funext r; rw [Submodule.coe_smul, wf_smul_right] }
    ‖M‖ (fun b => by
      show ‖fibVec M k b‖ ≤ _
      rw [fibVec, LinearIsometryEquiv.norm_map]
      exact norm_fibFun_le M k b)

/-- The defining property of the fibre. -/
theorem inner_fibOp (M : Hs d →L[ℂ] Hs d) (k : ℝ) (a b : Kf d) :
    ⟪a, fibOp M k b⟫_ℂ = ulim (wf M k (a : Hs d) (b : Hs d)) := inner_fibVec M k a b

/-- If the compressions converge weakly, the fibre is their limit. -/
theorem inner_fibOp_of_tendsto {M : Hs d →L[ℂ] Hs d} {k : ℝ} {a b : Kf d} {L : ℂ}
    (h : Tendsto (wf M k (a : Hs d) (b : Hs d)) (𝓝[<] 1) (𝓝 L)) : ⟪a, fibOp M k b⟫_ℂ = L := by
  rw [inner_fibOp, ulim_eq h]

/-- **`‖M(k)‖ ≤ ‖M‖`** for every `k` (sec:fibers; sec:rows, after lem:row-K). -/
theorem norm_fibOp_le (M : Hs d →L[ℂ] Hs d) (k : ℝ) : ‖fibOp M k‖ ≤ ‖M‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

/-- A bound on the compressions bounds the matrix element of the fibre. -/
lemma norm_inner_fibOp_le {M : Hs d →L[ℂ] Hs d} {k : ℝ} {a b : Kf d} {C : ℝ}
    (h : ∀ r : ℝ, 0 < r → r < 1 → ‖wf M k (a : Hs d) (b : Hs d) r‖ ≤ C) :
    ‖⟪a, fibOp M k b⟫_ℂ‖ ≤ C := by
  rw [inner_fibOp]
  exact norm_ulim_le (by filter_upwards [ev_unit] with r hr using h r hr.1 hr.2)

theorem fibOp_add (M N : Hs d →L[ℂ] Hs d) (k : ℝ) : fibOp (M + N) k = fibOp M k + fibOp N k := by
  refine ContinuousLinearMap.ext fun b => ext_inner_left ℂ fun a => ?_
  rw [ContinuousLinearMap.add_apply, inner_add_right, inner_fibOp, inner_fibOp, inner_fibOp,
    ← ulim_add (bdd_wf M k a.2 b.2) (bdd_wf N k a.2 b.2)]
  congr 1; funext r; unfold wf; rw [ContinuousLinearMap.add_apply, inner_add_right]

theorem fibOp_smul (c : ℂ) (M : Hs d →L[ℂ] Hs d) (k : ℝ) : fibOp (c • M) k = c • fibOp M k := by
  refine ContinuousLinearMap.ext fun b => ext_inner_left ℂ fun a => ?_
  rw [ContinuousLinearMap.smul_apply, inner_smul_right, inner_fibOp, inner_fibOp,
    ← ulim_const_mul c (bdd_wf M k a.2 b.2)]
  congr 1; funext r; unfold wf; rw [ContinuousLinearMap.smul_apply, inner_smul_right]

theorem fibOp_zero (k : ℝ) : fibOp (0 : Hs d →L[ℂ] Hs d) k = 0 := by
  refine ContinuousLinearMap.ext fun b => ext_inner_left ℂ fun a => ?_
  rw [ContinuousLinearMap.zero_apply, inner_zero_right]
  refine inner_fibOp_of_tendsto (tendsto_const_nhds.congr fun r => ?_)
  unfold wf
  rw [ContinuousLinearMap.zero_apply, inner_zero_right]

set_option synthInstance.maxHeartbeats 200000 in
theorem fibOp_sum {ι : Type*} (t : Finset ι) (M : ι → Hs d →L[ℂ] Hs d) (k : ℝ) :
    fibOp (∑ i ∈ t, M i) k = ∑ i ∈ t, fibOp (M i) k := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using fibOp_zero k
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, fibOp_add, ih]

theorem fibOp_one (k : ℝ) : fibOp (1 : Hs d →L[ℂ] Hs d) k = 1 := by
  refine ContinuousLinearMap.ext fun b => ext_inner_left ℂ fun a => ?_
  rw [ContinuousLinearMap.one_apply]
  refine inner_fibOp_of_tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [ev_unit] with r hr
  unfold wf
  rw [ContinuousLinearMap.one_apply, inner_Jz k hr.1.le hr.2 a.2 b.2]; rfl

/-- **`(M^*)(k) = M(k)^*`** for every bounded `M` and every `k`. -/
theorem fibOp_adjoint (M : Hs d →L[ℂ] Hs d) (k : ℝ) :
    fibOp (ContinuousLinearMap.adjoint M) k = ContinuousLinearMap.adjoint (fibOp M k) := by
  refine ContinuousLinearMap.ext fun b => ext_inner_left ℂ fun a => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_fibOp, ← inner_conj_symm (fibOp M k a) b,
    inner_fibOp, ← ulim_conj (bdd_wf M k b.2 a.2)]
  congr 1; funext r; unfold wf
  rw [ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]

/-! ### Fibred operators -/

/-- `M` commutes with `𝖲` and `M b` has a fibre at `k` for every `b ∈ 𝒦_f`. -/
def Fibred (k : ℝ) (M : Hs d →L[ℂ] Hs d) : Prop :=
  ShComm M ∧ ∀ b : Hs d, b ∈ Kf d → ∃ c, HasFib k (M b) c

/-- If `M b` has the fibre `c`, then `M(k) b = c`. -/
theorem fibOp_eq_of_hasFib {M : Hs d →L[ℂ] Hs d} (hM : ShComm M) {k : ℝ} {b : Kf d} {c : Hs d}
    (h : HasFib k (M (b : Hs d)) c) : ((fibOp M k b : Kf d) : Hs d) = c := by
  have h1 : fibOp M k b = ⟨c, h.1⟩ := by
    refine ext_inner_left ℂ fun a => ?_
    refine inner_fibOp_of_tendsto (((hasFib_self k a.2).tendsto_inner h).congr' ?_)
    filter_upwards [ev_unit] with r hr
    unfold wf; rw [hM.Jz k hr.1.le hr.2]
  rw [h1]

theorem Fibred.hasFib {k : ℝ} {M : Hs d →L[ℂ] Hs d} (h : Fibred k M) (b : Kf d) :
    HasFib k (M (b : Hs d)) (fibOp M k b : Kf d) := by
  obtain ⟨c, hc⟩ := h.2 b b.2
  rwa [fibOp_eq_of_hasFib h.1 hc]

/-- **`(M B)[k] = M(k) B[k]`**: if `B` has the fibre `b` at `k`, then `M B` has the fibre
`M(k) b`. -/
theorem Fibred.hasFib_apply {k : ℝ} {M : Hs d →L[ℂ] Hs d} (h : Fibred k M) {B : Hs d} {b : Kf d}
    (hB : HasFib k B (b : Hs d)) : HasFib k (M B) (fibOp M k b : Kf d) :=
  (hB.apply_iff h.1 _).2 (h.hasFib b)

/-- The fibre of a product is the product of the fibres. -/
theorem Fibred.mul {k : ℝ} {M N : Hs d →L[ℂ] Hs d} (hM : Fibred k M) (hN : Fibred k N) :
    Fibred k (M * N) :=
  ⟨hM.1.mul hN.1, fun b hb => ⟨_, hM.hasFib_apply (hN.hasFib ⟨b, hb⟩)⟩⟩

theorem fibOp_mul {k : ℝ} {M N : Hs d →L[ℂ] Hs d} (hM : Fibred k M) (hN : Fibred k N) :
    fibOp (M * N) k = fibOp M k * fibOp N k := by
  refine ContinuousLinearMap.ext fun b => Subtype.ext ?_
  exact fibOp_eq_of_hasFib (hM.1.mul hN.1) (hM.hasFib_apply (hN.hasFib b))

theorem Fibred.one (k : ℝ) : Fibred k (1 : Hs d →L[ℂ] Hs d) :=
  ⟨shComm_one, fun b hb => ⟨b, hasFib_self k hb⟩⟩

theorem Fibred.add {k : ℝ} {M N : Hs d →L[ℂ] Hs d} (hM : Fibred k M) (hN : Fibred k N) :
    Fibred k (M + N) :=
  ⟨hM.1.add hN.1, fun b hb => ⟨_, (hM.hasFib ⟨b, hb⟩).add (hN.hasFib ⟨b, hb⟩)⟩⟩

theorem Fibred.smul {k : ℝ} {M : Hs d →L[ℂ] Hs d} (hM : Fibred k M) (c : ℂ) :
    Fibred k (c • M) :=
  ⟨hM.1.smul c, fun b hb => ⟨_, (hM.hasFib ⟨b, hb⟩).smul c⟩⟩

theorem Fibred.sum {k : ℝ} {ι : Type*} (t : Finset ι) {M : ι → Hs d →L[ℂ] Hs d}
    (hM : ∀ i ∈ t, Fibred k (M i)) : Fibred k (∑ i ∈ t, M i) := by
  refine ⟨ShComm.sum t fun i hi => (hM i hi).1, fun b hb =>
    ⟨∑ i ∈ t, ((fibOp (M i) k ⟨b, hb⟩ : Kf d) : Hs d), ?_⟩⟩
  rw [ContinuousLinearMap.sum_apply]
  exact HasFib.sum t fun i hi => (hM i hi).hasFib ⟨b, hb⟩

theorem Fibred.pow {k : ℝ} {M : Hs d →L[ℂ] Hs d} (hM : Fibred k M) : ∀ n : ℕ, Fibred k (M ^ n)
  | 0 => by rw [pow_zero]; exact Fibred.one k
  | n + 1 => by rw [pow_succ]; exact (Fibred.pow hM n).mul hM

theorem fibOp_pow {k : ℝ} {M : Hs d →L[ℂ] Hs d} (hM : Fibred k M) :
    ∀ n : ℕ, fibOp (M ^ n) k = fibOp M k ^ n
  | 0 => by rw [pow_zero, pow_zero]; exact fibOp_one k
  | n + 1 => by rw [pow_succ, pow_succ, fibOp_mul (hM.pow n) hM, fibOp_pow hM n]

theorem Fibred.fejer {k : ℝ} {M : Hs d →L[ℂ] Hs d} (hM : Fibred k M) (N : ℕ) :
    Fibred k (Kpz.fejer M N) := by
  unfold Kpz.fejer
  exact (Fibred.sum _ fun n _ => hM.pow n).smul _

theorem fibOp_fejer {k : ℝ} {M : Hs d →L[ℂ] Hs d} (hM : Fibred k M) (N : ℕ) :
    fibOp (Kpz.fejer M N) k = Kpz.fejer (fibOp M k) N := by
  unfold Kpz.fejer
  rw [fibOp_smul, fibOp_sum]
  congr 1
  exact Finset.sum_congr rfl fun n _ => fibOp_pow hM n

theorem Fibred.prodOp {k : ℝ} {T : ℕ → Hs d →L[ℂ] Hs d} :
    ∀ G : List (ℕ × ℕ), (∀ p ∈ G, Fibred k (T p.1)) → Fibred k (Kpz.prodOp T G)
  | [], _ => Fibred.one k
  | p :: G, h => by
    rw [Kpz.prodOp]
    exact ((h p List.mem_cons_self).fejer p.2).mul
      (Fibred.prodOp G fun q hq => h q (List.mem_cons_of_mem _ hq))

/-- The fibre of a product of Fejér averages is the product of the Fejér averages of the
fibres. -/
theorem fibOp_prodOp {k : ℝ} {T : ℕ → Hs d →L[ℂ] Hs d} :
    ∀ G : List (ℕ × ℕ), (∀ p ∈ G, Fibred k (T p.1)) →
      fibOp (Kpz.prodOp T G) k = Kpz.prodOp (fun s => fibOp (T s) k) G
  | [], _ => fibOp_one k
  | p :: G, h => by
    have hG : ∀ q ∈ G, Fibred k (T q.1) := fun q hq => h q (List.mem_cons_of_mem _ hq)
    rw [Kpz.prodOp, Kpz.prodOp, fibOp_mul ((h p List.mem_cons_self).fejer p.2)
      (Fibred.prodOp G hG), fibOp_fejer (h p List.mem_cons_self), fibOp_prodOp G hG]

/-! ### Density -/

/-- If `b ∈ 𝒦_f` is approximated in norm by vectors `b' ∈ 𝒦_f` for which `M b'` has a fibre, then
`M b` has the fibre `M(k) b`. -/
theorem hasFib_fibOp_of_approx {M : Hs d →L[ℂ] Hs d} (hM : ShComm M) (k : ℝ) (b : Kf d)
    (h : ∀ ε : ℝ, 0 < ε → ∃ b' : Kf d, ‖b - b'‖ ≤ ε ∧ ∃ c, HasFib k (M (b' : Hs d)) c) :
    HasFib k (M (b : Hs d)) (fibOp M k b : Kf d) := by
  refine ⟨(fibOp M k b).2, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hM0 : 0 ≤ ‖M‖ := norm_nonneg _
  obtain ⟨b', hb', c, hc⟩ := h (ε / (3 * (‖M‖ + 1))) (by positivity)
  have hc' : ((fibOp M k b' : Kf d) : Hs d) = c := fibOp_eq_of_hasFib hM hc
  have h1 : ‖M‖ * ‖b - b'‖ ≤ ε / 3 := by
    have := mul_le_mul_of_nonneg_left hb' hM0
    refine this.trans ?_
    have h3 : ‖M‖ * (ε / (3 * (‖M‖ + 1))) = ε / 3 * (‖M‖ / (‖M‖ + 1)) := by
      field_simp <;> ring
    rw [h3]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  have h2 : ‖fibOp M k b - fibOp M k b'‖ ≤ ε / 3 := by
    rw [← map_sub]
    exact ((fibOp M k).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right (norm_fibOp_le M k) (norm_nonneg _)).trans h1)
  have h3 := (Metric.tendsto_nhds.1 hc.2) (ε / 3) (by positivity)
  filter_upwards [ev_unit, h3] with r hr h3r
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at h3r ⊢
  have e : (M (b : Hs d) - ((fibOp M k b : Kf d) : Hs d))
      = M (((b - b' : Kf d)) : Hs d) + (M (b' : Hs d) - c)
        - (((fibOp M k b - fibOp M k b' : Kf d)) : Hs d) := by
    rw [Submodule.coe_sub, Submodule.coe_sub, map_sub, hc']; abel
  rw [e, map_sub, map_add]
  have t1 : ‖Jz k r (M (((b - b' : Kf d)) : Hs d))‖ ≤ ε / 3 := by
    rw [← hM.Jz k hr.1.le hr.2]
    refine (M.le_opNorm _).trans ?_
    rw [norm_Jz k hr.1.le hr.2 (b - b').2]
    exact h1
  have t3 : ‖Jz k r (((fibOp M k b - fibOp M k b' : Kf d)) : Hs d)‖ ≤ ε / 3 := by
    rw [norm_Jz k hr.1.le hr.2 (fibOp M k b - fibOp M k b').2]; exact h2
  calc ‖Jz k r (M (((b - b' : Kf d)) : Hs d)) + Jz k r (M (b' : Hs d) - c)
        - Jz k r (((fibOp M k b - fibOp M k b' : Kf d)) : Hs d)‖
      ≤ ‖Jz k r (M (((b - b' : Kf d)) : Hs d))‖ + ‖Jz k r (M (b' : Hs d) - c)‖
        + ‖Jz k r (((fibOp M k b - fibOp M k b' : Kf d)) : Hs d)‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε := by linarith

/-- The finite combinations of anchored words are dense in `𝒦_f`. -/
lemma exists_finite_approx (b : Kf d) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset (Word d), ‖(b : Hs d) - ∑ w ∈ F, ((b : Hs d) : Word d → ℂ) w • ew w‖ ≤ ε := by
  have hsum := lp.hasSum_single (E := fun _ : Word d => ℂ) (p := 2)
    (by norm_num : (2 : ENNReal) ≠ ⊤) (b : Hs d)
  have h1 := (Metric.tendsto_nhds.1 hsum) ε hε
  obtain ⟨F, hF⟩ := h1.exists
  refine ⟨F, ?_⟩
  rw [dist_comm, dist_eq_norm] at hF
  have e : ∑ w ∈ F, lp.single 2 w (((b : Hs d) : Word d → ℂ) w)
      = ∑ w ∈ F, ((b : Hs d) : Word d → ℂ) w • ew w := by
    refine Finset.sum_congr rfl fun w _ => ?_
    unfold ew
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [← e]; exact hF.le

/-- **Criterion.** `M` is fibred at `k` if it commutes with `𝖲` and `M e_w` has a fibre for
every anchored word `w`. -/
theorem Fibred.of_basis {M : Hs d →L[ℂ] Hs d} (hM : ShComm M) (k : ℝ)
    (h : ∀ w : Word d, Anch w → ∃ c, HasFib k (M (ew w)) c) : Fibred k M := by
  refine ⟨hM, fun b hb => ⟨_, hasFib_fibOp_of_approx hM k ⟨b, hb⟩ fun ε hε => ?_⟩⟩
  obtain ⟨F, hF⟩ := exists_finite_approx (⟨b, hb⟩ : Kf d) hε
  classical
  have hterm : ∀ w ∈ F, ∃ c, (b : Word d → ℂ) w • ew w ∈ Kf d ∧
      HasFib k (M ((b : Word d → ℂ) w • ew w)) c := by
    intro w _
    by_cases hw : Anch w
    · obtain ⟨c, hc⟩ := h w hw
      exact ⟨_, Submodule.smul_mem _ _ (ew_mem_Kf hw), by rw [map_smul]; exact hc.smul _⟩
    · refine ⟨0, ?_, ?_⟩
      · rw [hb w hw, zero_smul]; exact Submodule.zero_mem _
      · rw [hb w hw, zero_smul, map_zero]; exact hasFib_zero k
  choose! c hc using hterm
  refine ⟨⟨∑ w ∈ F, (b : Word d → ℂ) w • ew w, Submodule.sum_mem _ fun w hw => (hc w hw).1⟩, ?_,
    ∑ w ∈ F, c w, ?_⟩
  · rw [Submodule.coe_norm, Submodule.coe_sub]; exact hF
  · show HasFib k (M (∑ w ∈ F, (b : Word d → ℂ) w • ew w)) _
    rw [map_sum]
    exact HasFib.sum F fun w hw => (hc w hw).2

/-! ### Commutation -/

/-- **Fibres of commuting operators commute** (sec:fibers), at every `k`: if `V` and `V^*` are
fibred at `k` and the bounded operator `M` commutes with `V`, then `M(k) V(k) = V(k) M(k)`
(no assumption on `M` beyond `M V = V M`). -/
theorem fibOp_comm {k : ℝ} {M V : Hs d →L[ℂ] Hs d} (hV : Fibred k V)
    (hV' : Fibred k (ContinuousLinearMap.adjoint V)) (hc : M * V = V * M) :
    fibOp M k * fibOp V k = fibOp V k * fibOp M k := by
  refine ContinuousLinearMap.ext fun b => ext_inner_left ℂ fun a => ?_
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, inner_fibOp,
    ← ContinuousLinearMap.adjoint_inner_left, ← fibOp_adjoint, inner_fibOp]
  -- both sides are limits of `⟨J a, M V J b⟩ = ⟨J V^* a, M J b⟩`
  have hb1 := (hV.hasFib b).2
  have ha1 := (hV'.hasFib a).2
  set vb : Kf d := fibOp V k b with hvb
  set va : Kf d := fibOp (ContinuousLinearMap.adjoint V) k a with hva
  have e1 : ulim (wf M k (a : Hs d) (vb : Hs d))
      = ulim (fun r => ⟪Jz k r (a : Hs d), M (Jz k r (V (b : Hs d)))⟫_ℂ) := by
    refine (ulim_eq_of_sub (bdd_wf M k a.2 vb.2) ?_).symm
    have h1 := hb1.const_mul (‖(a : Hs d)‖ * ‖M‖)
    rw [mul_zero] at h1
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
    filter_upwards [ev_unit] with r hr
    unfold wf
    rw [← inner_sub_right, ← map_sub, ← map_sub]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_Jz k hr.1.le hr.2 a.2, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [← norm_neg (Jz k r (V (b : Hs d) - (vb : Hs d))), ← map_neg, neg_sub]
    exact M.le_opNorm _
  have e2 : ulim (wf M k (va : Hs d) (b : Hs d))
      = ulim (fun r => ⟪Jz k r ((ContinuousLinearMap.adjoint V) (a : Hs d)),
          M (Jz k r (b : Hs d))⟫_ℂ) := by
    refine (ulim_eq_of_sub (bdd_wf M k va.2 b.2) ?_).symm
    have h1 := ha1.const_mul (‖M‖ * ‖(b : Hs d)‖)
    rw [mul_zero] at h1
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
    filter_upwards [ev_unit] with r hr
    unfold wf
    rw [← inner_sub_left, ← map_sub]
    refine (norm_inner_le_norm _ _).trans ?_
    have h2 := M.le_opNorm (Jz k r (b : Hs d))
    rw [norm_Jz k hr.1.le hr.2 b.2] at h2
    rw [← norm_neg (Jz k r ((va : Hs d) - (ContinuousLinearMap.adjoint V) (a : Hs d))),
      ← map_neg, neg_sub, mul_comm]
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  rw [e1, e2]
  refine ulim_congr ?_
  filter_upwards [ev_unit] with r hr
  rw [← hV.1.Jz k hr.1.le hr.2, ← ContinuousLinearMap.mul_apply, hc,
    ContinuousLinearMap.mul_apply, ← hV'.1.Jz k hr.1.le hr.2,
    ContinuousLinearMap.adjoint_inner_left]

/-- If `M^* M = 1` and `M`, `M^*` are fibred, then `M(k)^* M(k) = 1`. -/
theorem fibOp_isometry {k : ℝ} {M : Hs d →L[ℂ] Hs d} (hM : Fibred k M)
    (hM' : Fibred k (ContinuousLinearMap.adjoint M))
    (h : ContinuousLinearMap.adjoint M * M = 1) :
    ContinuousLinearMap.adjoint (fibOp M k) * fibOp M k = 1 := by
  rw [← fibOp_adjoint, ← fibOp_mul hM' hM, h, fibOp_one]

end Kpz.Fibre
