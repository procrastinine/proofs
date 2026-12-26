import Kpz.ThermalPressure.KernelFundamental
import Kpz.ThermalPressure.GapProbe

/-!
# A fundamental row over a rectangular site

A row with a fundamental register has a gate that is linear in the rapidity
over every rectangular site, up to a scalar. In the average over the site
the gate multiplies every traceless matrix on the register by an explicit
rational function of the rapidity. This function is even, it is smaller than
one, and it increases with the size of the rapidity. On a cell of any length
there are therefore three pairs of opposite rapidities with different
factors.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalState.Fusion Kpz.ThermalDefect.Slots Kpz.Profile
open Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile.Scatter
open Kpz.Profile.Scatter.RectangleModule Kpz.Profile.Scatter.Cell
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ThermalPressure.Kernel

section Coupling
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {d : ℕ}

/-- Matrices on a tensor product, with the two factors exchanged. -/
def flipped : PairM ι κ ≃ₐ[ℂ] PairM κ ι := Matrix.reindexAlgEquiv ℂ ℂ (Equiv.prodComm ι κ)

lemma flipped_aux (X : Mat ι) : flipped (auxHom ι κ X) = siteHom κ ι X := by
  ext ⟨a,b⟩ ⟨a',b'⟩
  simp only [flipped,Matrix.coe_reindexAlgEquiv,Matrix.reindex_apply,Matrix.submatrix_apply,
    auxHom_apply,siteHom_apply,kronecker_apply]
  exact mul_comm _ _

lemma flipped_site (X : Mat κ) : flipped (siteHom ι κ X) = auxHom κ ι X := by
  ext ⟨a,b⟩ ⟨a',b'⟩
  simp only [flipped,Matrix.coe_reindexAlgEquiv,Matrix.reindex_apply,Matrix.submatrix_apply,
    auxHom_apply,siteHom_apply,kronecker_apply]
  exact mul_comm _ _

lemma flipped_star (X : PairM ι κ) : (flipped X)ᴴ = flipped Xᴴ := rfl

lemma flipped_coupling (X : Matrix (Fin d) (Fin d) (Mat ι)) (Y : Matrix (Fin d) (Fin d) (Mat κ)) :
    flipped (Sectors.coupling X Y) = Sectors.coupling Y X := by
  rw [Sectors.coupling,Sectors.coupling,map_sum,sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul,flipped_aux,flipped_site,aux_site_comm]

end Coupling

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  (hS : IsDefiningSU S) (hd : 0 < d-1) {site : RowIndex d}
  (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1))

/-- The row with a fundamental register over a rectangular site. -/
def probeRow : SpectralRow (square D hS (rank_bound site)) :=
  rectangleRow hS (i:=(⟨0,hd⟩,0)) D (oneBox d)

/-- The gate of the probe row at a real rapidity. -/
def probeGate (v : ℝ) : Gate (Fin d) p := rowGate (probeRow hS hd D) v

/-- The generators of the site, coupled to the fundamental register. -/
def probeSpin : PairM (Fin d) (Fin p) := flipped (flatten D.centered)

omit [NeZero d] [NeZero p] in
lemma probeSpin_star : (probeSpin D)ᴴ = probeSpin D := by
  rw [probeSpin,flipped_star,flatten_adjoint,twoPoint_adjoint (D.centered_quadratic (rank_bound site))]

omit [NeZero d] [NeZero p] in
lemma probeSpin_square : probeSpin D * probeSpin D =
    ((halfWidth (site.1.val+1) (site.2+1):ℂ)^2) • 1 := by
  have : NeZero p := ⟨by rintro rfl; exact absurd D.unit (by simp)⟩
  rw [probeSpin,← map_mul,centred_square D (rank_bound site),map_smul,map_one]

lemma probe_linear (v : ℝ) : ∃ c : ℂ, (probeGate hS hd D v).R =
    c • ((v:ℂ) • 1 + Complex.I • probeSpin D) := by
  refine linear_gate hS (R:=oneBox d) (B:=D) (w:=((site.2+1:ℕ)-(site.1.val+1:ℕ):ℝ)/2) (rank_bound (⟨0,hd⟩,0))
    (rank_bound site) ?_ (probeSpin_square D) (width_ge_one (Nat.succ_pos _) (Nat.succ_pos _))
    (Kpz.Profile.Cut.strip_real v)
  rw [← flipped_coupling,oneBox_coupling,probeSpin,RectangleModule.centered,map_sub,map_sub,
    map_smul,map_smul,map_one,map_one]
  push_cast
  module

section Average
variable {d p : ℕ} [NeZero d] [NeZero p] {R : Gate (Fin d) p} {K : PairM (Fin d) (Fin p)} {c : ℂ}
  {h v : ℝ}

/-- The size of the scalar in front of a linear gate. -/
lemma linear_scalar (hR : R.R = c • ((v:ℂ) • 1 + Complex.I • K)) (hK : Kᴴ = K)
    (hs : K * K = ((h:ℂ)^2) • 1) : (conj c * c) * ((v^2+h^2:ℝ):ℂ) = 1 := by
  have h₁ := R.unit_left
  rw [hR,conjTranspose_smul,conjTranspose_add,conjTranspose_smul,conjTranspose_smul,hK,
    conjTranspose_one,smul_mul_smul_comm] at h₁
  have h₂ : (star (v:ℂ) • (1 : PairM (Fin d) (Fin p)) + star Complex.I • K) *
      ((v:ℂ) • 1 + Complex.I • K) = ((v^2+h^2:ℝ):ℂ) • 1 := by
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
      Matrix.mul_one,hs,Complex.star_def,Complex.conj_ofReal,Complex.conj_I,smul_add,smul_smul]
    push_cast
    rw [show Complex.I * (-Complex.I * (h:ℂ)^2) = (h:ℂ)^2 by linear_combination -(h:ℂ)^2*Complex.I_mul_I]
    module
  rw [h₂,smul_smul] at h₁
  have h₃ := congrFun (congrFun h₁ (0,0)) (0,0)
  simpa using h₃

/-- The average of a linear gate over the site. -/
lemma linear_average (hR : R.R = c • ((v:ℂ) • 1 + Complex.I • K)) (hK : Kᴴ = K)
    (hs : K * K = ((h:ℂ)^2) • 1) (B : Mat (Fin d)) :
    ((v^2+h^2:ℝ):ℂ) • Quadratic.singleton R B = ((v^2:ℝ):ℂ) • B +
      (Complex.I * v) • (B * trR K - trR K * B) + trR (K * auxHom (Fin d) (Fin p) B * K) := by
  have hc := linear_scalar hR hK hs
  have hb : trR (auxHom (Fin d) (Fin p) B * K) = B * trR K := by
    have := trace_between B 1 K; rwa [map_one,Matrix.mul_one,Matrix.mul_one] at this
  have hb' : trR (K * auxHom (Fin d) (Fin p) B) = trR K * B := by
    have := trace_between 1 B K; rwa [map_one,Matrix.one_mul,Matrix.one_mul] at this
  have h₁ : ((v^2+h^2:ℝ):ℂ) • (R.Rᴴ * auxHom (Fin d) (Fin p) B * R.R) =
      ((v^2:ℝ):ℂ) • auxHom (Fin d) (Fin p) B + (Complex.I * v) • (auxHom (Fin d) (Fin p) B * K -
        K * auxHom (Fin d) (Fin p) B) + K * auxHom (Fin d) (Fin p) B * K := by
    rw [hR,conjTranspose_smul,conjTranspose_add,conjTranspose_smul,conjTranspose_smul,hK,
      conjTranspose_one,Matrix.smul_mul,smul_mul_smul_comm,smul_smul,mul_comm _ (star c * c)]
    have hc' : star c * c * ((v^2+h^2:ℝ):ℂ) = 1 := hc
    rw [hc',one_smul]
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
      Matrix.mul_one,Complex.star_def,Complex.conj_ofReal,Complex.conj_I,smul_add,smul_smul]
    push_cast
    rw [show Complex.I * -Complex.I = 1 by rw [mul_neg,Complex.I_mul_I,neg_neg]]
    module
  rw [HalfLine.singleton_formula,← trR_smul,h₁,trR_add,trR_add,trR_smul,trR_smul,trR_sub,hb,hb',
    trace_aux]

end Average

/-- The factor by which the probe row multiplies traceless matrices on its register. -/
theorem probe_factor : ∃ q : ℝ, 0 < q ∧ ∀ v : ℝ, ∀ B : Mat (Fin d), ntr B = 0 →
    Quadratic.singleton (probeGate hS hd D v) B =
      ((1 - q/(v^2+halfWidth (site.1.val+1) (site.2+1)^2) : ℝ) : ℂ) • B := by
  let i₀ : RowIndex d := (⟨0,hd⟩,0)
  let A := unitScale ((oneBox d).aux S hS (rank_bound i₀))
  set h := halfWidth (site.1.val+1) (site.2+1) with hh
  have h₁ : 1 ≤ h := width_ge_one (Nat.succ_pos _) (Nat.succ_pos _)
  have hp : 0 < A.cT := register_positive hS (i:=i₀) (oneBox d)
  let b : Fin n := ⟨0,spin_count hS⟩
  have hT (j : Fin n) : A.T j = ((Real.sqrt 2:ℝ):ℂ) • S.V.T j := by
    change ((Real.sqrt 2:ℝ):ℂ) • (oneBox d).action (S.V.T j) = _
    rw [oneBox_action]
  have hz (v : ℝ) : ∃ z : ℝ, ∀ j, Quadratic.singleton (probeGate hS hd D v) (A.T j) = (z:ℂ) • A.T j :=
    HalfLine.spin_channel (rectangle_single hS (oneBox d) (rank_bound i₀)) hp b
      (Channel.gateAt (matches_chart (oneBox d) D hS (rank_bound i₀) (rank_bound site)) v).total
  choose z hz using hz
  have hl (v : ℝ) (B : Mat (Fin d)) : ((v^2+h^2:ℝ):ℂ) • Quadratic.singleton (probeGate hS hd D v) B =
      ((v^2:ℝ):ℂ) • B + (Complex.I * v) • (B * trR (probeSpin D) - trR (probeSpin D) * B) +
        trR (probeSpin D * auxHom (Fin d) (Fin p) B * probeSpin D) := by
    obtain ⟨c,hc⟩ := probe_linear hS hd D v
    exact linear_average hc (probeSpin_star D) (probeSpin_square D) B
  have hvh (v : ℝ) : 0 < v^2+h^2 := by nlinarith [sq_nonneg v]
  -- the value at the origin determines the constant term
  have h₀ (j : Fin n) : trR (probeSpin D * auxHom (Fin d) (Fin p) (A.T j) * probeSpin D) =
      ((h^2*z 0:ℝ):ℂ) • A.T j := by
    have := hl 0 (A.T j)
    rw [hz,smul_smul] at this
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_add,Complex.ofReal_zero,
      zero_smul,mul_zero] at this
    rw [← this]
    push_cast
    rfl
  have hn : trace (A.T b * A.T b) ≠ 0 := by
    intro e
    have ht := A.trace_orth b b
    rw [ntr,e,mul_zero,ite_eq_left rfl] at ht
    exact Complex.ofReal_ne_zero.mpr hp.ne' ht.symm
  have hv (v : ℝ) : z v = 1 - h^2*(1-z 0)/(v^2+h^2) := by
    have e₁ := hl v (A.T b)
    rw [hz,smul_smul,h₀] at e₁
    have e₂ := congrArg (fun X => trace (A.T b * X)) e₁
    simp only [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_sub,trace_add,trace_smul,trace_sub,
      smul_eq_mul] at e₂
    have e₃ : trace (A.T b * (A.T b * trR (probeSpin D))) = trace (A.T b * (trR (probeSpin D) * A.T b)) := by
      rw [← Matrix.mul_assoc (A.T b) (trR _),Matrix.trace_mul_comm (A.T b * trR _)]
    rw [e₃,sub_self,mul_zero,add_zero,← add_mul] at e₂
    have e₄ := mul_right_cancel₀ hn e₂
    have e₅ : (v^2+h^2) * z v = v^2 + h^2*z 0 := by exact_mod_cast e₄
    rw [eq_sub_iff_add_eq,← eq_sub_iff_add_eq',div_eq_iff (hvh v).ne']
    linear_combination e₅
  have hq : z 0 < 1 := by
    by_contra! hge
    obtain ⟨K,hK,hg⟩ := row_gap hS D
    have hg' := hg (Fin d) i₀ (oneBox d) 0 1 LinearMap.id (fun _ _ => rfl) (A.T b)
      (Submodule.subset_span ⟨b,rfl⟩)
    have he : Quadratic.singleton (cellGate (probeGate hS hd D 0) 1) (A.T b) = (z 0:ℂ) • A.T b := by
      rw [HalfLine.singleton_power,pow_one,hz]
    have hs := HalfLine.energy_singleton he
    have hd₀ : normalizedHS (HalfLine.defect (cellGate (probeGate hS hd D 0) 1) (A.T b)) = 0 := by
      have : normalizedHS (HalfLine.defect (cellGate (probeGate hS hd D 0) 1) (A.T b))^2 ≤ 0 := by
        rw [hs]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm this (sq_nonneg _))
    have hz₀ : normalizedHS (A.T b) = 0 := by
      refine le_antisymm ?_ (normalizedHS_nonneg _)
      refine hg'.trans (le_of_eq ?_)
      change _ * normalizedHS (HalfLine.defect (cellGate (probeGate hS hd D 0) 1) (A.T b)) = 0
      rw [hd₀,mul_zero]
    have h₂ := normalizedHS_sq (A.T b)
    rw [hz₀,A.herm b] at h₂
    have h₃ : Kpz.Rows.Gate.tauA (A.T b * A.T b) = (A.cT:ℂ) := by
      have ht := A.trace_orth b b
      rw [ite_eq_left rfl] at ht
      exact ht
    rw [h₃,Complex.ofReal_re] at h₂
    norm_num at h₂
    linarith
  refine ⟨h^2*(1-z 0),mul_pos (by positivity) (by linarith),fun v B hB => ?_⟩
  have ht : trace B = 0 := by
    have hn : (Fintype.card (Fin d) : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    exact (mul_eq_zero.mp hB).resolve_left hn
  have hj (j : Fin n) : Quadratic.singleton (probeGate hS hd D v) (S.V.T j) = (z v:ℂ) • S.V.T j := by
    have := hz v j
    rw [hT,map_smul,smul_comm] at this
    exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr (by positivity : Real.sqrt 2 ≠ 0)) this
  rw [← hv,hS.complete B ht,map_sum,smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul,hj,smul_comm]

/-- Three pairs of opposite rapidities with different factors on a cell. -/
theorem probe_nodes (m : ℕ) [NeZero m] : ∃ (x : Fin 3 → ℝ) (k : Fin 3 → ℂ), (∀ i, 0 < x i) ∧
    Function.Injective x ∧ Function.Injective k ∧ ∀ i, ∀ B : Mat (Fin d), ntr B = 0 →
      Quadratic.singleton (cellGate (probeGate hS hd D (x i)) m) B = k i • B ∧
      Quadratic.singleton (cellGate (probeGate hS hd D (-x i)) m) B = k i • B := by
  obtain ⟨q,hq,hf⟩ := probe_factor hS hd D
  set h := halfWidth (site.1.val+1) (site.2+1)
  let x (i : Fin 3) : ℝ := q + 1 + i.val
  have hx (i : Fin 3) : 0 < x i := by unfold x; positivity
  have hxi : Function.Injective x := fun i j e => by
    have : (i.val:ℝ) = j.val := by unfold x at e; linarith
    exact Fin.ext (by exact_mod_cast this)
  let f (v : ℝ) : ℝ := 1 - q/(v^2+h^2)
  have hx₁ (i : Fin 3) : q < x i^2 := by
    have : q + 1 ≤ x i := by unfold x; linarith [Nat.cast_nonneg (α:=ℝ) i.val]
    nlinarith
  have hf₀ (i : Fin 3) : 0 < f (x i) := by
    have : q/(x i^2+h^2) < 1 := (div_lt_one (by nlinarith [hx₁ i,sq_nonneg h])).mpr
      (by nlinarith [hx₁ i,sq_nonneg h])
    unfold f; linarith
  have hfi (i j : Fin 3) (e : f (x i) = f (x j)) : i = j := by
    have e₁ : q/(x i^2+h^2) = q/(x j^2+h^2) := by unfold f at e; linarith
    have p₁ : 0 < x i^2+h^2 := by nlinarith [hx₁ i,sq_nonneg h]
    have p₂ : 0 < x j^2+h^2 := by nlinarith [hx₁ j,sq_nonneg h]
    rw [div_eq_div_iff p₁.ne' p₂.ne'] at e₁
    have e₂ : x j^2 = x i^2 := by
      have := mul_left_cancel₀ hq.ne' e₁
      linarith
    exact hxi ((sq_eq_sq₀ (hx i).le (hx j).le).mp e₂.symm)
  have hc (v : ℝ) (B : Mat (Fin d)) (hB : ntr B = 0) :
      Quadratic.singleton (cellGate (probeGate hS hd D v) m) B = ((f v:ℂ)^m) • B := by
    rw [HalfLine.singleton_power]
    clear ‹NeZero m›
    induction m with
    | zero => rw [pow_zero,pow_zero,one_smul]; rfl
    | succ m ih => rw [pow_succ',mul_apply_eq_comp,ih,map_smul,hf v B hB,smul_smul,pow_succ (f v:ℂ) m]
  refine ⟨x,fun i => (f (x i):ℂ)^m,hx,hxi,fun i j e => ?_,fun i B hB => ⟨hc _ B hB,?_⟩⟩
  · have e₀ : (f (x i):ℂ)^m = (f (x j):ℂ)^m := e
    have e₁ : f (x i)^m = f (x j)^m := by exact_mod_cast e₀
    exact hfi i j ((pow_left_inj₀ (hf₀ i).le (hf₀ j).le (NeZero.ne m)).mp e₁)
  · rw [hc _ B hB]
    have : f (-x i) = f (x i) := by unfold f; rw [neg_sq]
    rw [this]

end Kpz.ThermalPressure.Kernel
