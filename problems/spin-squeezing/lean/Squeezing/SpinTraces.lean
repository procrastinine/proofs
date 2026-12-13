module

public import Squeezing.ChainOperators
public import Squeezing.SpinBath

@[expose] public section


/-! # Hilbert-space realization of the OAT readout traces
The qubit Hilbert space and normalized polarized product amplitudes are those
used by the static nearest-neighbor chain theorem.
-/
noncomputable section
namespace Squeezing.SpinTraces

open ChainOperators Exchange
open scoped BigOperators InnerProductSpace

def localOp {N : ℕ} (A : Bool → Bool → ℂ) (i : Fin N) : ChainOperators.Op N :=
  (show Space N →ₗ[ℂ] Space N from
    { toFun := fun v => WithLp.toLp 2 (fun x => ∑ b : Bool, A (x i) b * v (Function.update x i b))
      map_add' := by
        intro v w; apply PiLp.ext; intro x
        change (∑ b : Bool, A (x i) b * (v (Function.update x i b)+w (Function.update x i b))) = _
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c v; apply PiLp.ext; intro x
        change (∑ b : Bool, A (x i) b * (c * v (Function.update x i b))) =
          c * ∑ b : Bool, A (x i) b * v (Function.update x i b)
        simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
    }).toContinuousLinearMap

@[simp] theorem localOp_apply {N : ℕ} (A : Bool → Bool → ℂ) (i : Fin N)
    (v : Space N) (x : Config N) :
    localOp A i v x = ∑ b : Bool, A (x i) b * v (Function.update x i b) := rfl

def ideal (μ : ℝ) (N : ℕ) : Space N :=
  WithLp.toLp 2 (fun x : Config N =>
    OAT.ketPhase μ (∑ i, if x i then (1:ℝ) else -1) * plusX N x)

theorem same_site {N : ℕ} (A B : Bool → Bool → ℂ) (i : Fin N) (v : Space N) :
    localOp A i (localOp B i v) = localOp (fun a b => ∑ c : Bool, A a c * B c b) i v := by
  apply PiLp.ext; intro x
  have hu (a b : Bool) : Function.update (Function.update x i a) i b = Function.update x i b :=
    Function.update_idem _ _ _
  simp only [localOp_apply, Function.update_self, Fintype.sum_bool]
  rw [hu true true, hu true false, hu false true, hu false false]
  ring

open SpinBath

private def bs (b : Bool) : ℝ := if b then 1 else -1

private theorem coe_bs (b : Bool) : (bs b : ℂ) = OAT.sign b := by
  cases b <;> simp [bs, OAT.sign]

private theorem density_pair {N : ℕ} (μ : ℝ) (a b : Config N) :
    star (ideal μ N a) * ideal μ N b = (2^N : ℂ)⁻¹ *
    (star (OAT.ketPhase μ (bathCharge a)) * OAT.ketPhase μ (bathCharge b)) := by
  let c : ℝ := (Real.sqrt (Fintype.card (Config N):ℝ))⁻¹
  have hcard : Fintype.card (Config N) = 2^N := by simp [Config]
  have h0 : 0 ≤ (Fintype.card (Config N) : ℝ) := by positivity
  have hc : (c:ℂ)*(c:ℂ) = (2^N:ℂ)⁻¹ := by
    have hl : c*c = ((2:ℝ)^N)⁻¹ := by
      rw [←sq, show c^2 = (Real.sqrt (Fintype.card (Config N):ℝ)^2)⁻¹ by simp [c],
        Real.sq_sqrt h0, hcard]; norm_cast
    simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat] using! congrArg Complex.ofReal hl
  change star (OAT.ketPhase μ (bathCharge a)*(c:ℂ)) *
    (OAT.ketPhase μ (bathCharge b)*(c:ℂ)) = _
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
  linear_combination ((starRingEnd ℂ) (OAT.ketPhase μ (bathCharge a)) * OAT.ketPhase μ (bathCharge b)) * hc

private theorem one_basis (n : ℕ) (μ : ℝ) (i : Fin (n+1)) (a b : Bool) :
    (∑ x : Config n, star (ideal μ (n+1) (i.insertNth a x)) *
      ideal μ (n+1) (i.insertNth b x)) = OAT.entry n μ (OAT.sign a) (OAT.sign b)/2 := by
  simp_rw [density_pair, charge_insert]
  rw [← Finset.mul_sum, bath_weight]
  rw [←coe_bs a, ←coe_bs b]
  change ((2:ℂ)^(n+1))⁻¹ * (2^n * OAT.entry n μ (bs a) (bs b)) = _
  field_simp [pow_succ]
  ring

theorem one_site (n : ℕ) (μ : ℝ) (A : Bool → Bool → ℂ) (i : Fin (n+1)) :
    ⟪ideal μ (n+1), localOp A i (ideal μ (n+1))⟫_ℂ = OAT.oneTrace n μ A := by
  rw [PiLp.inner_apply]
  change (∑ x, (∑ b : Bool, A (x i) b * ideal μ (n+1) (Function.update x i b)) *
    star (ideal μ (n+1) x)) = _
  rw [sum_insert i]
  simp only [Fin.insertNth_apply_same, Finset.sum_mul]
  unfold OAT.oneTrace
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b _
  calc
    _ = A a b * (∑ x : Config n, star (ideal μ (n+1) (i.insertNth a x)) *
        ideal μ (n+1) (i.insertNth b x)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
      rw [Fin.update_insertNth (α := fun _ => Bool) i a b x]; ring
    _ = _ := by rw [one_basis]; ring

private theorem two_basis (n : ℕ) (μ : ℝ) (i : Fin (n+2)) (k : Fin (n+1))
    (a b c d : Bool) :
    (∑ x : Config n, star (ideal μ (n+2) (i.insertNth a (k.insertNth c x))) *
      ideal μ (n+2) (i.insertNth b (k.insertNth d x))) =
      OAT.entry n μ (OAT.sign a + OAT.sign c) (OAT.sign b + OAT.sign d)/4 := by
  simp_rw [density_pair, charge_insert, ←add_assoc]
  rw [← Finset.mul_sum, bath_weight]
  rw [←coe_bs a, ←coe_bs b, ←coe_bs c, ←coe_bs d, ←Complex.ofReal_add, ←Complex.ofReal_add]
  change ((2:ℂ)^(n+2))⁻¹ * (2^n * OAT.entry n μ (bs a+bs c:ℝ) (bs b+bs d:ℝ)) = _
  field_simp [pow_succ]
  ring

private theorem interleave {n : ℕ} (F : Bool → Bool → Bool → Bool → Config n → ℂ) :
    (∑ a, ∑ c, ∑ x, ∑ b, ∑ d, F a b c d x) =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ x, F a b c d x := by
  simp only [Fintype.sum_bool, Finset.sum_add_distrib]
  abel

theorem two_sites (n : ℕ) (μ : ℝ) (A B : Bool → Bool → ℂ)
    (i j : Fin (n+2)) (hij : i ≠ j) :
    ⟪ideal μ (n+2), localOp A i (localOp B j (ideal μ (n+2)))⟫_ℂ = OAT.twoTrace n μ A B := by
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hij.symm
  let ψ := ideal μ (n+2)
  let val (a c : Bool) (x : Config n) := ψ (i.insertNth a (k.insertNth c x))
  let F (a b c d : Bool) (x : Config n) := (A a b*B c d)*(star (val a c x)*val b d x)
  have he (x : Config (n+2)) : ⟪ψ x, localOp A i (localOp B (i.succAbove k) ψ) x⟫_ℂ =
    ∑ b : Bool, ∑ d : Bool, (A (x i) b * B ((Function.update x i b) (i.succAbove k)) d) *
      (star (ψ x) * ψ (Function.update (Function.update x i b) (i.succAbove k) d)) := by
    change (∑ b : Bool, A (x i) b * ∑ d : Bool, B ((Function.update x i b) (i.succAbove k)) d *
      ψ (Function.update (Function.update x i b) (i.succAbove k) d)) * star (ψ x) = _
    simp only [Fintype.sum_bool]
    ring
  change ⟪ψ,localOp A i (localOp B (i.succAbove k) ψ)⟫_ℂ = _
  rw [PiLp.inner_apply]
  simp_rw [he]
  rw [sum_insert i]
  simp_rw [sum_insert k]
  have hblock (a c : Bool) (x : Config n) :
    (∑ b : Bool, ∑ d : Bool,
      (A ((i.insertNth (α:=fun _ => Bool) a (k.insertNth c x)) i) b *
        B ((Function.update (i.insertNth (α:=fun _ => Bool) a (k.insertNth c x)) i b) (i.succAbove k)) d) *
      (star (ψ (i.insertNth a (k.insertNth c x))) *
        ψ (Function.update (Function.update (i.insertNth (α:=fun _ => Bool) a (k.insertNth c x)) i b) (i.succAbove k) d))) =
      ∑ b : Bool, ∑ d : Bool, F a b c d x := by
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro d _
    rw [Fin.update_insertNth (α:=fun _ => Bool) i a b (k.insertNth c x),
      ←Fin.insertNth_update (α:=fun _ => Bool) i b k d (k.insertNth c x),
      Fin.update_insertNth (α:=fun _ => Bool) k c d x]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    rfl
  simp_rw [hblock]
  rw [interleave]
  unfold OAT.twoTrace
  simp only [Finset.sum_div]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro c _
  apply Finset.sum_congr rfl; intro d _
  simp only [F, val, ψ, ←Finset.mul_sum]
  rw [two_basis]
  ring

end Squeezing.SpinTraces
