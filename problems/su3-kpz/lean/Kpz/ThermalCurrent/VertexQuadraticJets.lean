import Kpz.ThermalCurrent.VertexQuadraticPath
import Kpz.ThermalCurrent.VertexQuadraticBound

/-!
# Uniform smoothness of positive derivatives

Every positive derivative gains a factor of the inverse register
size in addition to the squared rapidity ratio. The same gain holds
for its first and second commutators with scaled charges.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped ContDiff Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

namespace Quadratic

variable (P : Quadratic V α s h)


open Kpz.ThermalRegister Kpz.ThermalRegister.Casimir

variable {M : Fin N → Mat α}

open Kpz.Lax Kpz.Setting Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary
open scoped MatrixOrder ComplexOrder InnerProductSpace

variable {ρ X Y : Mat α}

variable [NeZero d] {η : Bond d} {β u : ℝ}

open Kpz.ThermalRegister.Response Kpz.ThermalHierarchy
namespace Scaling


variable {m n : ℕ} {a b ε : ℝ} {I : Type} {L : I → Mat α}

section
open scoped Matrix.Norms.Operator

private lemma jet_affine {f g r : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hr : ContDiff ℝ ∞ r)
    (A B : Mat α) (n : ℕ) :
    BoundaryRow.jet (fun z => 1 + (f z • (1 : Mat α) + g z • A + r z • B)) (n+1) =
      iteratedDeriv (n+1) f 0 • (1 : Mat α) + iteratedDeriv (n+1) g 0 • A +
        iteratedDeriv (n+1) r 0 • B := by
  have hp := (contDiff_infty.mp hf (n+1)).contDiffAt (x:=0)
  have hq := (contDiff_infty.mp hg (n+1)).contDiffAt (x:=0)
  have ht := (contDiff_infty.mp hr (n+1)).contDiffAt (x:=0)
  have h₁ : ContDiffAt ℝ (↑(n+1:ℕ)) (fun z => f z • (1 : Mat α)) 0 := hp.smul (contDiffAt_const (c:=(1:Mat α)))
  have h₂ : ContDiffAt ℝ (↑(n+1:ℕ)) (fun z => g z • A) 0 := hq.smul (contDiffAt_const (c:=A))
  have h₃ : ContDiffAt ℝ (↑(n+1:ℕ)) (fun z => r z • B) 0 := ht.smul (contDiffAt_const (c:=B))
  have h₄ : ContDiffAt ℝ (↑(n+1:ℕ)) (fun z => f z • (1 : Mat α) + g z • A) 0 :=
    h₁.add h₂
  rw [BoundaryRow.jet,iteratedDeriv_const_add (Nat.succ_pos n),
    iteratedDeriv_fun_add h₄ h₃,iteratedDeriv_fun_add h₁ h₂,
    iteratedDeriv_smul_const hp,iteratedDeriv_smul_const hq,iteratedDeriv_smul_const ht]

end

open scoped Matrix.Norms.L2Operator
open Endpoint

private lemma scale_jet {f : ℝ → ℝ} (hf : JetEstimate m f a)
    (hx : Smooth L ε X b) (he : 0 ≤ ε) (hn : n ≤ m) :
    Smooth L ε (iteratedDeriv (n+1) f 0 • X) (a*b) := by
  rw [← Complex.coe_smul]
  refine (hx.smul _).mono he (mul_le_mul_of_nonneg_right ?_ hx.nonneg)
  rw [Complex.norm_real]
  exact hf.bound _ hn

theorem regular_gate_jets (hv : 0 < V.cT) (hh : 0 < h) (m : ℕ) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
        {s : ℕ} (P : Quadratic V α s h), 1 ≤ s → ∀ u : ℝ, (s:ℝ) ≤ u →
      Smooth (lift (alphabet P) (Fin d)) (s:ℝ)⁻¹ (P.gate u).R A ∧
      ∀ n ≤ m, Smooth (lift (alphabet P) (Fin d)) (s:ℝ)⁻¹
        (BoundaryRow.jet (fun z => (P.gate (u-z)).R) (n+1)) (B*((s:ℝ)/u)^2 / s) := by
  obtain ⟨A,hA,h₁⟩ := family hh (f:=scalar h) (fun p z ht => (regular h p z ht).1) m
  obtain ⟨B,hB,h₂⟩ := family hh (f:=linear h) (fun p z ht => (regular h p z ht).2.1) m
  obtain ⟨D,hD,h₃⟩ := family hh (f:=constant h) (fun p z ht => (regular h p z ht).2.2) m
  obtain ⟨C,hC,hp⟩ := controlled hv hh
  obtain ⟨E,hE,hg⟩ := expansions hv hh
  have hc := zero_le_one.trans hC
  have he := zero_le_one.trans hE
  let a := (d:ℝ)^2 * linear_cost V h C
  let b := (d:ℝ)^2 * (even_cost V h C + linear_cost V h C)
  have ha : 0 ≤ a := mul_nonneg (sq_nonneg _) (linear_nonneg V hh hc)
  have hb : 0 ≤ b := mul_nonneg (sq_nonneg _) (add_nonneg (even_nonneg V hh hc)
    (linear_nonneg V hh hc))
  refine ⟨2*E*(d:ℝ)^2+1,1+A+B*a+D*b,by positivity,by positivity,?_⟩
  intro α _ _ _ s P hs u hu
  have hu' : 0 < u := lt_of_lt_of_le (by exact_mod_cast hs) hu
  have hε : 0 ≤ (s:ℝ)⁻¹ := by positivity
  have hx := hg P hs u hu
  have ho := one_smooth (lift (alphabet P) (Fin d)) hε
  constructor
  · have hR := hx.shift.joint.add ho
    rw [sub_add_cancel] at hR
    refine hR.mono hε ?_
    rw [← mul_assoc,mul_comm ((d:ℝ)^2)]
    exact add_le_add_left (mul_le_of_le_one_right (by positivity) hx.size) _
  intro n hn
  have hf := h₁ hs hu
  have hl := h₂ hs hu
  have ht := h₃ hs hu
  rw [gate_coefficients P hs hu',jet_affine hf.smooth hl.smooth ht.smooth]
  have hX := ((hp P hs).leading_entries hc hs).joint
  have hY := ((hp P hs).residual_entries hc hs).joint
  refine (((scale_jet hf ho hε hn).add (scale_jet hl hX hε hn)).add
    (scale_jet ht hY hε hn)).mono hε ?_
  unfold a b
  simp only [div_eq_mul_inv]
  linarith only [show 0 ≤ ((s:ℝ)*u⁻¹)^2 * (s:ℝ)⁻¹ by positivity]

end Scaling
end Quadratic
end Kpz.ThermalCurrent
