module

public import Squeezing.AxialBasis
public import Squeezing.AxialSteps
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Spin ladders in a finite Hilbert space

The squared entries of the raising operator in a common eigenbasis of
the charge, the conserved energy and the intensity $R^\ast R$ determine
the thermal second moment. Degeneracy within a joint eigenspace requires
no preferred choice of basis.
-/

noncomputable section
namespace Squeezing.Axial

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The defining identities for the raising and lowering operators
associated with a self-adjoint charge. -/
structure Ladder (Q R D : V →L[ℂ] V) : Prop where
  symmetric : Q.toLinearMap.IsSymmetric
  adjoint : ∀ u v, ⟪R u, v⟫_ℂ = ⟪u, D v⟫_ℂ
  raise : Q*R - R*Q = R
  bracket : R*D - D*R = Q+Q

namespace Ladder


/-- Construct the ladder directly from the spin commutators. -/
theorem of_spin (X Y Q : V →L[ℂ] V) (hx : X.toLinearMap.IsSymmetric)
    (hy : Y.toLinearMap.IsSymmetric) (hq : Q.toLinearMap.IsSymmetric)
    (hxy : X*Y - Y*X = Complex.I • Q)
    (hyq : Y*Q - Q*Y = Complex.I • X)
    (hqx : Q*X - X*Q = Complex.I • Y) :
    Ladder Q (X + Complex.I • Y) (X - Complex.I • Y) := by
  refine ⟨hq,?_,?_,?_⟩
  · intro u v
    have hx' : ⟪X u,v⟫_ℂ = ⟪u,X v⟫_ℂ := hx u v
    have hy' : ⟪Y u,v⟫_ℂ = ⟪u,Y v⟫_ℂ := hy u v
    change ⟪X u + Complex.I • Y u,v⟫_ℂ = ⟪u,X v - Complex.I • Y v⟫_ℂ
    rw [inner_add_left,inner_sub_right,inner_smul_left,inner_smul_right,hx',hy',
      Complex.conj_I,neg_mul,sub_eq_add_neg]
  · calc
      _ = (Q*X-X*Q) - Complex.I • (Y*Q-Q*Y) := by
        simp only [add_mul,mul_add,mul_smul_comm,smul_mul_assoc,smul_sub]
        abel
      _ = _ := by rw [hqx,hyq,smul_smul,Complex.I_mul_I,neg_one_smul]; abel
  · calc
      _ = -(Complex.I • (X*Y-Y*X)) - Complex.I • (X*Y-Y*X) := by
        simp only [add_mul,mul_add,sub_mul,mul_sub,mul_smul_comm,smul_mul_assoc,smul_sub,smul_add]
        abel
      _ = _ := by rw [hxy,smul_smul,Complex.I_mul_I,neg_one_smul]; abel

variable {Q R D : V →L[ℂ] V} (l : Ladder Q R D)

include l

theorem adjoint' (u v : V) : ⟪D u, v⟫_ℂ = ⟪u, R v⟫_ℂ := by
  rw [←inner_conj_symm, ←l.adjoint, inner_conj_symm]

theorem symmetric' (u v : V) : ⟪Q u,v⟫_ℂ = ⟪u,Q v⟫_ℂ := l.symmetric u v

theorem intensity_symm : (D*R).toLinearMap.IsSymmetric := by
  intro u v
  change ⟪D (R u),v⟫_ℂ = ⟪u,D (R v)⟫_ℂ
  rw [l.adjoint',l.adjoint]

theorem commute_lower {K : V →L[ℂ] V} (hk : K.toLinearMap.IsSymmetric)
    (hkr : Commute K R) : Commute K D := by
  have hs (u v : V) : ⟪K u,v⟫_ℂ = ⟪u,K v⟫_ℂ := hk u v
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℂ
  intro v
  have h : K (R v) = R (K v) := congrArg (fun A : V →L[ℂ] V => A v) hkr.eq
  change ⟪K (D u),v⟫_ℂ = ⟪D (K u),v⟫_ℂ
  rw [hs,l.adjoint',l.adjoint',hs,h]

theorem raise_apply (u : V) : Q (R u) = R (Q u) + R u := by
  have h : Q (R u) - R (Q u) = R u :=
    congrArg (fun A : V →L[ℂ] V => A u) l.raise
  exact (sub_eq_iff_eq_add'.mp h)

theorem bracket_apply (u : V) : R (D u) = D (R u) + (Q u + Q u) := by
  have h : R (D u) - D (R u) = Q u + Q u :=
    congrArg (fun A : V →L[ℂ] V => A u) l.bracket
  exact sub_eq_iff_eq_add'.mp h

theorem charge_intensity : Commute Q (D*R) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℂ
  intro v
  change ⟪Q (D (R u)),v⟫_ℂ = ⟪D (R (Q u)),v⟫_ℂ
  have h := l.symmetric' (R u) (R v)
  rw [l.raise_apply,l.raise_apply,inner_add_left,inner_add_right] at h
  rw [l.symmetric',l.adjoint',l.adjoint']
  exact (add_right_cancel h).symm


theorem other_intensity_symm : (R*D).toLinearMap.IsSymmetric := by
  intro u v
  change ⟪R (D u),v⟫_ℂ = ⟪u,R (D v)⟫_ℂ
  rw [l.adjoint,l.adjoint']

theorem intensity_shift {u : V} {r m : ℝ}
    (hr : (D*R) u = (r:ℂ) • u) (hm : Q u = (m:ℂ) • u) :
    (R*D) u = ((r+2*m:ℝ):ℂ) • u := by
  change D (R u) = _ at hr
  change R (D u) = _
  rw [l.bracket_apply,hr,hm,←add_smul,←add_smul]
  push_cast
  rw [two_mul]

omit l in
private theorem overlap {A : V →L[ℂ] V} (hA : A.toLinearMap.IsSymmetric)
    {u v : V} {x y : ℝ}
    (hu : A u = (x:ℂ) • u) (hv : A v = (y:ℂ) • v)
    (h : ⟪u,v⟫_ℂ ≠ 0) : x = y := by
  have ht : ⟪A u,v⟫_ℂ = ⟪u,A v⟫_ℂ := hA u v
  rw [hu,hv,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at ht
  exact Complex.ofReal_injective (mul_right_cancel₀ h ht)

variable {ι : Type*} [Fintype ι] {K : V →L[ℂ] V}

/-- The raising operator generates a matrix of intensities whose sums
come from Parseval's identity in the chosen joint eigenbasis. -/
def entries (B : OrthonormalBasis ι ℂ V) (E m r : ι → ℝ)
    (hk : K.toLinearMap.IsSymmetric) (hkr : Commute K R)
    (hE : ∀ i, K (B i) = (E i : ℂ) • B i)
    (hm : ∀ i, Q (B i) = (m i : ℂ) • B i)
    (hr : ∀ i, (D*R) (B i) = (r i : ℂ) • B i) :
    Entries E m r where
  a i j := ‖⟪B j,R (B i)⟫_ℂ‖^2
  nonneg i j := sq_nonneg _
  row i := by
    rw [B.sum_sq_norm_inner_right]
    have h := @norm_sq_eq_re_inner ℂ _ _ _ _ (R (B i))
    change _ = (⟪R (B i),R (B i)⟫_ℂ).re at h
    have hi : D (R (B i)) = (r i:ℂ) • B i := hr i
    rw [h,l.adjoint,hi,inner_smul_right,inner_self_eq_norm_sq_to_K,B.norm_eq_one]
    simp
  col j := by
    simp_rw [←l.adjoint']
    rw [B.sum_sq_norm_inner_left]
    have h := @norm_sq_eq_re_inner ℂ _ _ _ _ (D (B j))
    change _ = (⟪D (B j),D (B j)⟫_ℂ).re at h
    have hj : R (D (B j)) = ((r j+2*m j:ℝ):ℂ) • B j :=
      l.intensity_shift (hr j) (hm j)
    rw [h,l.adjoint',hj,inner_smul_right,inner_self_eq_norm_sq_to_K,B.norm_eq_one]
    simp
  jump i j hij := by
    have hn : ⟪B j,R (B i)⟫_ℂ ≠ 0 := by
      intro h0
      simp [h0] at hij
    have h₁ : K (R (B i)) = (E i:ℂ) • R (B i) := by
      have h : K (R (B i)) = R (K (B i)) :=
        congrArg (fun A : V →L[ℂ] V => A (B i)) hkr.eq
      rw [h,hE,map_smul]
    have h₂ : Q (R (B i)) = ((m i+1:ℝ):ℂ) • R (B i) := by
      rw [l.raise_apply,hm,map_smul,Complex.ofReal_add,Complex.ofReal_one,add_smul,one_smul]
    have h₃ : (R*D) (R (B i)) = (r i:ℂ) • R (B i) := by
      change R ((D*R) (B i)) = _
      rw [hr,map_smul]
    exact ⟨overlap hk (hE j) h₁ hn, overlap l.symmetric (hm j) h₂ hn,
      (overlap l.other_intensity_symm (l.intensity_shift (hr j) (hm j)) h₃ hn).symm⟩

variable [FiniteDimensional ℂ V] {n : ℕ}

/-- In a suitable orthonormal basis the spin ladder can be used directly
as a family of finite transition weights. -/
theorem spectrum (hn : Module.finrank ℂ V = n)
    (hk : K.toLinearMap.IsSymmetric) (hkq : Commute K Q) (hkr : Commute K R) :
    ∃ (B : OrthonormalBasis (Fin n) ℂ V) (E m r : Fin n → ℝ),
      (∀ i, K (B i) = (E i : ℂ) • B i) ∧ (∀ i, Q (B i) = (m i : ℂ) • B i) ∧
      (∀ i, (D*R) (B i) = (r i : ℂ) • B i) ∧ Nonempty (Entries E m r) := by
  obtain ⟨B,E,m,r,hE,hm,hr⟩ := triple_basis hn K Q (D*R) hk l.symmetric l.intensity_symm
    hkq ((l.commute_lower hk hkr).mul_right hkr) l.charge_intensity
  exact ⟨B,E,m,r,hE,hm,hr,⟨l.entries B E m r hk hkr hE hm hr⟩⟩


/-- The spectral form of the bound holds in an arbitrary finite-dimensional
space. The isotropic part $K$ can have either sign and can mix any copies
of the same spin representation. -/
theorem spectral_bound (hn : Module.finrank ℂ V = n) [Nonempty (Fin n)]
    (hk : K.toLinearMap.IsSymmetric) (hkq : Commute K Q) (hkr : Commute K R)
    (a β : ℝ) (ha : 0 < a) (hβ : 0 < β) :
    ∃ (B : OrthonormalBasis (Fin n) ℂ V) (F m : Fin n → ℝ),
      (∀ i, (K + (a:ℂ) • Q^2) (B i) = (F i : ℂ) • B i) ∧
      (∀ i, Q (B i) = (m i : ℂ) • B i) ∧
      (∑ i, Real.exp (-β*F i)*m i^2)/(∑ i, Real.exp (-β*F i)) ≤
        1/(2*(β*a)) + 1/4 := by
  obtain ⟨B,E,m,r,hE,hm,_,⟨d⟩⟩ := l.spectrum hn hk hkq hkr
  let F (i : Fin n) := E i + a*m i^2
  refine ⟨B,F,m,?_,hm,?_⟩
  · intro i
    change K (B i) + (a:ℂ) • Q (Q (B i)) = _
    rw [hE,hm,map_smul,hm,smul_smul,smul_smul,←add_smul]
    simp [F,pow_two,mul_assoc]
  · have he (i : Fin n) : -β*F i = -β*E i - (β*a)*m i^2 := by unfold F; ring
    simp_rw [he]
    exact d.gibbs_moment (β*a) (mul_pos hβ ha) (fun t => -β*t)

end Ladder
end Squeezing.Axial
