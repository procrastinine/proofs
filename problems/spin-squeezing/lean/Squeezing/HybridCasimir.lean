module

public import Squeezing.HybridQuench
public import Squeezing.PathQuench

@[expose] public section


/-! # Collective spin algebra and the twist on the full qubit space -/

noncomputable section
namespace Squeezing.HybridCasimir
open ChainOperators SpinTraces CollectiveTraces OAT Exchange GuardHilbert
open scoped BigOperators InnerProductSpace

abbrev Single := Bool → Bool → ℂ

def localBracket (A B : Single) (a b : Bool) : ℂ :=
  ∑ c : Bool, (A a c*B c b - B a c*A c b)

theorem site_commute {N : ℕ} (A B : Single) (i j : Fin N) (h : i≠j) :
    Commute (localOp A i) (localOp B j) := by
  apply ContinuousLinearMap.ext; intro ψ
  apply PiLp.ext; intro x
  change localOp A i (localOp B j ψ) x = localOp B j (localOp A i ψ) x
  simp only [localOp_apply, Function.update_of_ne h, Function.update_of_ne h.symm, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro a _
  rw [Function.update_comm h]
  ring

theorem same_bracket {N : ℕ} (A B : Single) (i : Fin N) :
    localOp A i * localOp B i - localOp B i * localOp A i = localOp (localBracket A B) i := by
  apply ContinuousLinearMap.ext; intro ψ
  change localOp A i (localOp B i ψ) - localOp B i (localOp A i ψ) = _
  rw [same_site,same_site]
  apply PiLp.ext; intro x
  simp only [PiLp.sub_apply, localOp_apply,localBracket,Finset.sum_sub_distrib,
    sub_mul,Finset.sum_sub_distrib]

/-- The collective extension preserves the matrix commutator. -/
theorem bracket_sum (N : ℕ) (A B : Single) :
    sumLocal N A * sumLocal N B - sumLocal N B * sumLocal N A = sumLocal N (localBracket A B) := by
  unfold sumLocal
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun j i : Fin N => localOp A i * localOp B j)]
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [←Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · exact same_bracket A B i
  · intro j _ h
    exact sub_eq_zero.mpr (site_commute A B i j h.symm).eq
  · simp

def halfSpin (N : ℕ) (A : Single) : Op N := (1/2:ℂ) • sumLocal N A

theorem x_halfSpin (N : ℕ) : jx N = halfSpin N X := by
  simpa [halfSpin] using! jx_sumLocal N

theorem y_halfSpin (N : ℕ) : transverse N 1 0 = halfSpin N Y := by
  have hy : readout 0 = Y := by funext a b; simp [readout]
  simpa [halfSpin,hy] using! transverse_sumLocal N 1 0

private theorem sum_coordinate {ι : Type*} [Fintype ι] {N : ℕ} (f : ι → Space N) (x : Config N) :
    (∑ i, f i) x = ∑ i, f i x :=
  map_sum (PiLp.projₗ (𝕜:=ℂ) 2 (fun _ : Config N => ℂ) x) f Finset.univ

theorem z_halfSpin (N : ℕ) : jz N = halfSpin N Z := by
  apply ContinuousLinearMap.ext; intro ψ
  apply PiLp.ext; intro x
  change (∑ i, z x i) * ψ x =
    (1/2:ℂ)*((∑ i, localOp Z i) ψ) x
  simp only [sum_apply,sum_coordinate,Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  have hs := Function.update_eq_self i x
  rw [localOp_apply,Fintype.sum_bool]
  cases h : x i
  · rw [h] at hs
    simp [Z,sign,z,h]
    rw [hs]
    ring
  · rw [h] at hs
    simp [Z,sign,z,h]
    rw [hs]

private theorem halfBracket (N : ℕ) (A B C : Single)
    (h : ∀ i j, localBracket A B i j = (2*Complex.I)*C i j) :
    halfSpin N A*halfSpin N B - halfSpin N B*halfSpin N A = Complex.I • halfSpin N C := by
  have hh : sumLocal N (localBracket A B) = (2*Complex.I) • sumLocal N C := by
    apply ContinuousLinearMap.ext; intro ψ
    apply PiLp.ext; intro x
    simp only [sumLocal,smul_apply,sum_apply,sum_coordinate,
      PiLp.smul_apply,smul_eq_mul,Finset.mul_sum,localOp_apply,h, mul_assoc]
  have hb := bracket_sum N A B
  rw [hh] at hb
  apply ContinuousLinearMap.ext; intro ψ
  have hw := congrArg (fun K : Op N => K ψ) hb
  change sumLocal N A (sumLocal N B ψ) - sumLocal N B (sumLocal N A ψ) =
    (2*Complex.I) • sumLocal N C ψ at hw
  change (1/2:ℂ) • sumLocal N A ((1/2:ℂ) • sumLocal N B ψ) -
    (1/2:ℂ) • sumLocal N B ((1/2:ℂ) • sumLocal N A ψ) =
    Complex.I • ((1/2:ℂ) • sumLocal N C ψ)
  rw [map_smul,map_smul, ←smul_sub, ←smul_sub, hw, smul_smul, smul_smul, smul_smul]
  congr 1
  ring

/-- All three SU(2) commutation relations on the actual finite qubit space. -/
theorem spin_algebra (N : ℕ) :
    jx N*transverse N 1 0-transverse N 1 0*jx N = Complex.I • jz N ∧
    transverse N 1 0*jz N-jz N*transverse N 1 0 = Complex.I • jx N ∧
    jz N*jx N-jx N*jz N = Complex.I • transverse N 1 0 := by
  rw [x_halfSpin,y_halfSpin,z_halfSpin]
  constructor
  · apply halfBracket; intro i j; cases i <;> cases j <;> simp [localBracket,X,Y,Z,sign] <;> ring
  constructor
  · apply halfBracket; intro i j; cases i <;> cases j <;> simp [localBracket,X,Y,Z,sign] <;> ring
  · apply halfBracket; intro i j; cases i <;> cases j <;> simp [localBracket,X,Y,Z,sign] <;> ring_nf <;> norm_num [Complex.I_sq]

def casimir (N : ℕ) : Op N := (jx N)^2 + (transverse N 1 0)^2 + (jz N)^2

def twist (N : ℕ) (κ : ℝ) : Op N := ((κ/(N:ℝ):ℝ):ℂ) • (jz N)^2

theorem transverse_split (N : ℕ) (v w : ℝ) :
    transverse N v w = (v:ℂ) • transverse N 1 0 + (w:ℂ) • jz N := by
  rw [← PathQuench.transverse_z]
  simp only [transverse,Finset.smul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  ext ψ x
  change z x i * ((w:ℂ)*ψ x+(-(v:ℂ)*Complex.I)*flipUnitary i ψ x) =
    (v:ℂ)*(z x i*(0*ψ x+(-1*Complex.I)*flipUnitary i ψ x))+
    (w:ℂ)*(z x i*(1*ψ x+(-0*Complex.I)*flipUnitary i ψ x))
  ring

theorem casimir_commutes (N : ℕ) (u v w : ℝ) :
    Commute (casimir N) (FieldRotation.spin (N:=N) u v w) := by
  obtain ⟨h₁,h₂,h₃⟩ := spin_algebra N
  obtain ⟨hx,hy,hz⟩ := Protection.spin_casimir _ _ _ h₁ h₂ h₃
  rw [FieldRotation.spin,transverse_split]
  exact (HybridQuench.commute_scalar hx.symm _).symm.add_right
    ((HybridQuench.commute_scalar hy.symm _).symm.add_right
      (HybridQuench.commute_scalar hz.symm _).symm)

theorem casimir_twist (N : ℕ) (κ : ℝ) : Commute (casimir N) (twist N κ) := by
  obtain ⟨h₁,h₂,h₃⟩ := spin_algebra N
  obtain ⟨_,_,hz⟩ := Protection.spin_casimir _ _ _ h₁ h₂ h₃
  exact (HybridQuench.commute_scalar (hz.pow_right 2).symm _).symm

theorem casimir_hermitian (N : ℕ) (a b : Space N) :
    ⟪casimir N a,b⟫_ℂ = ⟪a,casimir N b⟫_ℂ := by
  have hs (A : Op N) (sym : ∀ u v, ⟪A u,v⟫_ℂ=⟪u,A v⟫_ℂ) (u v : Space N) :
      ⟪(A^2) u,v⟫_ℂ=⟪u,(A^2) v⟫_ℂ := (sym (A u) v).trans (sym u (A v))
  simp only [casimir, add_apply,inner_add_left,inner_add_right,
    hs _ (jx_symmetric (N:=N)), hs _ (transverse_symmetric (N:=N) 1 0),
    ←PathQuench.transverse_z, hs _ (transverse_symmetric (N:=N) 0 1)]

theorem xy_split (N : ℕ) (κ : ℝ) :
    HybridQuench.xy N κ = ((-κ/(N:ℝ):ℝ):ℂ) • casimir N + twist N κ := by
  dsimp only [HybridQuench.xy, casimir,twist]
  rw [smul_add (a:=((-κ/(N:ℝ):ℝ):ℂ)) _ _]
  apply ContinuousLinearMap.ext; intro ψ
  apply PiLp.ext; intro x
  simp only [add_apply,smul_apply,PiLp.add_apply,
    PiLp.smul_apply,smul_eq_mul, neg_div,Complex.ofReal_neg]
  ring

theorem xy_mean (N : ℕ) (κ : ℝ) (A : Op N) (hA : Commute (casimir N) A) (ψ : Space N) (t : ℝ) :
    expval A (Protection.schrodinger (HybridQuench.xy N κ) t ψ) =
      expval A (Protection.schrodinger (twist N κ) t ψ) := by
  rw [xy_split]
  apply Protection.extra_commuting_hamiltonian
  · intro a b
    simp only [smul_apply, inner_smul_left,inner_smul_right,
      Complex.conj_ofReal,casimir_hermitian]
  · exact HybridQuench.commute_scalar (casimir_twist N κ) _
  · exact HybridQuench.commute_scalar hA _

/-- The actual graph Hamiltonian conserves the uniform axial charge. -/
theorem charge_invariant {N : ℕ} {Edge : Type*} [Fintype Edge] (l r : Edge → Fin N)
    (J : Edge → ℝ) (κ : ℝ) :
    Commute (HybridQuench.exchange l r J + HybridQuench.xy N κ) (jz N) := by
  have hs : HybridQuench.SpatiallyInvariant (jz N) := by
    rw [←PathQuench.transverse_z]
    exact HybridQuench.transverse_invariant N 0 1
  have hz : Commute (casimir N) (jz N) := by
    obtain ⟨h₁,h₂,h₃⟩ := spin_algebra N
    exact (Protection.spin_casimir _ _ _ h₁ h₂ h₃).2.2
  rw [xy_split]
  exact (HybridQuench.exchange_commutes _ _ _ _ hs).add_left
    ((HybridQuench.commute_scalar hz _).add_left
      (HybridQuench.commute_scalar ((Commute.refl (jz N)).pow_left 2) _))

theorem hybrid_hermitian {N : ℕ} {Edge : Type*} [Fintype Edge] (l r : Edge → Fin N)
    (J : Edge → ℝ) (κ : ℝ) (a b : Space N) :
    ⟪(HybridQuench.exchange l r J + HybridQuench.xy N κ) a,b⟫_ℂ =
      ⟪a,(HybridQuench.exchange l r J + HybridQuench.xy N κ) b⟫_ℂ := by
  have hs (A : Op N) (sym : ∀ u v, ⟪A u,v⟫_ℂ=⟪u,A v⟫_ℂ) (u v : Space N) :
      ⟪(A^2) u,v⟫_ℂ=⟪u,(A^2) v⟫_ℂ := (sym (A u) v).trans (sym u (A v))
  simp only [HybridQuench.xy,add_apply, smul_apply,
    inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    HybridQuench.exchange_hermitian, hs _ (jx_symmetric (N:=N)),
    hs _ (transverse_symmetric (N:=N) 1 0)]

/-- The collective mean and variance of the full graph Hamiltonian are exactly
those of diagonal one-axis twisting on every input vector at every time. -/
theorem moments {N : ℕ} {Edge : Type*} [Fintype Edge] (left right : Edge → Fin N)
    (J : Edge → ℝ) (κ u v w : ℝ) (ψ : Space N) (t : ℝ) :
    let A := FieldRotation.spin (N:=N) u v w
    let hybridState := Protection.schrodinger (HybridQuench.exchange left right J + HybridQuench.xy N κ) t ψ
    let twistState := Protection.schrodinger (twist N κ) t ψ
    expval A hybridState = expval A twistState ∧
      variance A hybridState = variance A twistState := by
  obtain ⟨hm,hv⟩ := HybridQuench.moments left right J κ u v w ψ t
  have hc := casimir_commutes N u v w
  have h1 := xy_mean N κ _ hc ψ t
  have h2 := xy_mean N κ _ (hc.mul_right hc) ψ t
  refine ⟨hm.trans h1, hv.trans ?_⟩
  unfold variance
  change expval (_ * _) _ - _ = expval (_ * _) _ - _
  rw [h1,h2]

/-- Exact computational-basis phase of the comparison dynamics. -/
theorem twist_amplitude {N : ℕ} (κ t : ℝ) (ψ : Space N) (x : Config N) :
    Protection.schrodinger (twist N κ) t ψ x =
      ketPhase (t*κ/N) (SpinBath.bathCharge x) * ψ x := by
  let d := ((κ/(N:ℝ):ℝ):ℂ) * (∑ i, z x i)^2
  have hd (v : Space N) : (EuclideanSpace.proj x) (twist N κ v) = d * (EuclideanSpace.proj x) v := by
    change ((κ/(N:ℝ):ℝ):ℂ) *((∑ i,z x i)*((∑ i,z x i)*v x)) = _ * v x
    dsimp only [d]
    ring
  have h := Protection.diagonal_coordinate (twist N κ) (EuclideanSpace.proj x) d hd ψ t
  change Protection.schrodinger (twist N κ) t ψ x = Complex.exp _ * ψ x at h
  rw [h]
  unfold d ketPhase
  rw [ChainPhase.z_sum]
  push_cast
  congr 2
  ring

end Squeezing.HybridCasimir
