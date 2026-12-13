module

public import Squeezing.HybridCasimir
public import Squeezing.HybridProduct
public import Squeezing.HybridResult
public import Squeezing.HybridGibbs
public import Squeezing.SignedReadout

@[expose] public section


/-!
# Ordinary Wineland spin squeezing under a collective XY term plus spatial exchange

The Hamiltonian, Gibbs trace and time evolution in `microscopic_ordered_quench`
all use one computational Hilbert space. The companion `ordered_quench` also
controls axial order in the coupled-spin description.
-/

noncomputable section
namespace Squeezing.HybridWitness
open ChainOperators Exchange GuardHilbert
open scoped BigOperators InnerProductSpace

private theorem zero_on {N : ℕ} (A : Op N) : (0:ℂ) • A = 0 := by
  apply ContinuousLinearMap.ext; intro ψ
  change (0:ℂ) • A ψ = 0
  exact zero_smul _ _

private theorem one_on {N : ℕ} (A : Op N) : (1:ℂ) • A = A := by
  apply ContinuousLinearMap.ext; intro ψ
  change (1:ℂ) • A ψ = A ψ
  exact one_smul _ _

private theorem x_axis (N : ℕ) : FieldRotation.spin (N:=N) 1 0 0 = jx N := by
  rw [FieldRotation.spin, HybridCasimir.transverse_split N 0 0]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, zero_on, one_on, add_zero]

private theorem y_axis (N : ℕ) : FieldRotation.spin (N:=N) 0 1 0 = Conjecture.jy N := by
  rw [FieldRotation.spin, Complex.ofReal_zero, zero_on, zero_add, Conjecture.jy]

private theorem z_axis (N : ℕ) : FieldRotation.spin (N:=N) 0 0 1 = jz N := by
  rw [FieldRotation.spin,Complex.ofReal_zero,zero_on,zero_add,PathQuench.transverse_z]

theorem witness_of_moments {N : ℕ} {ψ φ : Space N} {q : ℝ}
    (h : ∀ u v w : ℝ,
      expval (FieldRotation.spin u v w) ψ = expval (FieldRotation.spin u v w) φ ∧
      variance (FieldRotation.spin u v w) ψ = variance (FieldRotation.spin u v w) φ)
    (hw : Conjecture.squeezeWitness φ q) : Conjecture.squeezeWitness ψ q := by
  have hx : expval (jx N) ψ = expval (jx N) φ := by
    simpa only [x_axis] using! (h 1 0 0).1
  have hy : expval (Conjecture.jy N) ψ = expval (Conjecture.jy N) φ := by
    simpa only [y_axis] using! (h 0 1 0).1
  have hz : expval (jz N) ψ = expval (jz N) φ := by
    simpa only [z_axis] using! (h 0 0 1).1
  obtain ⟨hpos,u,v,w,hunit,hperp,hvar⟩ := hw
  unfold Conjecture.squeezeWitness
  dsimp only
  rw [hx,hy,hz]
  exact ⟨hpos,u,v,w,hunit,hperp, by
    change (N:ℝ)*variance (FieldRotation.spin u v w) ψ ≤ _
    rw [(h u v w).2]
    exact hvar⟩

/-- Transfer a full spin measurement from a twisted product to the graph dynamics.
The graph couplings need no sign, range or regularity assumption. -/
theorem transfer {Edge : Type*} [Fintype Edge] (n : ℕ)
    (l r : Edge → Fin (n+2)) (J : Edge → ℝ) (κ t μ : ℝ) (b : Config (n+2))
    (ha : t * κ / OAT.particles n = μ) :
    let φ := Protection.schrodinger (HybridQuench.exchange l r J +
      HybridQuench.xy (n+2) κ) t (HybridProduct.ket b)
    (expval (jx (n+2)) φ)^2 = (OAT.particles n)^2/4 *
      ThermalQuench.signedTraceContrast n μ b ∧
    ∀ q, Conjecture.squeezeWitness (SignedReadout.twisted b μ) q →
      Conjecture.squeezeWitness φ q := by
  have hangle : t*κ/((n+2:ℕ):ℝ) = μ := by simpa [OAT.particles] using ha
  have hstate : Protection.schrodinger (HybridCasimir.twist (n+2) κ) t (HybridProduct.ket b) =
      SignedReadout.twisted b μ := by
    apply PiLp.ext; intro x
    rw [HybridProduct.oat_coord,hangle]
    rfl
  let H := HybridQuench.exchange l r J + HybridQuench.xy (n+2) κ
  let φ := Protection.schrodinger H t (HybridProduct.ket b)
  have hobs (u v w : ℝ) :
      expval (FieldRotation.spin u v w) φ = expval (FieldRotation.spin u v w) (SignedReadout.twisted b μ) ∧
      variance (FieldRotation.spin u v w) φ = variance (FieldRotation.spin u v w) (SignedReadout.twisted b μ) := by
    simpa only [φ,H,hstate] using! HybridCasimir.moments l r J κ u v w (HybridProduct.ket b) t
  refine ⟨?_, fun _ => witness_of_moments hobs⟩
  have hx := (hobs 1 0 0).1
  rw [x_axis] at hx
  exact (congrArg (· ^ 2) hx).trans (SignedReadout.signed_contrast n b μ)

private theorem readout_time {Edge : Type*} [Fintype Edge] (n : ℕ)
    (l r : Edge → Fin (n+2)) (J : Edge → ℝ) (κ : ℝ) (hκ : 0<κ)
    (b : Config (n+2)) (p μ : ℝ) (hμ : 0≤μ)
    (ht : OAT.particles n*μ ≤ Real.pi/2*Real.sqrt (Real.sqrt (OAT.particles n)))
    (hc : 1/8 ≤ ThermalQuench.signedTraceContrast n μ b)
    (hq : ThermalQuench.witnessXiSq n μ p b ≤ 384/Real.sqrt (OAT.particles n)) :
    let P := OAT.particles n
    ∃ t : ℝ, let φ := Protection.schrodinger (HybridQuench.exchange l r J +
      HybridQuench.xy (n+2) κ) t (HybridProduct.ket b)
      0≤t ∧ t ≤ Real.pi/(2*κ)*Real.sqrt (Real.sqrt P) ∧
      P^2/32 ≤ (expval (jx (n+2)) φ)^2 ∧
      Conjecture.squeezeWitness φ (384/Real.sqrt P) := by
  let P := OAT.particles n
  let t := P*μ/κ
  have hP : 0<P := by dsimp [P,OAT.particles]; positivity
  have hf := transfer n l r J κ t μ b (by change t * κ / P = μ; dsimp [t]; field_simp)
  refine ⟨t,div_nonneg (mul_nonneg hP.le hμ) hκ.le,?_,?_,?_⟩
  · apply (div_le_iff₀ hκ).2
    calc P*μ ≤ Real.pi/2*Real.sqrt (Real.sqrt P) := ht
         _ = _ := by dsimp only [P]; field_simp
  · rw [hf.1]
    dsimp [P] at *
    linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg (OAT.particles n))]
  · exact hf.2 _ (SignedReadout.witness_of_bound n b μ p _ (by linarith) hq)

/-- A fixed-temperature preparation theorem at finite volume. The edge offsets
`e` describe exchange eigenvalues in total-spin multiplicity spaces. The
theorem is uniform over every admissible offset list, including that of the
graph Hamiltonian. It computes all initial energies and final observables on
the actual qubit tensor product. -/
theorem ordered_quench {Edge : Type*} [Fintype Edge] (n : ℕ) (hn : 16≤n+2)
    (l r : Edge → Fin (n+2)) (J : Edge → ℝ) (hJ : ∀ i, 0≤J i)
    (κ D β : ℝ) (hκ : 0<κ) (hD : 0≤D) (hβ : 0<β)
    (hdegree : ∀ k<n+2, HybridMatch.degree l r J k ≤ D) (hT : 8*Real.log 2 ≤ β*κ)
    (e : HybridOrder.Rows (n+2) → ℝ) (he : ∀ j, 0≤e j)
    (htop : ∀ j, (OATOrder.rows (n+2))[j]=n+2 → e j=0) :
    let H := HybridQuench.exchange l r J + HybridQuench.xy (n+2) κ
    let P := OAT.particles n
    1/8 ≤ HybridOrder.planarOrder (n+2) e κ β ∧
    HybridOrder.axialOrder (n+2) e κ β ≤ Real.log (P+1)/(β*κ*P) + 1/(4*P^2) ∧
    ∃ (b : Config (n+2)) (t : ℝ),
      let ψ := HybridProduct.ket b
      let φ := Protection.schrodinger H t ψ
      Conjecture.IsProduct ψ ∧ ‖ψ‖=1 ∧
      |expval H ψ - HybridOrder.gibbsEnergy (n+2) e κ β| ≤ D+κ ∧
      0≤t ∧ t ≤ Real.pi/(2*κ)*Real.sqrt (Real.sqrt P) ∧
      P^2/32 ≤ (expval (jx (n+2)) φ)^2 ∧
      Conjecture.squeezeWitness φ (384/Real.sqrt P) := by
  obtain ⟨horder,b,p,μ,_,_,_,hm,hμ,ht,hc,hq⟩ :=
    HybridResult.ordered_thermal_quench n hn l r J hJ κ D β hκ hD hβ hdegree hT e he htop
  obtain ⟨t,ht₀,ht₁,hx,hw⟩ := readout_time n l r J κ hκ b p μ hμ ht hc hq
  have hax := HybridOrder.axial_bound (n+2) (by omega) e κ β hκ hβ
  refine ⟨horder,by simpa [OAT.particles] using! hax,b,t,
    HybridProduct.ket_product b,HybridProduct.ket_norm b,?_,ht₀,ht₁,hx,hw⟩
  rwa [HybridProduct.energy_eq (by omega)]


/-- Every equilibrium and dynamical quantity in this theorem is calculated
on the full qubit space of the same Hamiltonian. -/
theorem microscopic_ordered_quench {Edge : Type*} [Fintype Edge] (n : ℕ) (hn : 16≤n+2)
    (l r : Edge → Fin (n+2)) (J : Edge → ℝ) (hJ : ∀ i, 0≤J i)
    (κ D β : ℝ) (hκ : 0<κ) (hD : 0≤D) (hβ : 0<β)
    (hdegree : ∀ k<n+2, HybridMatch.degree l r J k ≤ D) (hT : 8*Real.log 2 ≤ β*κ) :
    let H := HybridQuench.exchange l r J + HybridQuench.xy (n+2) κ
    let P := OAT.particles n
    P^2/8 ≤ Conjecture.gibbs H ((jx (n+2))^2+(Conjecture.jy (n+2))^2) β ∧
    ∃ (b : Config (n+2)) (t : ℝ),
      let ψ := HybridProduct.ket b
      let φ := Protection.schrodinger H t ψ
      Conjecture.IsProduct ψ ∧ ‖ψ‖=1 ∧
      |expval H ψ - Conjecture.gibbs H H β| ≤ D+κ ∧
      0≤t ∧ t ≤ Real.pi/(2*κ)*Real.sqrt (Real.sqrt P) ∧
      P^2/32 ≤ (expval (jx (n+2)) φ)^2 ∧
      Conjecture.squeezeWitness φ (384/Real.sqrt P) := by
  obtain ⟨horder,k,p,_,hp,hp1,hs,he⟩ :=
    HybridGibbs.microscopic_match hn l r J hJ κ D β hκ hD hβ hdegree hT
  let b := HybridMatch.spins (n+2) k
  have hsum : (∑ i, ThermalQuench.sgn (b i)) = p * OAT.particles n := by
    simpa only [b,ThermalQuench.sgn,OAT.particles,Nat.cast_add,Nat.cast_ofNat] using! hs
  obtain ⟨μ,hμ,ht,hc,hq⟩ := ThermalQuench.signed_scalable n (by omega) b p (by linarith) hp1 hsum
  have hp2 : (1/2:ℝ)^2 ≤ p^2 := sq_le_sq' (by linarith) hp
  have hp4 : 1/16 ≤ p^4 := by
    nlinarith only [mul_self_le_mul_self (sq_nonneg (1/2:ℝ)) hp2]
  have hN : 0 < OAT.particles n := by dsimp [OAT.particles]; positivity
  have hξ : 24/(p^4*Real.sqrt (OAT.particles n)) ≤ 384/Real.sqrt (OAT.particles n) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith only [mul_le_mul_of_nonneg_right hp4 (Real.sqrt_nonneg (OAT.particles n))]
  obtain ⟨t,ht₀,ht₁,hx,hw⟩ := readout_time n l r J κ hκ b p μ hμ ht (by linarith) (hq.trans hξ)
  refine ⟨?_,b,t,HybridProduct.ket_product b,HybridProduct.ket_norm b,he,ht₀,ht₁,hx,hw⟩
  simpa only [Conjecture.jy,OAT.particles,Nat.cast_add,Nat.cast_ofNat] using! horder

end Squeezing.HybridWitness
