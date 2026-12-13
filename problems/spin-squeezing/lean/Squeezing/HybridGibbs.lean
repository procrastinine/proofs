module

public import Squeezing.HybridProduct
public import Squeezing.HybridCap
public import Mathlib.Analysis.InnerProductSpace.Trace

@[expose] public section


/-! # Computational Gibbs trace and the variational energy bound -/
noncomputable section
namespace Squeezing.HybridGibbs
open ChainOperators Exchange GuardHilbert Conjecture
open scoped InnerProductSpace BigOperators
variable {N : ℕ} {ι : Type*} [Fintype ι]

theorem trace_eq (A : Op N) :
    basisTrace A = LinearMap.trace ℂ (Space N) A.toLinearMap := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Config N) ℂ)]
  unfold basisTrace
  apply Finset.sum_congr rfl
  intro i _
  simp [EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left]

theorem exp_eigen (T : Op N) (v : Space N) (c : ℂ) (h : T v=c • v) :
    NormedSpace.exp T v = Complex.exp c • v := by
  have hp (n : ℕ) : (T^n) v=c^n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      change T ((T^n) v) = _
      rw [ih,map_smul,h,smul_smul,pow_succ]
  let ev := ContinuousLinearMap.apply ℂ (Space N) v
  have h₁ := (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) T).map ev.toAddMonoidHom ev.continuous
  let cv := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  have h₂ := (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) c).map cv.toAddMonoidHom cv.continuous
  rw [←Complex.exp_eq_exp_ℂ] at h₂
  apply h₁.unique
  convert! h₂ using 1
  funext n
  change (n.factorial:ℂ)⁻¹ • (T^n) v = (((n.factorial:ℂ)⁻¹ * c^n):ℂ) • v
  rw [hp,smul_smul]

/-- Ordinary Gibbs expectation is a convex combination of actual energy
eigenvector expectations, for any observable A. -/
theorem gibbs_diagonal (H A : Op N) (β : ℝ) (b : OrthonormalBasis ι ℂ (Space N))
    (E : ι→ℝ) (he : ∀ i, H (b i)=(E i:ℂ) • b i) :
    gibbs H A β =
      (∑ i, Real.exp (-β*E i)*expval A (b i))/(∑ i,Real.exp (-β*E i)) := by
  let W := NormedSpace.exp ((-β:ℂ) • H)
  let w i := Real.exp (-β*E i)
  have hw (i : ι) : W (b i) = (w i:ℂ) • b i := by
    dsimp only [W]
    rw [exp_eigen _ _ ((-β:ℂ)*(E i)) (by change (- (β:ℂ)) • H (b i) = _; rw [he,smul_smul])]
    simp [w,Complex.ofReal_exp]
  have hswap : basisTrace (W*A)=basisTrace (A*W) := by
    rw [trace_eq,trace_eq]
    exact LinearMap.trace_mul_comm ℂ W.toLinearMap A.toLinearMap
  have htr : basisTrace W = ((∑ i,w i:ℝ):ℂ) := by
    rw [trace_eq,LinearMap.trace_eq_sum_inner _ b,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    change inner ℂ (b i) (W (b i))=_
    rw [hw,inner_smul_right,inner_self_eq_norm_sq_to_K,b.norm_eq_one]
    simp
  have hnum : basisTrace (A*W) = ∑ i, (w i:ℂ)*inner ℂ (b i) (A (b i)) := by
    rw [trace_eq,LinearMap.trace_eq_sum_inner _ b]
    apply Finset.sum_congr rfl
    intro i _
    change inner ℂ (b i) (A (W (b i)))=_
    rw [hw,map_smul,inner_smul_right]
  change (basisTrace (W*A)/basisTrace W).re = _
  rw [hswap,htr,hnum,Complex.div_ofReal_re,Complex.re_sum]
  simp only [Complex.re_ofReal_mul,expval,w]

theorem eigenbasis (H : Op N) (hH : H.toLinearMap.IsSymmetric) :
    ∃ (b : OrthonormalBasis (Fin (2^N)) ℂ (Space N)) (E : Fin (2^N) → ℝ),
      ∀ i, H (b i)=(E i:ℂ) • b i := by
  have hd : Module.finrank ℂ (Space N)=2^N := by simp [Space,finrank_euclideanSpace,Config]
  exact ⟨hH.eigenvectorBasis hd,hH.eigenvalues hd,hH.apply_eigenvectorBasis hd⟩

theorem level_expval (H : Op N) (v : Space N) (r : ℝ)
    (hv : ‖v‖=1) (he : H v=(r:ℂ) • v) : expval H v=r := by
  simp only [expval,he,inner_smul_right,inner_self_eq_norm_sq_to_K,hv]
  simp

theorem trial_above_level (H : Op N) (hH : H.toLinearMap.IsSymmetric)
    (b : OrthonormalBasis ι ℂ (Space N)) (E : ι→ℝ) (he : ∀ i,H (b i)=(E i:ℂ) • b i)
    (g : Space N) (hg : ‖g‖=1) [Nonempty ι] :
    ∃ j, E j ≤ expval H g := by
  have hpart (i : ι) : (⟪g,b i⟫_ℂ * ⟪b i,H g⟫_ℂ).re =
      E i * ‖⟪b i,g⟫_ℂ‖^2 := by
    have hh : ⟪b i,H g⟫_ℂ = ⟪H (b i),g⟫_ℂ := (hH _ _).symm
    rw [hh,he,inner_smul_left,Complex.conj_ofReal,←mul_left_comm]
    rw [Complex.re_ofReal_mul]
    congr 1
    have hcon : (starRingEnd ℂ) (inner ℂ (b i) g) = inner ℂ g (b i) := inner_conj_symm _ _
    rw [←hcon,←Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.sq_norm]
  have hsum := congrArg Complex.re (b.sum_inner_mul_inner g (H g))
  simp only [Complex.re_sum,hpart] at hsum
  have hmass := b.sum_sq_norm_inner_right g
  rw [hg,one_pow] at hmass
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image (Finset.univ : Finset ι) E Finset.univ_nonempty
  refine ⟨j,?_⟩
  calc
    E j = ∑ i, E j*‖⟪b i,g⟫_ℂ‖^2 := by rw [←Finset.mul_sum,hmass,mul_one]
    _ ≤ ∑ i, E i*‖⟪b i,g⟫_ℂ‖^2 :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hj i (Finset.mem_univ _)) (sq_nonneg _))
    _ = _ := hsum

/-- Gibbs variational energy bound against every normalized pure trial, on
exactly the trace of the operator exponential used in Conjecture.gibbs. -/
theorem energy_entropy (H : Op N) (hH : H.toLinearMap.IsSymmetric) (β : ℝ) (hβ : 0<β)
    (g : Space N) (hg : ‖g‖=1) :
    gibbs H H β ≤ expval H g + N*Real.log 2/β := by
  obtain ⟨b,E,he⟩ := eigenbasis H hH
  let : NeZero (2^N) := ⟨by positivity⟩
  obtain ⟨j,hj⟩ := trial_above_level H hH b E he g hg
  have h := OATOrder.entropy_bound β (fun i => -E i) j
  have hm : OATOrder.gibbsMean β (fun i => -E i) = -gibbs H H β := by
    rw [gibbs_diagonal H H β b E he]
    simp only [OATOrder.gibbsMean,level_expval H _ _ (b.norm_eq_one _) (he _),
      mul_neg,neg_mul,Finset.sum_neg_distrib,neg_div]
  have hd : Real.log (Fintype.card (Fin (2^N)):ℝ) = (N:ℝ)*Real.log 2 := by
    simp [Real.log_pow]
  rw [hd,hm] at h
  apply (mul_le_mul_iff_of_pos_right hβ).mp
  rw [add_mul,div_mul_cancel₀ _ hβ.ne']
  nlinarith only [h,mul_le_mul_of_nonneg_right hj hβ.le]

/-- Every uniform bound on the expectations of an observable in unit
vectors extends to an ordinary Gibbs expectation at any temperature. -/
theorem gibbs_form_le (H A B : Op N) (hH : H.toLinearMap.IsSymmetric) (β c d : ℝ)
    (h : ∀ v : Space N, ‖v‖=1 → expval A v ≤ d+c*expval B v) :
    gibbs H A β ≤ d+c*gibbs H B β := by
  obtain ⟨b,E,he⟩ := eigenbasis H hH
  let : NeZero (2^N) := ⟨by positivity⟩
  let w i := Real.exp (-β*E i)
  let Z := ∑ i,w i
  have hz : 0<Z := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  rw [gibbs_diagonal H A β b E he,gibbs_diagonal H B β b E he]
  change (∑ i,w i * expval A (b i))/Z ≤ d+c*((∑ i,w i*expval B (b i))/Z)
  apply (div_le_iff₀ hz).2
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (h (b i) (b.norm_eq_one i)) ((Real.exp_pos _).le : 0≤w i))
  calc
    _ ≤ ∑ i,w i*(d+c*expval B (b i)) := hsum
    _ = d*Z+c*(∑ i,w i*expval B (b i)) := by
      simp only [mul_add,Finset.sum_add_distrib,mul_left_comm (w _) c,←Finset.mul_sum,
        ←Finset.sum_mul,Z,mul_comm d]
    _ = _ := by field_simp

variable {Edge : Type*} [Fintype Edge]

def planar (N : ℕ) : Op N := (jx N)^2 + (transverse N 1 0)^2

theorem planar_symm (a b : Space N) : ⟪planar N a,b⟫_ℂ=⟪a,planar N b⟫_ℂ := by
  have hs (A : Op N) (ha : ∀ u v, inner ℂ (A u) v=inner ℂ u (A v)) :
      inner ℂ ((A^2) a) b=inner ℂ a ((A^2) b) := (ha (A a) b).trans (ha a (A b))
  simp only [planar,add_apply,inner_add_left,inner_add_right,
    hs _ (jx_symmetric (N:=N)),hs _ (transverse_symmetric (N:=N) 1 0)]

theorem hybrid_symm (l r : Edge→Fin N) (J : Edge→ℝ) (κ : ℝ) :
    (HybridQuench.exchange l r J+HybridQuench.xy N κ).toLinearMap.IsSymmetric := by
  intro a b
  change inner ℂ ((HybridQuench.exchange l r J) a + ((-κ/N:ℝ):ℂ) • planar N a) b =
    inner ℂ a ((HybridQuench.exchange l r J) b+((-κ/N:ℝ):ℂ) • planar N b)
  simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,HybridQuench.exchange_hermitian,planar_symm]

theorem hybrid_form (l r : Edge→Fin N) (J : Edge→ℝ) (κ : ℝ) (v : Space N) :
    expval (HybridQuench.exchange l r J+HybridQuench.xy N κ) v =
      expval (HybridQuench.exchange l r J) v-κ/N*expval (planar N) v := by
  change (inner ℂ v ((HybridQuench.exchange l r J) v+((-κ/N:ℝ):ℂ) • planar N v)).re = _
  simp only [inner_add_right,inner_smul_right,Complex.add_re,Complex.re_ofReal_mul,expval,neg_div]
  ring

/-- Positive exchange plus the collective XY term, on its microscopic
computational Hilbert space, has macroscopic transverse Gibbs order. -/
theorem microscopic_order {N : ℕ} (hN : 0<N) (l r : Edge→Fin N) (J : Edge→ℝ)
    (hj : ∀ e,0≤J e) (κ β : ℝ) (hκ : 0<κ) (hβ : 0<β)
    (hT : 8*Real.log 2 ≤ β*κ) :
    let H := HybridQuench.exchange l r J+HybridQuench.xy N κ
    (N:ℝ)^2/8 ≤ gibbs H ((jx N)^2+(transverse N 1 0)^2) β ∧
      gibbs H H β ≤ -κ*((N:ℝ)+1)/4+N*Real.log 2/β := by
  let H := HybridQuench.exchange l r J+HybridQuench.xy N κ
  let ψ := HybridProduct.ket (HybridMatch.spins N 0)
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have trial : expval H ψ = -κ*((N:ℝ)+1)/4 := by
    rw [show expval H ψ = _ from HybridProduct.energy_eq hN l r J κ (HybridMatch.spins N 0),
      HybridMatch.prefix_energy hN (Nat.zero_le _)]
    have hcut : HybridMatch.cut l r J (HybridMatch.spins N 0)=0 := by
      simp [HybridMatch.cut,HybridMatch.spins,ThermalMatch.prefixSigns]
    rw [hcut]; push_cast; field_simp;ring
  have hh : H.toLinearMap.IsSymmetric := hybrid_symm l r J κ
  have hu := energy_entropy H hh β hβ ψ (HybridProduct.ket_norm _)
  rw [trial] at hu
  refine ⟨?_,hu⟩
  have hQ := gibbs_form_le H ((-1:ℂ) • H) (planar N) hh β (κ/(N:ℝ)) 0 (fun v _ => by
    have h := hybrid_form l r J κ v
    have hn' : expval ((-1:ℂ) • H) v = - expval H v := by simp [expval]
    rw [hn',zero_add,h]
    linarith [HybridQuench.exchange_nonnegative l r J hj v])
  have hneg : gibbs H ((-1:ℂ) • H) β = -gibbs H H β := by
    obtain ⟨b,E,he⟩ := eigenbasis H hh
    rw [gibbs_diagonal H _ β b E he,gibbs_diagonal H H β b E he]
    simp only [expval,smul_apply,inner_smul_right,neg_one_mul,
      Complex.neg_re,mul_neg,Finset.sum_neg_distrib,neg_div]
  rw [hneg,zero_add] at hQ
  have ht' : N*Real.log 2/β ≤ κ*N/8 := by
    apply (div_le_iff₀ hβ).2
    nlinarith only [mul_le_mul_of_nonneg_left hT hn.le]
  change (N:ℝ)^2/8 ≤ gibbs H (planar N) β
  have hcross : κ*N/8 ≤ κ/N*gibbs H (planar N) β := by linarith
  have hmul := mul_le_mul_of_nonneg_left hcross hn.le
  have hc : (N:ℝ)*(κ/N*gibbs H (planar N) β)=κ*gibbs H (planar N) β := by field_simp
  rw [hc] at hmul
  apply (mul_le_mul_iff_of_pos_left hκ).mp
  linarith

theorem gibbs_lower_bound (H A : Op N) (hH : H.toLinearMap.IsSymmetric) (β d : ℝ)
    (h : ∀ v : Space N, ‖v‖=1 → d≤expval A v) : d≤gibbs H A β := by
  obtain ⟨b,E,he⟩ := eigenbasis H hH
  let : NeZero (2^N) := ⟨by positivity⟩
  rw [gibbs_diagonal H A β b E he]
  have hz := Finset.sum_pos (s:=Finset.univ) (fun (i : Fin (2^N)) _ => Real.exp_pos (-β*E i))
    Finset.univ_nonempty
  apply (le_div_iff₀ hz).2
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_comm d]
  exact mul_le_mul_of_nonneg_left (h _ (b.norm_eq_one _)) (Real.exp_pos _).le

/-- With a microscopic cap on planar angular momentum, the screened product
matches the Gibbs energy without identifying a multiplet decomposition. -/
theorem microscopic_match_of_cap {N : ℕ} (h16 : 16≤N) (l r : Edge→Fin N) (J : Edge→ℝ)
    (hj : ∀ e,0≤J e) (κ D β : ℝ) (hκ : 0<κ) (hD : 0≤D) (hβ : 0<β)
    (hdegree : ∀ k<N, HybridMatch.degree l r J k ≤ D) (hT : 8*Real.log 2 ≤ β*κ)
    (hcap : ∀ v : Space N, ‖v‖=1 →
      expval ((jx N)^2+(transverse N 1 0)^2) v ≤ (N:ℝ)*(N+2)/4) :
    let H := HybridQuench.exchange l r J+HybridQuench.xy N κ
    (N:ℝ)^2/8 ≤ gibbs H ((jx N)^2+(transverse N 1 0)^2) β ∧
    ∃ (k : ℕ) (p : ℝ), k≤N/4 ∧ 1/2≤p ∧ p≤1 ∧
      (∑ i, if HybridMatch.spins N k i then (1:ℝ) else -1)=p*N ∧
      |expval H (HybridProduct.ket (HybridMatch.spins N k))-gibbs H H β| ≤ D+κ := by
  let H := HybridQuench.exchange l r J+HybridQuench.xy N κ
  have hN : 0<N := by omega
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  obtain ⟨ho,hu⟩ := microscopic_order hN l r J hj κ β hκ hβ hT
  have hlow : -κ*((N:ℝ)+2)/4 ≤ gibbs H H β := by
    apply gibbs_lower_bound H H (hybrid_symm l r J κ) β
    intro v hv
    have h := mul_le_mul_of_nonneg_left (hcap v hv) (div_nonneg hκ.le hn.le)
    have hh : κ/N*((N:ℝ)*(N+2)/4) = κ*(N+2)/4 := by field_simp
    change κ/N*expval (planar N) v ≤ κ/N*((N:ℝ)*(N+2)/4) at h
    rw [hh] at h
    rw [show expval H v = _ from hybrid_form l r J κ v]
    linarith [HybridQuench.exchange_nonnegative l r J hj v]
  obtain ⟨k,p,hk,hp,hr,hs,hE⟩ := HybridMatch.match_gibbs h16 l r J hj κ D β
    (gibbs H H β) hκ.le hD hβ hdegree hT hlow (by linarith)
  refine ⟨ho,k,p,hk,hp,hr,hs,?_⟩
  rwa [show expval H _ = _ from HybridProduct.energy_eq hN l r J κ (HybridMatch.spins N k)]

/-- Unconditional microscopic Gibbs order and pure-product energy matching for every nonnegative exchange graph. -/
theorem microscopic_match {N : ℕ} (h16 : 16≤N) (l r : Edge→Fin N) (J : Edge→ℝ)
    (hj : ∀ e,0≤J e) (κ D β : ℝ) (hκ : 0<κ) (hD : 0≤D) (hβ : 0<β)
    (hdegree : ∀ k<N, HybridMatch.degree l r J k ≤ D) (hT : 8*Real.log 2 ≤ β*κ)
    :
    let H := HybridQuench.exchange l r J+HybridQuench.xy N κ
    (N:ℝ)^2/8 ≤ gibbs H ((jx N)^2+(transverse N 1 0)^2) β ∧
    ∃ (k : ℕ) (p : ℝ), k≤N/4 ∧ 1/2≤p ∧ p≤1 ∧
      (∑ i, if HybridMatch.spins N k i then (1:ℝ) else -1)=p*N ∧
      |expval H (HybridProduct.ket (HybridMatch.spins N k))-gibbs H H β| ≤ D+κ :=
  microscopic_match_of_cap h16 l r J hj κ D β hκ hD hβ hdegree hT HybridCap.planar_upper

end Squeezing.HybridGibbs
