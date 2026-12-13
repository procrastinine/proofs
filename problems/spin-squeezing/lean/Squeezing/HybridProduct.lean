module

public import Squeezing.HybridMatch
public import Squeezing.HybridCasimir
public import Squeezing.ThermalQuench

@[expose] public section


/-! # Hybrid product energy on the computational Hilbert space -/
noncomputable section
namespace Squeezing.HybridProduct
open ChainOperators Exchange GuardHilbert
open scoped BigOperators InnerProductSpace
variable {N : ℕ}

def amp (s u : Bool) : ℂ :=
  ThermalQuench.basisPhase s u / (Real.sqrt 2 : ℝ)

def ket (b : Config N) : Space N := WithLp.toLp 2 (fun x => ∏ i, amp (b i) (x i))

private theorem amp_inner (s t : Bool) :
    (∑ u, amp t u * star (amp s u)) = if s=t then 1 else 0 := by
  have h : ((Real.sqrt 2 : ℝ):ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  cases s <;> cases t <;>
    simp [amp,ThermalQuench.basisPhase,ThermalQuench.sgn] <;>
    field_simp <;> first | ring1 | linear_combination -h

theorem ket_inner (b c : Config N) : ⟪ket b,ket c⟫_ℂ = if b=c then 1 else 0 := by
  rw [PiLp.inner_apply]
  change (∑ x : Config N, (∏ i, amp (c i) (x i)) * star (∏ i, amp (b i) (x i))) = _
  simp_rw [star_prod,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin N) (u : Bool) => amp (c i) u * star (amp (b i) u))]
  simp_rw [amp_inner]
  rw [Fintype.prod_ite_zero]
  simp [funext_iff]

theorem ket_norm (b : Config N) : ‖ket b‖ = 1 := by
  have h := @norm_sq_eq_re_inner ℂ (Space N) _ _ _ (ket b)
  change ‖ket b‖^2 = (⟪ket b,ket b⟫_ℂ).re at h
  rw [ket_inner,ite_eq_left rfl,Complex.one_re] at h
  nlinarith [norm_nonneg (ket b)]

theorem permute_ket (p : Equiv.Perm (Fin N)) (b : Config N) :
    permute p (ket b) = ket (fun i => b (p.symm i)) := by
  apply PiLp.ext; intro x
  change (∏ i, amp (b i) (x (p i))) = ∏ i, amp (b (p.symm i)) (x i)
  simpa using! Equiv.prod_comp p (fun i => amp (b (p.symm i)) (x i))

private theorem swap_eq_iff (i j : Fin N) (b : Config N) :
    b = (fun k => b ((Equiv.swap i j).symm k)) ↔ b i = b j := by
  constructor
  · intro h
    simpa using! congrFun h i
  · intro h; funext k
    by_cases hi : k=i
    · subst k; simp [h]
    by_cases hj : k=j
    · subst k; simp [h]
    simp [Equiv.swap_apply_of_ne_of_ne hi hj]

/-- Isotropic exchange on a signed X-product is precisely the graph cut. -/
theorem exchange_expect {Edge : Type*} [Fintype Edge] (l r : Edge→Fin N) (J : Edge→ℝ)
    (b : Config N) :
    expval (HybridQuench.exchange l r J) (ket b) = HybridMatch.cut l r J b := by
  rw [HybridQuench.exchange_form]
  apply Finset.sum_congr rfl
  intro e _
  rw [norm_sub_sq (𝕜:=ℂ),(permute _).norm_map,ket_norm,permute_ket,ket_inner]
  by_cases h : b (l e)=b (r e)
  · rw [ite_eq_left ((swap_eq_iff _ _ _).2 h)]
    norm_num [h]
  · rw [ite_eq_right (fun he => h ((swap_eq_iff _ _ _).1 he))]
    simp [h]

private theorem amp_flip (s u : Bool) :
    amp s (!u) = (ThermalQuench.sgn s : ℂ)*amp s u := by
  cases s <;> cases u <;> simp [amp,ThermalQuench.basisPhase,ThermalQuench.sgn,div_eq_mul_inv]

private theorem amp_z (s u : Bool) :
    (if u then (1/2:ℂ) else -1/2)*amp s u = (1/2:ℂ)*amp (!s) u := by
  cases s <;> cases u <;> simp [amp,ThermalQuench.basisPhase,ThermalQuench.sgn,div_eq_mul_inv]

/-- Each factor is a Pauli-X eigenstate with its specified sign. -/
theorem flip_eigen (i : Fin N) (b : Config N) :
    flipUnitary i (ket b) = (ThermalQuench.sgn (b i):ℂ) • ket b := by
  apply PiLp.ext; intro x
  change (∏ j, amp (b j) (if j=i then !(x j) else x j)) =
    (ThermalQuench.sgn (b i):ℂ) * ∏ j, amp (b j) (x j)
  rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ←Finset.prod_erase_mul _ (fun j => amp (b j) (x j)) (Finset.mem_univ i)]
  have he : (∏ j ∈ Finset.univ.erase i, amp (b j) (if j=i then !(x j) else x j)) =
      ∏ j ∈ Finset.univ.erase i, amp (b j) (x j) :=
    Finset.prod_congr rfl (fun j hj => by rw [ite_eq_right (Finset.ne_of_mem_erase hj)])
  rw [he]
  simp only [ite_true,amp_flip]
  ring

/-- Z flips an X polarization and introduces the spin-half factor. -/
theorem z_ket (i : Fin N) (b : Config N) :
    diagonal (fun x => z x i) (ket b) = (1/2:ℂ) • ket (flip i b) := by
  apply PiLp.ext; intro x
  change z x i * (∏ j,amp (b j) (x j)) =
    (1/2:ℂ) * ∏ j, amp (if j=i then !(b j) else b j) (x j)
  rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ←Finset.prod_erase_mul _ (fun j => amp (if j=i then !(b j) else b j) (x j)) (Finset.mem_univ i)]
  have he : (∏ j ∈ Finset.univ.erase i, amp (if j=i then !(b j) else b j) (x j)) =
      ∏ j ∈ Finset.univ.erase i, amp (b j) (x j) :=
    Finset.prod_congr rfl (fun j hj => by rw [ite_eq_right (Finset.ne_of_mem_erase hj)])
  rw [he]
  simp only [ite_true,z]
  linear_combination (∏ j ∈ Finset.univ.erase i, amp (b j) (x j)) * amp_z (b i) (x i)

theorem jx_eigen (b : Config N) :
    jx N (ket b) = (((∑ i, ThermalQuench.sgn (b i))/2:ℝ):ℂ) • ket b := by
  have hsite (i : Fin N) : sx i (ket b) = ((ThermalQuench.sgn (b i):ℂ)/2) • ket b := by
    change (1/2:ℂ) • flipUnitary i (ket b) = _
    rw [flip_eigen,smul_smul]; congr 1; ring
  simp only [jx,sum_apply,hsite,←Finset.sum_smul,←Finset.sum_div]
  push_cast
  rfl

def cy (s : Bool) : ℂ := -Complex.I*(ThermalQuench.sgn s:ℂ)/2

theorem sy_action (i : Fin N) (b : Config N) :
    transverseSite i 1 0 (ket b) = (cy (b i)) • ket (flip i b) := by
  change diagonal (fun x => z x i) (((0:ℝ):ℂ) • ket b +
    (-((1:ℝ):ℂ)*Complex.I) • flipUnitary i (ket b)) = _
  simp only [Complex.ofReal_zero,Complex.ofReal_one,zero_smul,zero_add,flip_eigen,
    map_smul,z_ket,smul_smul]
  congr 1
  unfold cy
  ring

private theorem different_flip (i j : Fin N) (b : Config N) : flip i b = flip j b ↔ i=j := by
  constructor
  · intro h; by_contra hn
    have hh := congrFun h i
    simp [ChainOperators.flip,hn] at hh
  · intro h; rw [h]

theorem y_square (b : Config N) :
    ⟪ket b,((transverse N 1 0)^2) (ket b)⟫_ℂ = (N:ℂ)/4 := by
  change ⟪ket b,transverse N 1 0 (transverse N 1 0 (ket b))⟫_ℂ = _
  rw [←transverse_symmetric]
  simp only [transverse,sum_apply,sy_action,sum_inner,inner_sum,
    inner_smul_left,inner_smul_right,ket_inner,different_flip]
  have hdiag (i : Fin N) :
      (∑ j, cy (b i) * (starRingEnd ℂ (cy (b j)) * (if j=i then 1 else 0))) = 1/4 := by
    calc
      _ = ∑ j, if j=i then cy (b i)*starRingEnd ℂ (cy (b j)) else 0 :=
        Finset.sum_congr rfl (fun j _ => by split_ifs <;> simp)
      _ = _ := by
        simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
        cases b i <;> norm_num [cy,ThermalQuench.sgn,Complex.I_mul_I] <;>
          rw [map_ofNat] <;> linear_combination -(1/4:ℂ)*Complex.I_mul_I
  simp only [Finset.mul_sum]
  simp_rw [hdiag]
  simp; ring

theorem ket_product (b : Config N) : Conjecture.IsProduct (ket b) := by
  refine ⟨fun i => amp (b i),?_,fun _ => rfl⟩
  intro i
  have h := congrArg Complex.re (amp_inner (b i) (b i))
  rw [ite_eq_left rfl, Fintype.sum_bool] at h
  simp only [Complex.add_re, Complex.one_re] at h
  have hx (z : ℂ) : (z * star z).re = Complex.normSq z := by
    change (z * (starRingEnd ℂ) z).re = _
    rw [mul_comm,←Complex.normSq_eq_conj_mul_self,Complex.ofReal_re]
  simpa only [hx] using! h

theorem ket_coord (b x : Config N) :
    ket b x = (∏ i,ThermalQuench.basisPhase (b i) (x i))*plusX N x := by
  have hp (n : ℕ) : Real.sqrt ((2:ℝ)^n) = (Real.sqrt 2)^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,Real.sqrt_mul (by positivity),ih,pow_succ]
  have hcard : Fintype.card (Config N) = 2^N := by simp [Config]
  change (∏ i, ThermalQuench.basisPhase (b i) (x i) / (Real.sqrt 2 : ℝ)) =
    _ * (((Real.sqrt (Fintype.card (Config N):ℝ))⁻¹:ℝ):ℂ)
  simp [hcard,hp,div_eq_mul_inv,Finset.prod_mul_distrib]

theorem oat_coord (b x : Config N) (κ t : ℝ) :
    Protection.schrodinger (HybridCasimir.twist N κ) t (ket b) x =
      (∏ i,ThermalQuench.basisPhase (b i) (x i))*SpinTraces.ideal (t*κ/N) N x := by
  rw [HybridCasimir.twist_amplitude,ket_coord]
  change _ = _ * (OAT.ketPhase _ (SpinBath.bathCharge x) * plusX N x)
  ring

theorem x_square (b : Config N) :
    ⟪ket b,((jx N)^2) (ket b)⟫_ℂ = ((((∑ i,ThermalQuench.sgn (b i))/2)^2:ℝ):ℂ) := by
  change ⟪ket b,jx N (jx N (ket b))⟫_ℂ = _
  rw [jx_eigen,map_smul,jx_eigen,inner_smul_right,inner_smul_right,ket_inner,ite_eq_left rfl]
  push_cast; ring

theorem xy_expect (hN : 0<N) (κ : ℝ) (b : Config N) :
    expval (HybridQuench.xy N κ) (ket b) = -κ*N*ThermalMatch.productOrder b := by
  have hn : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  let q : ℝ := ∑ i,ThermalQuench.sgn (b i)
  have hs : (∑ i, if b i then (1:ℝ) else -1)=(q/N)*N := by rw [div_mul_cancel₀ _ hn];rfl
  rw [ThermalMatch.product_order_eq hN b (q/N) hs]
  simp only [expval,HybridQuench.xy,smul_apply,add_apply,
    inner_smul_right,inner_add_right,x_square,y_square,Complex.re_ofReal_mul,
    Complex.add_re,Complex.ofReal_re,Complex.div_ofNat_re,Complex.natCast_re]
  change (-κ/N)*((q/2)^2+N/4) = _
  field_simp;ring

/-- The graph-cut and planar-order formula is the expectation of the
microscopic N-qubit Hamiltonian in this single pure product. -/
theorem energy_eq {Edge : Type*} [Fintype Edge] (hN : 0<N) (l r : Edge→Fin N)
    (J : Edge→ℝ) (κ : ℝ) (b : Config N) :
    expval (HybridQuench.exchange l r J + HybridQuench.xy N κ) (ket b) =
      HybridMatch.productEnergy l r J κ b := by
  have h : expval (HybridQuench.exchange l r J + HybridQuench.xy N κ) (ket b) =
      expval (HybridQuench.exchange l r J) (ket b) + expval (HybridQuench.xy N κ) (ket b) := by
    simp only [expval,add_apply,inner_add_right,Complex.add_re]
  rw [h,exchange_expect,xy_expect hN,HybridMatch.productEnergy]
  ring

end Squeezing.HybridProduct
