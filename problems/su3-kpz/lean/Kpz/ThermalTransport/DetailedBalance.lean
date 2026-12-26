import Kpz.ThermalTransport.LocalAdjoint
import Kpz.ThermalTransport.Asymmetry
import Kpz.ThermalTransport.PacketVariance

/-!
# Detailed balance in an infinite chain

Interchanging the two observables of an equilibrium correlation changes it by an amount that is
controlled by the commutator with the Hamiltonian. In finite volume this is `gibbs_commutator`. We
take it to the infinite chain at every momentum (`momentum_commutator`) and then to every time
(`dynamic_commutator`), where the bound does not depend on the time. For a conserved charge the
commutator with the Hamiltonian is a spatial difference of the current. Therefore the spectra at
opposite momenta are reflections of each other up to an error linear in the time
(`Spectrum.Balanced`, `Charge.variance_balance`, `Charge.asymmetry_balance`).
-/

noncomputable section

open Matrix Filter Kpz.ThermalState Kpz.Setting
open scoped Topology ComplexConjugate InnerProductSpace

namespace Kpz.ThermalState
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {H : Matrix ι ι ℂ}

lemma gibbs_self (hH : Hᴴ = H) (β : ℝ) (A : Matrix ι ι ℂ) :
    gibbs H β ((centered H β A)ᴴ*centered H β A) = ThermalTransport.covariance H A A β := by
  have hc : (centered H β A)ᴴ = centered H β Aᴴ := by
    rw [centered,centered,conjTranspose_sub,conjTranspose_smul,conjTranspose_one,Complex.star_def,
      ThermalTransport.gibbs_star H _ _ hH]
  rw [hc,gibbs_centered_mul,ThermalTransport.covariance,centered,connected,connected,Matrix.mul_sub,
    Matrix.mul_smul,Matrix.mul_one,gibbs_sub,gibbs_smul,gibbs_sub,gibbs_smul,gibbs_one H _ hH]
  ring

/-- Interchanging the observables of a finite covariance. -/
theorem covariance_exchange (hH : Hᴴ = H) (β : ℝ) (A B : Matrix ι ι ℂ) :
    ‖ThermalTransport.covariance H A B β - ThermalTransport.covariance H Bᴴ Aᴴ β‖^2 ≤ β^2*
      ((ThermalTransport.covariance H (H*A-A*H) (H*A-A*H) β).re +
        (ThermalTransport.covariance H (H*A-A*H)ᴴ (H*A-A*H)ᴴ β).re)*
          ((ThermalTransport.covariance H B B β).re + (ThermalTransport.covariance H Bᴴ Bᴴ β).re) := by
  have h := gibbs_commutator hH β A (centered H β B)
  have h₁ : (centered H β B)ᴴ = centered H β Bᴴ := by
    rw [centered,centered,conjTranspose_sub,conjTranspose_smul,conjTranspose_one,Complex.star_def,
      ThermalTransport.gibbs_star H _ _ hH]
  have h₂ : centered H β B*(centered H β B)ᴴ =
      (centered H β Bᴴ)ᴴ*centered H β Bᴴ := by
    rw [← h₁,conjTranspose_conjTranspose]
  have h₃ (C : Matrix ι ι ℂ) (hC : gibbs H β C = 0) :
      gibbs H β (Cᴴ*C) = ThermalTransport.covariance H C C β := by
    rw [← gibbs_self hH,centered,hC,zero_smul,sub_zero]
  have h₄ : gibbs H β (H*A-A*H) = 0 := by
    rw [gibbs_sub,gibbs_cycle H H A β (Commute.refl _),sub_self]
  have h₅ : gibbs H β (H*A-A*H)ᴴ = 0 := by
    rw [← ThermalTransport.gibbs_star H _ _ hH,h₄,map_zero]
  have h₆ : (H*A-A*H)*(H*A-A*H)ᴴ = ((H*A-A*H)ᴴ)ᴴ*(H*A-A*H)ᴴ := by rw [conjTranspose_conjTranspose]
  rw [h₂,gibbs_self hH,gibbs_self hH,h₆,h₃ _ h₄,h₃ _ h₅] at h
  refine le_trans (le_of_eq ?_) h
  congr 2
  rw [ThermalTransport.covariance,ThermalTransport.covariance,connected,connected,centered,
    conjTranspose_conjTranspose,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,Matrix.one_mul,gibbs_sub,gibbs_sub,gibbs_sub]
  ring

end Kpz.ThermalState

namespace Kpz.ThermalTransport

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ}

lemma phase_conj (k : ℝ) (n : ℤ) : conj (ph k n) = ph (-k) n := by
  unfold ph
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal,map_intCast]
  push_cast; ring

namespace GibbsLimit
variable (G : GibbsLimit η β)

/-- Interchanging two local observables in the equilibrium covariance. -/
theorem static_commutator (v w : Loc d) :
    ‖G.Q v w - G.Q (adjoint w) (adjoint v)‖^2 ≤ β^2*
      ((G.Q (η.Kloc v) (η.Kloc v)).re + (G.Q (adjoint (η.Kloc v)) (adjoint (η.Kloc v))).re)*
        ((G.Q w w).re + (G.Q (adjoint w) (adjoint w)).re) := by
  have hr (a : Loc d) := (Complex.continuous_re.tendsto _).comp (G.converges a a 0)
  refine le_of_tendsto_of_tendsto
    (((G.converges v w 0).sub (G.converges (adjoint w) (adjoint v) 0)).norm.pow 2)
    ((((hr (η.Kloc v)).add (hr (adjoint (η.Kloc v)))).const_mul (β^2)).mul
      ((hr w).add (hr (adjoint w)))) ?_
  filter_upwards [inBox_commutator η v] with n hn
  simp only [Function.comp_apply,inBox_adjoint,hn]
  exact covariance_exchange (chain_Hermitian η n) β _ _

/-- A finite wave made of the translates of a local observable. -/
def localWave (v : Loc d) (k : ℝ) (N : ℕ) : Loc d :=
  ∑ n ∈ Finset.range N, ph k n • translate n v

lemma embed_wave (v : Loc d) (k : ℝ) (N : ℕ) :
    G.form.embed (localWave v k N) = G.equilibrium.wave (G.form.embed v) k N := by
  unfold localWave Equilibrium.wave
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul]
  exact congrArg (_ • ·) (G.form.T_embed _ _).symm

lemma adjoint_wave (v : Loc d) (k : ℝ) (N : ℕ) :
    adjoint (localWave v k N) = localWave (adjoint v) (-k) N := by
  have h (s : Finset ℕ) (f : ℕ → Loc d) : adjoint (∑ n ∈ s, f n) = ∑ n ∈ s, adjoint (f n) :=
    map_sum (AddMonoidHom.mk' adjoint adjoint_add) f s
  unfold localWave
  rw [h]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [adjoint_smul,adjoint_translate,phase_conj]

lemma commutator_wave (v : Loc d) (k : ℝ) (N : ℕ) :
    η.Kloc (localWave v k N) = localWave (η.Kloc v) k N := by
  unfold localWave
  rw [map_sum]
  exact Finset.sum_congr rfl fun n _ => by rw [map_smul,translate_commutator]

lemma wave_form (v w : Loc d) (k : ℝ) :
    Tendsto (fun N : ℕ => G.Q (localWave v k N) (localWave w k N)/N) atTop (𝓝 (G.pairing k v w)) := by
  have h := G.equilibrium.wave_limit (G.embed_local v) (G.embed_local w) k 0
  rw [← G.pairing_eq] at h
  refine h.congr fun N => ?_
  rw [G.equilibrium.time_zero,← G.embed_wave,← G.embed_wave,G.inner_embed]

/-- The covariance at the momentum `k` together with its dual at the momentum `-k`. -/
def double (k : ℝ) : InvariantForm η := (G.momentum k).sum (G.momentum (-k)).dual

lemma double_sq (k : ℝ) (v : Loc d) : ‖(G.double k).embed v‖^2 =
    (G.pairing k v v).re + (G.pairing (-k) (adjoint v) (adjoint v)).re := by
  rw [InvariantForm.norm_sq]; exact Complex.add_re _ _

/-- Interchanging two observables in the covariance at a fixed momentum. -/
theorem momentum_commutator (k : ℝ) (v w : Loc d) :
    ‖G.pairing k v w - G.pairing (-k) (adjoint w) (adjoint v)‖ ≤
      |β| * ‖(G.double k).embed (η.Kloc v)‖*‖(G.double k).embed w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,mul_pow,sq_abs,G.double_sq,G.double_sq]
  have hr (a : Loc d) (k : ℝ) := (Complex.continuous_re.tendsto _).comp (G.wave_form a a k)
  refine le_of_tendsto_of_tendsto
    (((G.wave_form v w k).sub (G.wave_form (adjoint w) (adjoint v) (-k))).norm.pow 2)
    ((((hr (η.Kloc v) k).add (hr (adjoint (η.Kloc v)) (-k))).const_mul (β^2)).mul
      ((hr w k).add (hr (adjoint w) (-k)))) (Eventually.of_forall fun N => ?_)
  have h := G.static_commutator (localWave v k N) (localWave w k N)
  rw [commutator_wave,adjoint_wave,adjoint_wave,adjoint_wave] at h
  simp only [Function.comp_apply,Complex.div_natCast_re]
  rw [← sub_div,norm_div,Complex.norm_natCast,div_pow,← add_div,← add_div]
  refine (div_le_div_of_nonneg_right h (by positivity)).trans (le_of_eq ?_)
  ring

/-- The derivative of the change of a correlation when its observables are interchanged. -/
lemma commutator_deriv (k t : ℝ) (v w : Loc d) :
    HasDerivAt (fun t => G.equilibrium.phi (G.form.embed v) (G.form.embed w) k t -
        conj (G.equilibrium.phi (G.form.embed (adjoint v)) (G.form.embed (adjoint w)) (-k) t))
      (Complex.I*(G.equilibrium.phi (G.form.embed v) (G.form.embed (η.Kloc w)) k t -
        conj (G.equilibrium.phi (G.form.embed (adjoint v)) (G.form.embed (adjoint (η.Kloc w)))
          (-k) t))) t := by
  have h₁ := G.dynamic_deriv k t v w
  have h₂ := (G.dynamic_deriv (-k) t (adjoint v) (adjoint w)).star
  refine (h₁.sub h₂).congr_deriv ?_
  have h₃ : G.form.embed (η.Kloc (adjoint w)) = (-1:ℂ) • G.form.embed (adjoint (η.Kloc w)) := by
    rw [adjoint_commutator,map_neg,neg_smul,one_smul,neg_neg]
  rw [h₃,Equilibrium.phi_smul]
  change _ = Complex.I*(_ - conj _)
  simp only [Complex.star_def,map_mul,map_neg,map_one,Complex.conj_I]
  ring

/-- **Detailed balance at every time.** Interchanging two observables in a correlation at the momentum
`k` changes it by at most the inverse temperature times the norms of the commutator of the first one
with the Hamiltonian and of the second one. The bound is the same at all times. -/
theorem dynamic_commutator (k t : ℝ) (v w : Loc d) :
    ‖G.equilibrium.phi (G.form.embed v) (G.form.embed w) k t -
      conj (G.equilibrium.phi (G.form.embed (adjoint v)) (G.form.embed (adjoint w)) (-k) t)‖ ≤
      |β| * ‖(G.double k).embed (η.Kloc v)‖*‖(G.double k).embed w‖ := by
  obtain ⟨F,hF⟩ : ∃ F, F = G.double k := ⟨_,rfl⟩
  let f (w : Loc d) (t : ℝ) := G.equilibrium.phi (G.form.embed v) (G.form.embed w) k t -
      conj (G.equilibrium.phi (G.form.embed (adjoint v)) (G.form.embed (adjoint w)) (-k) t)
  have hzero (w : Loc d) : f w 0 = G.pairing k v w - G.pairing (-k) (adjoint w) (adjoint v) := by
    change _ - conj _ = _
    rw [← G.pairing_eq,← G.pairing_eq,G.pairing_conj]
  have hadd (w u : Loc d) : f (w+u) 0 = f w 0 + f u 0 := by
    have h₁ := (G.momentum k).add_right v w u
    have h₂ := (G.momentum (-k)).add (adjoint w) (adjoint u) (adjoint v)
    change G.pairing k _ _ = G.pairing k _ _ + G.pairing k _ _ at h₁
    change G.pairing (-k) _ _ = G.pairing (-k) _ _ + G.pairing (-k) _ _ at h₂
    rw [hzero,hzero,hzero,adjoint_add,h₁,h₂]; ring
  have hsmul (z : ℂ) (w : Loc d) : f (z • w) 0 = z*f w 0 := by
    have h₁ := (G.momentum k).smul_right z v w
    have h₂ := (G.momentum (-k)).smul (conj z) (adjoint w) (adjoint v)
    change G.pairing k _ _ = _*G.pairing k _ _ at h₁
    change G.pairing (-k) _ _ = _*G.pairing (-k) _ _ at h₂
    rw [hzero,hzero,adjoint_smul,h₁,h₂,Complex.conj_conj]; ring
  obtain ⟨c,hc⟩ : ∃ c, c = |β| * ‖F.embed (η.Kloc v)‖ := ⟨_,rfl⟩
  have hc₀ : 0 ≤ c := by rw [hc]; positivity
  obtain ⟨T,hT,he⟩ := F.extend_bounded
    ({ toFun := fun w => f w 0, map_add' := hadd, map_smul' := hsmul } : Loc d →ₗ[ℂ] ℂ) hc₀
    (fun w => by
      change ‖f w 0‖ ≤ _
      rw [hzero,hc,hF]
      exact G.momentum_commutator k v w)
  change ∀ w, T (F.embed w) = f w 0 at he
  have hd (w : Loc d) (t : ℝ) : HasDerivAt (f w) (Complex.I*f (η.Kloc w) t) t :=
    G.commutator_deriv k t v w
  have hb (w : Loc d) (t : ℝ) : ‖f w t‖ ≤ (2*‖F.embed v‖)*‖F.embed w‖ := by
    have h₁ (u : Loc d) : ‖(G.momentum k).embed u‖ ≤ ‖F.embed u‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),hF,double,InvariantForm.norm_sum_sq]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have h₂ (u : Loc d) : ‖(G.momentum (-k)).embed (adjoint u)‖ ≤ ‖F.embed u‖ := by
      rw [← InvariantForm.norm_dual,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),hF,double,
        InvariantForm.norm_sum_sq]
      exact le_add_of_nonneg_left (sq_nonneg _)
    refine (norm_sub_le _ _).trans ?_
    rw [RCLike.norm_conj]
    calc _ ≤ ‖F.embed v‖*‖F.embed w‖ + ‖F.embed v‖*‖F.embed w‖ :=
          add_le_add ((G.dynamic_cauchy k t v w).trans
              (mul_le_mul (h₁ v) (h₁ w) (norm_nonneg _) (norm_nonneg _)))
            ((G.dynamic_cauchy (-k) t (adjoint v) (adjoint w)).trans
              (mul_le_mul (h₂ v) (h₂ w) (norm_nonneg _) (norm_nonneg _)))
      _ = _ := by ring
  have hfT (w : Loc d) (t : ℝ) : f w t = T (F.U t (F.embed w)) := by
    have h := F.scalar_limit (l := (atTop : Filter ℕ))
      (f := fun _ w t => f w t - T (F.U t (F.embed w))) (D := 2*‖F.embed v‖+c)
      (fun w => Eventually.of_forall fun _ t => by
        have h₁ := (T.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (F.deriv w t)
        refine ((hd w t).sub h₁).congr_deriv ?_
        change _ - T _ = _
        rw [map_smul,map_smul,smul_eq_mul]; ring)
      (fun w => Eventually.of_forall fun _ t => by
        have h₁ := (T.le_opNorm (F.U t (F.embed w))).trans
          (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
        rw [F.group.norm_map] at h₁
        refine (norm_sub_le _ _).trans ((add_le_add (hb w t) h₁).trans ?_)
        rw [← add_mul]
        gcongr; linarith)
      (fun w => by
        have h₁ : f w 0 - T (F.U 0 (F.embed w)) = 0 := by
          rw [F.group.zero,one_apply_eq_self,he,sub_self]
        simp only [h₁]; exact tendsto_const_nhds) t w
    exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h)
  change ‖f w t‖ ≤ _
  rw [hfT,← hF,← hc]
  have h := (T.le_opNorm (F.U t (F.embed w))).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
  rwa [F.group.norm_map] at h

/-- The autocorrelation of an observable and the one of its adjoint at the opposite momentum differ by
a constant, up to an error that is linear in the time. -/
theorem dynamic_difference (k t : ℝ) (v : Loc d) :
    ‖(G.equilibrium.phi (G.form.embed v) (G.form.embed v) k t -
        conj (G.equilibrium.phi (G.form.embed (adjoint v)) (G.form.embed (adjoint v)) (-k) t)) -
      (G.equilibrium.phi (G.form.embed v) (G.form.embed v) k 0 -
        conj (G.equilibrium.phi (G.form.embed (adjoint v)) (G.form.embed (adjoint v)) (-k) 0))‖ ≤
      |β| * ((G.pairing k (η.Kloc v) (η.Kloc v)).re +
        (G.pairing (-k) (η.Kloc (adjoint v)) (η.Kloc (adjoint v))).re)*|t| := by
  have h₁ : ‖(G.double k).embed (η.Kloc v)‖^2 = (G.pairing k (η.Kloc v) (η.Kloc v)).re +
      (G.pairing (-k) (η.Kloc (adjoint v)) (η.Kloc (adjoint v))).re := by
    have h₂ : adjoint (η.Kloc v) = (-1:ℂ) • η.Kloc (adjoint v) := by
      rw [adjoint_commutator]; exact (neg_one_smul ℂ _).symm
    have h₃ := (G.momentum (-k)).smul_right (-1) ((-1:ℂ) • η.Kloc (adjoint v)) (η.Kloc (adjoint v))
    have h₄ := (G.momentum (-k)).smul (-1) (η.Kloc (adjoint v)) (η.Kloc (adjoint v))
    change G.pairing (-k) _ _ = _*G.pairing (-k) _ _ at h₃ h₄
    rw [G.double_sq,h₂,h₃,h₄]; simp
  rw [← h₁]
  have h₂ := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ) (x := 0) (y := t)
    (C := |β| * ‖(G.double k).embed (η.Kloc v)‖^2)
    (fun s _ => (G.commutator_deriv k s v v).hasDerivWithinAt) (fun s _ => by
      rw [norm_mul,Complex.norm_I,one_mul]
      refine (G.dynamic_commutator k s v (η.Kloc v)).trans (le_of_eq ?_)
      rw [mul_assoc,← sq]) convex_univ (Set.mem_univ _) (Set.mem_univ _)
  rwa [sub_zero,Real.norm_eq_abs] at h₂

end GibbsLimit

open MeasureTheory in
/-- The charge spectra of `X` at opposite momenta are reflections of each other up to a constant and
an error that is linear in the time and of the second order in the momentum. -/
def Spectrum.Balanced (X : Spectrum) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ k t : ℝ,
  ‖(charFun (X.S k) t - charFun (X.symm.S k) t) - (charFun (X.S k) 0 - charFun (X.symm.S k) 0)‖ ≤
    C*Dk k^2*|t|

namespace Charge
open Real MeasureTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {E : Equilibrium H} (A : Charge E)

/-- **The variances of the original and of the symmetrized spectra** differ by an error linear in the
time, uniformly in the momentum. -/
theorem variance_balance (hA : A.spectrum.Balanced) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k t : ℝ,
      |A.spectrum.variance k t - A.spectrum.symm.variance k t| ≤ C*|t| := by
  obtain ⟨C,hC,h⟩ := hA
  refine ⟨2*C,by positivity,fun k t => ?_⟩
  have hc₁ := A.variance_continuous t
  have hc₂ := A.symm_continuous t
  refine momentum_closed (isClosed_le (hc₁.sub hc₂).abs continuous_const) (fun k hk => ?_) k
  have h₁ (X : Spectrum) : Dk k^2/2*X.variance k t =
      (charFun (X.S k) 0).re - (charFun (X.S k) t).re := by
    rw [← X.departure_variance,Spectrum.departure,integral_sub (integrable_const _)
      (X.integrable_cos k t),integral_cos_eq_re_charFun,charFun_zero]
    simp
  have h₂ := (Complex.abs_re_le_norm _).trans (h k t)
  simp only [Complex.sub_re] at h₂
  have h₃ : 0 < Dk k^2 := by positivity
  change |A.spectrum.variance k t - A.spectrum.symm.variance k t| ≤ _
  refine le_of_mul_le_mul_left ?_ (half_pos h₃)
  rw [← abs_of_pos (half_pos h₃),← abs_mul,mul_sub,h₁,h₁,abs_of_pos (half_pos h₃),← abs_neg]
  refine (le_of_eq (congrArg abs ?_)).trans (h₂.trans (le_of_eq ?_)) <;> ring

/-- **The asymmetries of the original and of the symmetrized spectra** differ by an error linear in the
time, uniformly in the momentum. -/
theorem asymmetry_balance (hA : A.spectrum.Balanced) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k t : ℝ,
      |A.spectrum.asymmetry k t - A.spectrum.symm.asymmetry k t| ≤ C*|t| := by
  obtain ⟨C,hC,h⟩ := hA
  obtain ⟨M₁,hM₁,hb₁⟩ := A.spectrum.asymmetry_bounded
  obtain ⟨M₂,hM₂,hb₂⟩ := A.spectrum.symm.asymmetry_bounded
  refine ⟨4*C,by positivity,fun k t => ?_⟩
  have hc₁ := A.asymmetry_continuous t
  have hc₂ : Continuous fun k => A.spectrum.symm.asymmetry k t := by
    simp only [Spectrum.symm_asymmetry]
    exact (hc₁.sub (hc₁.comp continuous_neg)).div_const 2
  refine momentum_closed (isClosed_le (hc₁.sub hc₂).abs continuous_const) (fun k hk => ?_) k
  obtain ⟨m,hm⟩ : ∃ m, m = (∫ ω, ω ∂A.spectrum.S k) - ∫ ω, ω ∂A.spectrum.symm.S k := ⟨_,rfl⟩
  have h₁ (t : ℝ) : |t*m - Dk k^2/2*(A.spectrum.asymmetry k t - A.spectrum.symm.asymmetry k t)| ≤
      C*Dk k^2*|t| := by
    have h₂ := (Complex.abs_im_le_norm _).trans (h k t)
    have h₃ (X : Spectrum) : (charFun (X.S k) t).im =
        t*(∫ ω, ω ∂X.S k) - Dk k^2/2*X.asymmetry k t := by
      rw [X.asymmetry_drift,← integral_sin_eq_im_charFun]; ring
    have h₄ (X : Spectrum) : (charFun (X.S k) 0).im = 0 := by
      rw [charFun_zero]; exact Complex.ofReal_im _
    simp only [Complex.sub_im,h₃,h₄,sub_zero] at h₂
    refine (le_of_eq (congrArg abs ?_)).trans h₂
    rw [hm]; ring
  have h₅ : 0 < Dk k^2 := by positivity
  -- the difference of the first moments
  have h₆ : |m| ≤ C*Dk k^2 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨s,hs₀⟩ : ∃ s, s = ε/(Dk k^2/2*(M₁+M₂)+1) := ⟨_,rfl⟩
    have hd : 0 < Dk k^2/2*(M₁+M₂)+1 := by positivity
    have hs₁ : 0 < s := by rw [hs₀]; positivity
    have h₇ := h₁ s
    have h₈ : |A.spectrum.asymmetry k s - A.spectrum.symm.asymmetry k s| ≤ s^2*(M₁+M₂) :=
      (abs_sub _ _).trans ((add_le_add (hb₁ k s) (hb₂ k s)).trans (le_of_eq (by ring)))
    have h₉ : s*|m| ≤ C*Dk k^2*s + Dk k^2/2*(s^2*(M₁+M₂)) := by
      rw [← abs_of_pos hs₁,← abs_mul,abs_of_pos hs₁]
      have h₁₀ : |Dk k^2/2*(A.spectrum.asymmetry k s - A.spectrum.symm.asymmetry k s)| ≤
          Dk k^2/2*(s^2*(M₁+M₂)) := by
        rw [abs_mul,abs_of_pos (half_pos h₅)]
        exact mul_le_mul_of_nonneg_left h₈ (half_pos h₅).le
      rw [abs_of_pos hs₁] at h₇
      calc |s*m| = |(s*m - Dk k^2/2*(A.spectrum.asymmetry k s - A.spectrum.symm.asymmetry k s)) +
            Dk k^2/2*(A.spectrum.asymmetry k s - A.spectrum.symm.asymmetry k s)| := by
              congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add h₇ h₁₀)
    have h₁₁ : Dk k^2/2*(M₁+M₂)*s ≤ ε := by
      have : (Dk k^2/2*(M₁+M₂)+1)*s = ε := by rw [hs₀]; field_simp
      linarith
    refine le_of_mul_le_mul_left ?_ hs₁
    calc _ ≤ _ := h₉
      _ = s*(C*Dk k^2 + Dk k^2/2*(M₁+M₂)*s) := by ring
      _ ≤ _ := by gcongr
  change |A.spectrum.asymmetry k t - A.spectrum.symm.asymmetry k t| ≤ _
  refine le_of_mul_le_mul_left ?_ (half_pos h₅)
  rw [← abs_of_pos (half_pos h₅),← abs_mul,abs_of_pos (half_pos h₅)]
  obtain ⟨z,hz⟩ : ∃ z, z = Dk k^2/2*(A.spectrum.asymmetry k t - A.spectrum.symm.asymmetry k t) :=
    ⟨_,rfl⟩
  have h₇ := h₁ t
  rw [← hz] at h₇ ⊢
  calc |z| = |t*m - (t*m - z)| := by congr 1; ring
    _ ≤ |t*m| + |t*m - z| := abs_sub _ _
    _ ≤ |t| *(C*Dk k^2) + C*Dk k^2*|t| := by
      rw [abs_mul]; exact add_le_add (mul_le_mul_of_nonneg_left h₆ (abs_nonneg t)) h₇
    _ = _ := by ring

end Charge
end Kpz.ThermalTransport
