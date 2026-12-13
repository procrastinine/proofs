module

public import Squeezing.Rotational
public import Squeezing.BinomialMoment
public import Squeezing.ChargeTorque

@[expose] public section

/-!
# Spin readout on an arbitrary charge-dependent phase

The amplitude on a bit string x is its initial amplitude times u(m), where
m is the axial spin. In this representation Y is a weighted difference
operator. The formulas below are equalities on the computational Hilbert space.
-/

noncomputable section
namespace Squeezing.ChargeWave
open ChainOperators Exchange SpinBath GuardHilbert Conjecture
open scoped InnerProductSpace

variable {N : ℕ}

def phase (s : ℝ) := Complex.exp (Complex.I * (s:ℂ))

@[simp] theorem norm_phase (s : ℝ) : ‖phase s‖ = 1 := Complex.norm_exp_I_mul_ofReal _

theorem phase_add (s t : ℝ) : phase (s+t) = phase s * phase t := by
  rw [phase,Complex.ofReal_add,mul_add,Complex.exp_add]; rfl

theorem phase_lipschitz (s t : ℝ) : ‖phase s - phase t‖ ≤ |s-t| := by
  rw [show phase s - phase t = (phase (s-t)-1)*phase t by
    rw [sub_mul,one_mul,←phase_add,sub_add_cancel],norm_mul,norm_phase,mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

def state (N : ℕ) (u : ℝ → ℂ) : Space N := WithLp.toLp 2
  (fun x => u (bathCharge x / 2) * plusX N x)

theorem apply_state (u : ℝ → ℂ) (x : Config N) :
    state N u x = u (bathCharge x / 2) * plusX N x := rfl

theorem norm_sq (N : ℕ) (u : ℝ → ℂ) :
    ‖state N u‖^2 = (∑ x : Config N, ‖u (bathCharge x / 2)‖^2)/(2:ℝ)^N := by
  have hc (x : Config N) : ‖plusX N x‖^2 = 1/(2:ℝ)^N := by
    change ‖(((Real.sqrt (Fintype.card (Config N):ℝ))⁻¹:ℝ):ℂ)‖^2 = _
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt (by positivity)]
    simp [Config]
  simp only [PiLp.norm_sq_eq_of_L2,apply_state,norm_mul,mul_pow,hc,
    ←Finset.sum_mul,div_eq_mul_inv,one_mul]

theorem unit (N : ℕ) {u : ℝ → ℂ} (hu : ∀ m, ‖u m‖=1) : ‖state N u‖=1 := by
  have hh := norm_sq N u
  simp [hu,Config] at hh
  rcases hh with h|h
  · exact h
  · linarith [norm_nonneg (state N u)]

def wave (F : ℝ → ℝ) (t m : ℝ) := phase (-t * F m)

theorem evolution (N : ℕ) (F : ℝ → ℝ) (t : ℝ) :
    Protection.schrodinger (Axial.profile N F) t (plusX N) = state N (wave F t) := by
  apply PiLp.ext; intro x
  refine (Protection.diagonal_coordinate _ (EuclideanSpace.proj x)
    ((F (bathCharge x / 2)):ℂ) (fun _ => rfl) _ _).trans ?_
  change Complex.exp _ * plusX N x =
    Complex.exp (Complex.I * ((-t*F (bathCharge x / 2):ℝ):ℂ)) * plusX N x
  push_cast
  congr 2
  ring

theorem spin_flip (i : Fin N) (x : Config N) :
    bathCharge (flip i x) / 2 = bathCharge x / 2 - (if x i then 1 else -1) := by
  have hs : bathCharge (flip i x) - bathCharge x =
      -2*(if x i then 1 else -1) := by
    unfold bathCharge
    rw [←Finset.sum_sub_distrib,Finset.sum_eq_single i]
    · cases h : x i <;> norm_num [ChainOperators.flip,h]
    · intro j _ h
      simp [ChainOperators.flip,h]
    · simp
  linarith

theorem spin_complement (x : Config N) : bathCharge (Parity.complement x) = -bathCharge x := by
  rw [bathCharge,bathCharge,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : x i <;> simp [Parity.complement,h]

def y (N : ℕ) (u : ℝ → ℂ) (m : ℝ) : ℂ :=
  -Complex.I * ((N:ℂ)/4*(u (m-1)-u (m+1)) + (m:ℂ)/2*(u (m-1)+u (m+1)))

def read (N : ℕ) (u : ℝ → ℂ) (v w m : ℝ) : ℂ :=
  (v:ℂ)*y N u m + (w:ℂ)*((m:ℂ)*u m)

theorem z_state (N : ℕ) (u : ℝ → ℂ) :
    jz N (state N u) = state N (fun m => (m:ℂ)*u m) := by
  apply PiLp.ext; intro x
  change (∑ i,z x i) * (u (bathCharge x/2) * plusX N x) = _
  rw [apply_state,ChainPhase.z_sum]
  push_cast
  ring

theorem y_state (N : ℕ) (u : ℝ → ℂ) :
    jy N (state N u) = state N (y N u) := by
  apply PiLp.ext; intro x
  let m := bathCharge x / 2
  let L := u (m-1)
  let R := u (m+1)
  have hs (i : Fin N) :
      transverseSite i 1 0 (state N u) x =
        -Complex.I * ((L-R)/4 + z x i*((L+R)/2))*plusX N x := by
    change z x i * (((0:ℝ):ℂ) * state N u x +
      (-((1:ℝ):ℂ)*Complex.I) * state N u (flip i x)) = _
    rw [apply_state u (flip i x),spin_flip,show plusX N (flip i x)=plusX N x from rfl]
    cases h : x i <;> simp [z,h,L,R,m] <;> ring
  have hc (f : Fin N → Space N) : (∑ i, f i) x = ∑ i, f i x :=
    map_sum (PiLp.projₗ (𝕜:=ℂ) 2 (fun _ : Config N => ℂ) x) f Finset.univ
  simp only [jy,transverse,sum_apply,hc,hs,←Finset.sum_mul,←Finset.mul_sum,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,ChainPhase.z_sum,apply_state,y,L,R,m]
  push_cast
  ring

theorem transverse_state (N : ℕ) (u : ℝ → ℂ) (v w : ℝ) :
    transverse N v w (state N u) = state N (read N u v w) := by
  have hy : transverse N 1 0 (state N u) = state N (y N u) := y_state N u
  rw [HybridCasimir.transverse_split,add_apply,smul_apply,smul_apply,hy,z_state]
  apply PiLp.ext; intro x
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,apply_state,read]
  ring

theorem z_norm (N : ℕ) {u : ℝ → ℂ} (hu : ∀ m, ‖u m‖ = 1) :
    ‖jz N (state N u)‖^2 = (N:ℝ)/4 := by
  rw [z_state,norm_sq]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,hu,mul_one,sq_abs]
  exact BinomialMoment.second N

theorem even_mean {u : ℝ → ℂ} (he : ∀ m, u (-m) = u m) (N : ℕ) (v w : ℝ) :
    expval (transverse N v w) (state N u) = 0 := by
  let ψ := state N u
  have hp : Parity.allX N ψ = ψ := by
    apply PiLp.ext; intro x
    simp only [ψ,Parity.allX_apply,apply_state,spin_complement,neg_div,he]
    rfl
  have hi := (Parity.allX N).inner_map_map ψ (transverse N v w ψ)
  rw [hp,Parity.allX_transverse,hp,inner_neg_right] at hi
  have hz : ⟪ψ,transverse N v w ψ⟫_ℂ = 0 := by linear_combination -hi/2
  exact congrArg Complex.re hz


/-- The length of one chord of the complex phase. -/
def chord (u : ℝ → ℂ) (m : ℝ) := ‖u (m-1)-u (m+1)‖

theorem chord_le {u : ℝ → ℂ} (hu : ∀ m, ‖u m‖=1) (m : ℝ) :
    chord u m ≤ 2 := (norm_sub_le _ _).trans (by rw [hu,hu]; norm_num)

theorem y_error (N : ℕ) {u : ℝ → ℂ} (hu : ∀ m, ‖u m‖=1) (m : ℝ) :
    |‖y N u m‖ - (N:ℝ)/4 * chord u m| ≤ |m| := by
  let A := (N:ℂ)/4*(u (m-1) - u (m+1))
  let B := (m:ℂ)/2*(u (m-1) + u (m+1))
  have ha : ‖A‖ = (N:ℝ)/4 * chord u m := by
    simp [A,chord]
  have hb : ‖B‖ ≤ |m| := by
    have hh := norm_add_le (u (m-1)) (u (m+1))
    rw [hu,hu] at hh
    dsimp only [B]
    rw [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs]
    norm_num
    linarith only [mul_le_mul_of_nonneg_left hh (abs_nonneg m)]
  change |‖-Complex.I*(A+B)‖ - _| ≤ _
  rw [norm_mul,norm_neg,Complex.norm_I,one_mul,←ha]
  apply (abs_norm_sub_norm_le (A+B) A).trans
  rw [add_sub_cancel_left]
  exact hb

/-- A necessary pointwise fit of the phase differences by the axial
charge, with an error controlled by the actual spin readout. -/
theorem chord_fit (N : ℕ) {u : ℝ → ℂ} (hu : ∀ m, ‖u m‖=1) (v w m : ℝ) :
    abs (|v| * ((N:ℝ)/4)*chord u m - |w| * |m|) ≤ ‖read N u v w m‖ + |v| * |m| := by
  have h := abs_norm_sub_norm_le ((v:ℂ)*y N u m) (-((w:ℂ)*((m:ℂ)*u m)))
  rw [norm_neg,sub_neg_eq_add,norm_mul,norm_mul,norm_mul,hu,mul_one,Complex.norm_real,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs] at h
  have hh := mul_le_mul_of_nonneg_left (abs_le.mp (y_error N hu m)).1 (abs_nonneg v)
  have hh' := mul_le_mul_of_nonneg_left (abs_le.mp (y_error N hu m)).2 (abs_nonneg v)
  unfold read
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h).1,hh'],
    by linarith only [(abs_le.mp h).2,hh]⟩

theorem y_bound (N : ℕ) {u : ℝ → ℂ} (hu : ∀ m, ‖u m‖=1)
    {d : ℝ} (h : ∀ m : ℝ, chord u m ≤ 4*d*|m|) :
    ‖jy N (state N u)‖^2 ≤ (1+N*d)^2 * (N:ℝ)/4 := by
  have hy m : ‖y N u m‖^2 ≤ (1+N*d)^2*m^2 := by
    rw [←sq_abs m,←mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    linarith only [(abs_le.mp (y_error N hu m)).2,
      mul_le_mul_of_nonneg_left (h m) (Nat.cast_nonneg (α:=ℝ) N)]
  rw [y_state,norm_sq]
  apply (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun (x : Config N) (_ : x ∈ Finset.univ) =>
      hy (bathCharge x / 2)) (by positivity : 0 ≤ (2:ℝ)^N)).trans
  rw [←Finset.mul_sum,mul_div_assoc,BinomialMoment.second]
  exact le_of_eq (by ring)

end Squeezing.ChargeWave
