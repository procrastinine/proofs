import Kpz.ThermalPressure.KernelWide
import Kpz.ThermalPressure.KernelPaired

/-!
# A rectangular row as a strand

The gate of a spectral row, its inverse and the exchange of two rows are
products of rational phases. All of them are bounded in the strip of half
width seven eighths by a power whose exponent only involves the smaller
of the two spins. A row whose rapidity varies in the strip of half width
three quarters is therefore a strand with a uniform bound.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalState.Fusion Kpz.Profile
open Kpz.ThermalCurrent.Laurent (Swaps)
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology ContDiff
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ThermalPressure.Kernel

section Phases
variable {J I : Type} [Fintype J] [Fintype I] {C : Coordinates J I}

lemma far_phase {k : ℤ} (hk : 2 ≤ k) {z : ℂ} (hz : -(7/8) ≤ z.im) :
    ‖rationalPhase (-(k:ℝ)) z‖ ≤ 17 := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hi : (z + tip*k).im = z.im + k/2 := by
    have : tip * (k:ℂ) = ((k/2:ℝ):ℂ) * Complex.I := by unfold tip; push_cast; ring
    rw [this]; simp
  have hl : (k:ℝ)/16 ≤ ‖z + tip*k‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [hi]
    refine le_trans ?_ (le_abs_self _)
    linarith
  have hs : ‖z - tip*k‖ ≤ 17 * ‖z + tip*k‖ := by
    have he : z - tip*k = (z + tip*k) - Complex.I*k := by unfold tip; ring
    have hn : ‖Complex.I*(k:ℂ)‖ = k := by
      rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_intCast,abs_of_nonneg (by linarith)]
    rw [he]
    refine (norm_sub_le _ _).trans ?_
    rw [hn]; linarith
  rw [phase_negative,norm_div,div_le_iff₀ (by linarith)]
  exact hs

omit [Fintype J] in
lemma far_raw (hp : Phases C) {t k : ℕ} (hc : ∀ j i, C.pos j i ≤ t) (hk : Fintype.card I ≤ k)
    {z : ℂ} (hz : -(7/8) ≤ z.im) (j : J) : ‖rawComplex C z j‖ ≤ 17^(t*k) := by
  rw [rawComplex,norm_prod]
  have h (i : I) : ‖∏ n ∈ range (C.pos j i), rationalPhase (C.diff i n) z‖ ≤ 17^t := by
    rw [norm_prod]
    calc
      _ ≤ ∏ _n ∈ range (C.pos j i), (17:ℝ) := prod_le_prod₀ (fun _ _ => norm_nonneg _) fun n hn => by
        obtain ⟨l,hl,he⟩ := hp j i n (mem_range.mp hn)
        rw [he]; exact far_phase hl hz
      _ = 17^(C.pos j i) := by rw [prod_const,card_range]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (hc j i)
  calc
    _ ≤ ∏ _i : I, (17:ℝ)^t := prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h i
    _ = 17^(t*Fintype.card I) := by rw [prod_const,card_univ,← pow_mul]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hk)

omit [Fintype J] in
/-- Reversing the rapidity inverts every phase. -/
lemma raw_reversed (hp : Phases C) (z : ℂ) (j : J) : rawComplex C (-z) j = (rawComplex C z j)⁻¹ := by
  rw [rawComplex,rawComplex,← prod_inv_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_inv_distrib]
  refine prod_congr rfl fun n hn => ?_
  obtain ⟨k,_,he⟩ := hp j i n (mem_range.mp hn)
  rw [he,phase_negative]
  change (-z - tip*k)/(-z + tip*k) = ((z - tip*k)/(z + tip*k))⁻¹
  rw [inv_div,show -z - tip*k = -(z + tip*k) by ring,show -z + tip*k = -(z - tip*k) by ring,
    neg_div_neg_eq]

variable {N : ℕ} {G : LieAlg N} {α γ : Type} [Fintype α] [DecidableEq α]
  [Fintype γ] [DecidableEq γ] {A : LaxFamily.Rep G α} {B : LaxFamily.Rep G γ}

lemma exchange_bound (E : PairSpectrum A B J) (hp : Phases C) {t k : ℕ}
    (hc : ∀ j i, C.pos j i ≤ t) (hk : Fintype.card I ≤ k) {z : ℂ} (hz : |z.im| ≤ 7/8) :
    ‖exchange E C z‖ ≤ 17^(t*k) ∧ ‖exchangeInv E C z‖ ≤ 17^(t*k) := by
  obtain ⟨hl,hr⟩ := abs_le.mp hz
  generalize hM : (17:ℝ)^(t*k) = M
  have h₀ : 0 ≤ M := by rw [← hM]; positivity
  have h₁ (j : J) : ‖rawComplex C z j‖ ≤ M := by rw [← hM]; exact far_raw hp hc hk hl j
  have h₂ (j : J) : ‖(rawComplex C z j)⁻¹‖ ≤ M := by
    rw [← raw_reversed hp,← hM]
    exact far_raw hp hc hk (by rw [Complex.neg_im]; linarith) j
  constructor
  · unfold exchange
    exact spectral_norm E h₀ h₁
  · unfold exchangeInv
    exact spectral_norm E h₀ h₂

end Phases

section Extended
variable {N d : ℕ} {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
  {ι : Type} [Fintype ι] [DecidableEq ι] {A : LaxFamily.Rep G ι}
  {J I : Type} [Fintype J] [Fintype I] {P : PairSpectrum A V J} {C : Coordinates J I}

theorem spectral_extended (hp : Phases C) {t k : ℕ} (hc : ∀ j i, C.pos j i ≤ t)
    (hk : Fintype.card I ≤ k) : Extended (spectralGate P C) (17^(t*k)) := by
  have hi (z : ℂ) (hz : z ∈ wide) : spectralGate P C z * exchangeInv P C z = 1 := by
    rw [spectralGate,exchangeInv,P.op_mul]
    simp only [mul_inv_cancel₀ (wide_label hp hz _).1,P.op_const,one_smul]
  have hu (z : ℂ) (hz : z ∈ wide) : IsUnit (spectralGate P C z) :=
    isUnit_iff_exists_inv.mpr ⟨_,hi z hz⟩
  refine ⟨one_le_pow₀ (by norm_num),(exchange_differentiable P hp).1,hu,
    fun z hz => (exchange_bound P hp hc hk hz).1,fun z hz => ?_⟩
  have hw : z ∈ wide := hz.trans_lt (show (7/8:ℝ) < 1 by norm_num)
  have he : Ring.inverse (spectralGate P C z) = exchangeInv P C z := by
    calc
      _ = Ring.inverse (spectralGate P C z) * (spectralGate P C z * exchangeInv P C z) := by
        rw [hi z hw,Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc,Ring.inverse_mul_cancel _ (hu z hw),Matrix.one_mul]
  rw [he]
  exact (exchange_bound P hp hc hk hz).2

end Extended

/-- A rapidity that depends holomorphically on two parameters in the strip. -/
structure Path where
  r : ℂ → ℂ → ℂ
  x : ℝ → ℝ → ℝ
  field : StripField r
  bound : ∀ w ∈ strip, ∀ z ∈ strip, |(r w z).im| ≤ 3/4
  real : ∀ u v : ℝ, r u v = x u v

namespace Path

/-- A fixed real rapidity. -/
def still (a : ℝ) : Path where
  r _ _ := a
  x _ _ := a
  field := .const _
  bound _ _ _ _ := by rw [Complex.ofReal_im,abs_zero]; norm_num
  real _ _ := rfl

private lemma stretched {w : ℂ} (hw : w ∈ strip) : |(((3/2:ℝ):ℂ)*w).im| ≤ 3/4 := by
  have h : |w.im| < 1/2 := hw
  rw [Complex.im_ofReal_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3/2)]
  linarith

/-- The first parameter, stretched to the strip of half width three quarters. -/
def first : Path where
  r w _ := ((3/2:ℝ):ℂ)*w
  x u _ := 3/2*u
  field := .first ((differentiable_id.const_mul _).differentiableOn)
  bound _ hw _ _ := stretched hw
  real _ _ := (Complex.ofReal_mul _ _).symm

def second : Path where
  r _ z := ((3/2:ℝ):ℂ)*z
  x _ v := 3/2*v
  field := .second ((differentiable_id.const_mul _).differentiableOn)
  bound _ _ _ hz := stretched hz
  real _ _ := (Complex.ofReal_mul _ _).symm

lemma wide (p : Path) {w z : ℂ} (hw : w ∈ strip) (hz : z ∈ strip) : p.r w z ∈ Kernel.wide :=
  (p.bound w hw z hz).trans_lt (show (3/4:ℝ) < 1 by norm_num)

end Path

section Rows
variable {d N m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
  {Q : RationalSquare V} {c : Flows} {hc : width c + 1 ≤ m}
  {g : GibbsLimit (Q.cellEnergy hc) 1}

/-- A row at a varying rapidity. -/
def rowStrand (R : SpectralRow Q) {M : ℝ} (h : Extended R.U M) (T : ℝ → g.form.H →L[ℂ] g.form.H)
    (hT : ∀ u, Moves g (cellGate (rowGate R u) m) (T u)) (p : Path) : Strand g where
  Aux := R.Aux
  field := {
    R := fun w z => blockGate m (R.U (p.r w z))
    S := fun w z => Ring.inverse (blockGate m (R.U (p.r w z)))
    Y := fun w z => exitTerm (blockGate m (R.U (p.r w z))) (entrance Q m R.U c (p.r w z))
    gate := .comp (h.block_smooth m) p.field fun _ hw _ hz => p.wide hw hz
    inverse := .comp (h.block_inverse_smooth m) p.field fun _ hw _ hz => p.wide hw hz
    out := .comp (h.exit_smooth Q (Nat.le_of_succ_le hc)) p.field fun _ hw _ hz => p.wide hw hz }
  gate u v := cellGate (rowGate R (p.x u v)) m
  input u v := entrance Q m R.U c (p.x u v)
  real u v := {
    gate := congrArg (fun z => blockGate m (R.U z)) (p.real u v)
    inverse := (congrArg (fun z => Ring.inverse (blockGate m (R.U z))) (p.real u v)).trans
      (real_inverse R _)
    through := R.gate.through hc (real_inside _)
    herm := input_herm R m hc _
    out := congrArg (fun z => exitTerm (blockGate m (R.U z)) (entrance Q m R.U c z)) (p.real u v) }
  op u v := T (p.x u v)
  moves _ _ := hT _

variable {R : SpectralRow Q} {M : ℝ} {h : Extended R.U M} {T : ℝ → g.form.H →L[ℂ] g.form.H}
  {hT : ∀ u, Moves g (cellGate (rowGate R u) m) (T u)} {p : Path}

lemma rowStrand_mass (u v : ℝ) : (rowStrand R h T hT p).mass u v = ratio R hc (p.x u v) := rfl

lemma rowStrand_sized : (rowStrand R h T hT p).Sized (M^m) (cellCost Q m c M) where
  large := one_le_pow₀ h.large
  gate w hw z hz := block_norm h.large (h.bound _ ((p.bound w hw z hz).trans (by norm_num)))
  inverse w hw z hz := block_inverse_norm (h.unit _ (p.wide hw hz)) h.large
    (h.inverse _ ((p.bound w hw z hz).trans (by norm_num)))
  out w hw z hz := h.exit_bound Q (Nat.le_of_succ_le hc) (p.bound w hw z hz)

end Rows

section Crossings
variable {d N m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
  {Q : RationalSquare V} {c : Flows} {hc : width c + 1 ≤ m}
  {g : GibbsLimit (Q.cellEnergy hc) 1}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
  {A : LaxFamily.Rep G ι} {B : LaxFamily.Rep G κ}
  {J I J' I' K L : Type} [Fintype J] [Fintype I] [Fintype J'] [Fintype I'] [Fintype K] [Fintype L]
  {P : PairSpectrum A V J} {C : Coordinates J I} {P' : PairSpectrum B V J'}
  {C' : Coordinates J' I'} {E : PairSpectrum A B K} {D : Coordinates K L}

/-- Two rows whose rapidities stay close enough can be exchanged. -/
def rowCrossing (h : C.Matches P) (hp : Phases C) (h' : C'.Matches P') (hp' : Phases C')
    (e : D.Matches E) (ep : Phases D) {t k : ℕ} (hd : ∀ j i, D.pos j i ≤ t)
    (hk : Fintype.card L ≤ k) {M M' : ℝ} {hM : Extended (Channel.row Q h hp).U M}
    {hM' : Extended (Channel.row Q h' hp').U M'} {T T' : ℝ → g.form.H →L[ℂ] g.form.H}
    {hT : ∀ u, Moves g (cellGate (rowGate (Channel.row Q h hp) u) m) (T u)}
    {hT' : ∀ u, Moves g (cellGate (rowGate (Channel.row Q h' hp') u) m) (T' u)} {p q : Path}
    (hpq : ∀ w ∈ strip, ∀ z ∈ strip, |(p.r w z - q.r w z).im| ≤ 7/8) :
    Strand.Crossing (rowStrand _ hM T hT p) (rowStrand _ hM' T' hT' q) (17^(t*k)) := by
  have hw (w : ℂ) (hw : w ∈ strip) (z : ℂ) (hz : z ∈ strip) : p.r w z - q.r w z ∈ wide :=
    (hpq w hw z hz).trans_lt (show (7/8:ℝ) < 1 by norm_num)
  have hf : StripField fun w z => p.r w z - q.r w z := by
    have := p.field.add (q.field.map (-1 : ℂ →L[ℂ] ℂ))
    simpa [sub_eq_add_neg] using this
  have hr (u v : ℝ) : p.r u v - q.r u v = ((p.x u v - q.x u v : ℝ) : ℂ) := by
    rw [p.real,q.real,Complex.ofReal_sub]
  exact {
    E := fun w z => exchange E D (p.r w z - q.r w z)
    D := fun w z => exchangeInv E D (p.r w z - q.r w z)
    exchange := .comp (exchange_differentiable E ep).1 hf hw
    inverse := .comp (exchange_differentiable E ep).2 hf hw
    star := fun u v => by rw [hr]; exact exchange_star E D _
    unit := fun u v => by
      rw [hr]
      exact (E.op_unitary (Channel.unit D (p.x u v - q.x u v))).1
    swaps := fun u v => by
      rw [hr]
      exact Channel.swaps h hp h' hp' e ep _ _ m
    large := one_le_pow₀ (by norm_num)
    bound := fun w hw z hz => exchange_bound E ep hd hk (hpq w hw z hz) }

end Crossings

end Kpz.ThermalPressure.Kernel
