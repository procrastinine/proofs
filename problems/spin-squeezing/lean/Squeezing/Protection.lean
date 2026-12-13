module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NoncommRing

@[expose] public section


/-! # Dynamics protected by an isolated low-energy subspace

The evolution operators are genuine bounded-operator exponentials. Complex
Schrödinger generators may be regarded as real-linear operators on the
underlying real Hilbert space. -/

namespace Squeezing.Protection

section Casimir

variable {A : Type*} [Ring A] [Algebra ℂ A]

private theorem casimir_component (x y z : A)
    (hy : y*x-x*y = -(Complex.I • z)) (hz : z*x-x*z = Complex.I • y) :
    Commute (x^2+y^2+z^2) x := by
  change (x^2+y^2+z^2)*x = x*(x^2+y^2+z^2)
  apply sub_eq_zero.mp
  calc
    _ = y*(y*x-x*y)+(y*x-x*y)*y + z*(z*x-x*z)+(z*x-x*z)*z := by noncomm_ring
    _ = 0 := by
      rw [hy,hz]
      simp only [mul_neg,neg_mul,mul_smul_comm,smul_mul_assoc]
      abel

/-- The collective SU(2) commutation relations imply that the quadratic
Casimir commutes with all three spin components, in any representation. -/
theorem spin_casimir (x y z : A) (hxy : x*y-y*x = Complex.I • z)
    (hyz : y*z-z*y = Complex.I • x) (hzx : z*x-x*z = Complex.I • y) :
    Commute (x^2+y^2+z^2) x ∧ Commute (x^2+y^2+z^2) y ∧ Commute (x^2+y^2+z^2) z := by
  constructor
  · exact casimir_component x y z (by rw [← hxy]; abel) hzx
  constructor
  · rw [show x^2+y^2+z^2 = y^2+z^2+x^2 by abel]
    exact casimir_component y z x (by rw [← hyz]; abel) hxy
  · rw [show x^2+y^2+z^2 = z^2+x^2+y^2 by abel]
    exact casimir_component z x y (by rw [← hzx]; abel) hyz

end Casimir

section Duhamel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

abbrev Op (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E

theorem exp_add_comm {A B : Op E} (h : Commute A B) :
    NormedSpace.exp (A + B) = NormedSpace.exp A * NormedSpace.exp B :=
  NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) h
    (by rw [NormedSpace.expSeries_radius_eq_top, Metric.eball_top_eq_univ]; exact Set.mem_univ _)
    (by rw [NormedSpace.expSeries_radius_eq_top, Metric.eball_top_eq_univ]; exact Set.mem_univ _)

noncomputable def flow (G : Op E) (s : ℝ) := NormedSpace.exp (s • G)

omit [CompleteSpace E] in
@[simp] theorem flow_zero (G : Op E) : flow G 0 = 1 := by simp [flow]

theorem flow_state_deriv (G : Op E) (x : E) (s : ℝ) :
    HasDerivAt (fun r => flow G r x) (G (flow G s x)) s := by
  have hd := (hasDerivAt_exp_smul_const' G s).clm_apply (hasDerivAt_const s x)
  simpa [flow, mul_apply_eq_comp] using! hd

theorem backward_deriv (G : Op E) (t s : ℝ) :
    HasDerivAt (fun r => flow G (t-r)) (-(flow G (t-s) * G)) s := by
  have hl : HasDerivAt (fun r : ℝ => t-r) (-1) s := by
    simpa using! (hasDerivAt_const s t).sub (hasDerivAt_id' s)
  simpa [Function.comp_def, flow] using! (hasDerivAt_exp_smul_const G (t-s)).scomp s hl

/-- Variation of constants with the exact PWP generator. Assume the effective
flow is contractive, P kills the unperturbed generator, and P is a contractive
projection. No estimate on the norm of the unperturbed generator is needed. -/
theorem projected_duhamel (A W P : Op E) (x : E) (t δ b : ℝ)
    (ht : 0 ≤ t) (hb : ‖W‖ ≤ b)
    (hproj : ∀ y, P (P y) = P y) (hP : ∀ y, ‖P y‖ ≤ ‖y‖)
    (hA : ∀ y, P (A y) = 0) (hin : P x = x)
    (hU : ∀ r y, ‖flow (P * W * P) r y‖ ≤ ‖y‖)
    (hleak : ∀ s ∈ Set.Icc 0 t,
      ‖flow (A+W) s x - P (flow (A+W) s x)‖ ≤ δ) :
    ‖flow (A+W) t x - flow (P*W*P) t x‖ ≤ (1+b*t)*δ := by
  let G := P*W*P
  let ψ (s : ℝ) := flow (A+W) s x
  let f (s : ℝ) := flow G (t-s) (P (ψ s))
  let err (s : ℝ) := flow G (t-s) (P (W (ψ s - P (ψ s))))
  have deriv (s : ℝ) : HasDerivAt f (err s) s := by
    have hp : HasDerivAt (fun r => P (ψ r)) (P ((A+W) (ψ s))) s :=
      P.hasFDerivAt.comp_hasDerivAt s (flow_state_deriv (A+W) x s)
    have hd := (backward_deriv G t s).clm_apply hp
    convert hd using 1
    dsimp [err, G]
    simp [hproj, hA]
    abel
  have hb0 : 0 ≤ b := (norm_nonneg W).trans hb
  have bd (s : ℝ) (hs : s ∈ Set.Ico 0 t) : ‖err s‖ ≤ b*δ := by
    calc
      _ ≤ ‖P (W (ψ s - P (ψ s)))‖ := hU _ _
      _ ≤ ‖W (ψ s - P (ψ s))‖ := hP _
      _ ≤ ‖W‖ * ‖ψ s - P (ψ s)‖ := W.le_opNorm _
      _ ≤ b*δ := mul_le_mul hb (hleak s (Set.Ico_subset_Icc_self hs))
        (norm_nonneg _) hb0
  have hft := norm_image_sub_le_of_norm_deriv_le_segment'
    (a:=0) (b:=t) (f:=f) (f':=err) (fun s _ => (deriv s).hasDerivWithinAt)
    bd t (Set.right_mem_Icc.mpr ht)
  have hc : ‖P (ψ t) - flow G t x‖ ≤ b*δ*t := by
    simpa [f,ψ,hin] using! hft
  calc
    _ ≤ ‖ψ t - P (ψ t)‖ + ‖P (ψ t) - flow G t x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ δ + b*δ*t := add_le_add (hleak t (Set.right_mem_Icc.mpr ht)) hc
    _ = _ := by ring

/-- An intertwiner of bounded generators intertwines the actual exponential
trajectories. The proof differentiates the transported initial state. -/
theorem flow_intertwines {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (A : Op E) (D : Op F) (C : E →L[ℝ] F)
    (h : ∀ y, C (A y) = D (C y)) (x : E) (t : ℝ) :
    C (flow A t x) = flow D t (C x) := by
  let f (s : ℝ) := flow D (t-s) (C (flow A s x))
  have hd (s : ℝ) : HasDerivAt f 0 s := by
    have hp : HasDerivAt (fun r => C (flow A r x)) (C (A (flow A s x))) s :=
      C.hasFDerivAt.comp_hasDerivAt s (flow_state_deriv A x s)
    have hi := (backward_deriv D t s).clm_apply hp
    simpa [f,h] using! hi
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa [f] using! hc

end Duhamel

/-- Energy conservation and a gap bound bound the inactive component. The
quantity K is the nonnegative unperturbed energy and v₀, v are perturbation
energies initially and at time s. This only needs one-sided bounds on them. -/
theorem energy_leakage (Δ b K v₀ v l : ℝ) (hΔ : 0 < Δ)
    (hl : Δ*l^2 ≤ K) (henergy : K+v = v₀) (h₀ : v₀ ≤ b) (hv : -b ≤ v) :
    l ≤ Real.sqrt (2*b/Δ) := by
  apply Real.le_sqrt_of_sq_le
  apply (le_div_iff₀ hΔ).2
  nlinarith

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Skew-adjoint generator on the underlying real Hilbert space. -/
def Skew (G : Op E) : Prop := ∀ x y, inner ℝ (G x) y + inner ℝ x (G y) = 0

/-- Symmetry of an orthogonal projection. -/
def Symmetric (P : Op E) : Prop := ∀ x y, inner ℝ (P x) y = inner ℝ x (P y)

/-- A bounded observable commuting with a skew-adjoint generator has exactly
conserved expectation along its exponential flow. -/
theorem flow_energy (G H : Op E) (hG : Skew G) (hc : ∀ y, H (G y) = G (H y))
    (x : E) (t : ℝ) :
    inner ℝ (flow G t x) (H (flow G t x)) = inner ℝ x (H x) := by
  let f (s : ℝ) := inner ℝ (flow G s x) (H (flow G s x))
  have hd (s : ℝ) : HasDerivAt f 0 s := by
    have hp := flow_state_deriv G x s
    have hH : HasDerivAt (fun r => H (flow G r x)) (H (G (flow G s x))) s :=
      H.hasFDerivAt.comp_hasDerivAt s hp
    have hi := hp.inner ℝ hH
    rw [hc, add_comm, hG] at hi
    exact hi
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa [f] using! h

/-- A commuting skew generator K changes none of the expectation values of
observables B that commute with K. For a Casimir this applies to every
collective-spin polynomial. Here B is an arbitrary bounded operator. -/
theorem commuting_generator_expectation (K G B : Op E) (hKG : Commute K G)
    (hK : Skew K) (hKB : ∀ y, B (K y) = K (B y)) (x : E) (t : ℝ) :
    inner ℝ (flow (K+G) t x) (B (flow (K+G) t x)) =
      inner ℝ (flow G t x) (B (flow G t x)) := by
  have hsplit : flow (K+G) t = flow K t * flow G t := by
    unfold flow
    rw [smul_add]
    exact Protection.exp_add_comm (((hKG.smul_left t).smul_right t))
  rw [hsplit]
  exact flow_energy K B hK hKB (flow G t x) t

theorem flow_preserves_norm (G : Op E) (hg : Skew G) (t : ℝ) (x : E) :
    ‖flow G t x‖ = ‖x‖ := by
  have h := flow_energy G 1 hg (fun _ => rfl) x t
  simp only [one_apply_eq_self, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (flow G t x), norm_nonneg x]

omit [CompleteSpace E] in
theorem projection_contracts (P : Op E) (hp : ∀ y, P (P y) = P y)
    (hPs : Symmetric P) (y : E) : ‖P y‖ ≤ ‖y‖ := by
  have hs : ‖P y‖^2 ≤ ‖y‖ * ‖P y‖ := by
    rw [← real_inner_self_eq_norm_sq, hPs, hp]
    exact real_inner_le_norm y (P y)
  by_contra! hn
  nlinarith [mul_pos (sub_pos.mpr hn) (lt_of_le_of_lt (norm_nonneg y) hn)]

omit [CompleteSpace E] in
theorem bounded_expectation (V : Op E) (b : ℝ) (hv : ‖V‖ ≤ b) (y : E) (hy : ‖y‖=1) :
    |inner ℝ y (V y)| ≤ b := by
  calc
    _ ≤ ‖y‖ * ‖V y‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖y‖ * (‖V‖ * ‖y‖) := mul_le_mul_of_nonneg_left (V.le_opNorm y) (norm_nonneg y)
    _ ≤ b := by simpa [hy] using! hv

/-- Gap-protected Hamiltonian simulation. H₀ and V are the two energy
observables, A and W their realified Schrödinger generators. The full
Hamiltonian commutes with its generator. For W=−iεV_bare one may set
b=ε‖V_bare‖. Both unitary evolutions and energy conservation are derived here. -/
theorem protected_evolution (A W P H₀ V : Op E) (x : E) (t Δ b : ℝ)
    (ht : 0 ≤ t) (hΔ : 0 < Δ) (hbW : ‖W‖ ≤ b) (hbV : ‖V‖ ≤ b)
    (hAs : Skew A) (hWs : Skew W) (hPs : Symmetric P)
    (hproj : ∀ y, P (P y) = P y) (hA : ∀ y, P (A y) = 0)
    (hc : ∀ y, (H₀+V) ((A+W) y) = (A+W) ((H₀+V) y))
    (hgap : ∀ y, Δ*‖y-P y‖^2 ≤ inner ℝ y (H₀ y))
    (hin : P x = x) (hEx : H₀ x = 0) (hx : ‖x‖=1) :
    ‖flow (A+W) t x - flow (P*W*P) t x‖ ≤ (1+b*t)*Real.sqrt (2*b/Δ) := by
  have hfull : Skew (A+W) := by
    intro u v
    simp only [add_apply, inner_add_left, inner_add_right]
    linarith [hAs u v, hWs u v]
  have heff : Skew (P*W*P) := by
    intro u v
    change inner ℝ (P (W (P u))) v + inner ℝ u (P (W (P v))) = 0
    rw [hPs, ← hPs u]
    exact hWs (P u) (P v)
  apply projected_duhamel A W P x t _ b ht hbW hproj
    (projection_contracts P hproj hPs) hA hin
    (fun r y => (flow_preserves_norm _ heff r y).le)
  intro s _
  let y := flow (A+W) s x
  have hy : ‖y‖=1 := (flow_preserves_norm _ hfull _ _).trans hx
  have he := flow_energy (A+W) (H₀+V) hfull hc x s
  change inner ℝ y ((H₀+V) y) = _ at he
  simp only [add_apply, inner_add_right, hEx,
    zero_add] at he
  exact energy_leakage Δ b _ _ _ _ hΔ (hgap y) he
    (abs_le.mp (bounded_expectation V b hbV x hx)).2
    (abs_le.mp (bounded_expectation V b hbV y hy)).1

end Hilbert

noncomputable section ComplexHamiltonian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

local instance realHilbert : InnerProductSpace ℝ E := InnerProductSpace.complexToReal

/-- Realification of the physical Schrödinger generator −iH. -/
noncomputable def generator (H : E →L[ℂ] E) : Op E :=
  ((-Complex.I) • H).restrictScalars ℝ

/-- Unitary Schrödinger flow when H is Hermitian. -/
noncomputable def schrodinger (H : E →L[ℂ] E) (t : ℝ) := flow (generator H) t

omit [CompleteSpace E] in
/-- A Hermitian energy observable yields a skew generator after multiplication by −i. -/
theorem generator_skew (H : E →L[ℂ] E)
    (hH : ∀ u v, inner ℂ (H u) v = inner ℂ u (H v)) : Skew (generator H) := by
  intro u v
  change (inner ℂ ((-Complex.I) • H u) v).re + (inner ℂ u ((-Complex.I) • H v)).re = 0
  rw [inner_smul_left, inner_smul_right, hH]
  simp [Complex.mul_re]

theorem schrodinger_norm (H : E →L[ℂ] E)
    (hH : ∀ u v, inner ℂ (H u) v = inner ℂ u (H v)) (t : ℝ) (x : E) :
    ‖schrodinger H t x‖ = ‖x‖ :=
  flow_preserves_norm _ (generator_skew H hH) _ _

/-- Adding a commuting Hermitian term preserves every expectation whose
observable commutes with that term, for every input vector and time. Applied
to −J² and Jz² this connects all-to-all easy-plane dynamics with OAT. -/
theorem extra_commuting_hamiltonian (K H B : E →L[ℂ] E)
    (hKs : ∀ u v, inner ℂ (K u) v = inner ℂ u (K v))
    (hKH : Commute K H) (hKB : Commute K B) (x : E) (t : ℝ) :
    (inner ℂ (schrodinger (K+H) t x) (B (schrodinger (K+H) t x))).re =
    (inner ℂ (schrodinger H t x) (B (schrodinger H t x))).re := by
  have hs : generator (K+H) = generator K + generator H := by
    ext y
    change (-Complex.I) • (K y + H y) = _
    rw [smul_add]; rfl
  have hg : Commute (generator K) (generator H) := by
    apply ContinuousLinearMap.ext
    intro y
    have hh := congrArg (fun X : E →L[ℂ] E => X y) hKH.eq
    change K (H y) = H (K y) at hh
    change (-Complex.I) • K ((-Complex.I) • H y) = (-Complex.I) • H ((-Complex.I) • K y)
    rw [map_smul,map_smul,hh]
  have hb (y : E) : B (generator K y) = generator K (B y) := by
    have hh := congrArg (fun X : E →L[ℂ] E => X y) hKB.eq
    change K (B y) = B (K y) at hh
    change B ((-Complex.I) • K y) = (-Complex.I) • K (B y)
    rw [map_smul,hh]
  unfold schrodinger
  rw [hs]
  exact commuting_generator_expectation (generator K) (generator H) (B.restrictScalars ℝ)
    hg (generator_skew K hKs) hb x t

/-- Concrete complex-Hilbert version of the protected evolution theorem.
All operator hypotheses now concern the physical Hamiltonian and the
orthogonal projection; the skew generators and conserved energy are derived. -/
theorem hamiltonian_protection (H₀ V P : E →L[ℂ] E) (x : E) (t Δ b : ℝ)
    (ht : 0 ≤ t) (hΔ : 0 < Δ) (hb : ‖V‖ ≤ b)
    (hHs : ∀ u v, inner ℂ (H₀ u) v = inner ℂ u (H₀ v))
    (hVs : ∀ u v, inner ℂ (V u) v = inner ℂ u (V v))
    (hPs : ∀ u v, inner ℂ (P u) v = inner ℂ u (P v))
    (hproj : ∀ y, P (P y) = P y) (hzero : ∀ y, H₀ (P y) = 0)
    (hgap : ∀ y, Δ*‖y-P y‖^2 ≤ (inner ℂ y (H₀ y)).re)
    (hin : P x = x) (hx : ‖x‖=1) :
    ‖schrodinger (H₀+V) t x - schrodinger (P*V*P) t x‖ ≤
      (1+b*t)*Real.sqrt (2*b/Δ) := by
  let R := P.restrictScalars ℝ
  have hs : generator (H₀+V) = generator H₀ + generator V := by
    ext y
    change (-Complex.I) • (H₀ y + V y) = _
    rw [smul_add]; rfl
  have hc : generator (P*V*P) = R * generator V * R := by
    ext y
    change (-Complex.I) • P (V (P y)) = P ((-Complex.I) • V (P y))
    rw [map_smul]
  unfold schrodinger
  rw [hs,hc]
  apply protected_evolution (generator H₀) (generator V) R
    (H₀.restrictScalars ℝ) (V.restrictScalars ℝ) x t Δ b ht hΔ
  · simpa [generator, ContinuousLinearMap.norm_restrictScalars, norm_smul] using! hb
  · simpa [ContinuousLinearMap.norm_restrictScalars] using! hb
  · exact generator_skew H₀ hHs
  · exact generator_skew V hVs
  · exact fun u v => congrArg Complex.re (hPs u v)
  · exact hproj
  · intro y
    change P ((-Complex.I) • H₀ y) = 0
    rw [map_smul]
    suffices h : P (H₀ y) = 0 by rw [h, smul_zero]
    apply ext_inner_right ℂ
    intro z
    rw [hPs, hHs, hzero, inner_zero_right, inner_zero_left]
  · intro y
    change H₀ ((-Complex.I) • H₀ y + (-Complex.I) • V y) +
      V ((-Complex.I) • H₀ y + (-Complex.I) • V y) =
      (-Complex.I) • H₀ (H₀ y + V y) + (-Complex.I) • V (H₀ y + V y)
    simp only [map_add, map_smul, smul_add]
  · exact hgap
  · exact hin
  · rw [← hin]
    exact hzero x
  · exact hx

/-- Evolution with the compressed Hamiltonian equals evolution under an
extension D on initial states fixed by P. A single intertwining equation
(PVP)P=PD suffices for the only nontrivial comparison. -/
theorem compressed_flow_eq (V P D : E →L[ℂ] E) (x : E) (t : ℝ)
    (hproj : ∀ y, P (P y) = P y) (hin : P x = x)
    (hcomp : ∀ y, P (V (P y)) = D (P y)) :
    schrodinger (P*V*P) t x = schrodinger D t x := by
  let R := P.restrictScalars ℝ
  let A := generator (P*V*P)
  let B := generator D
  have h₁ : ∀ y, R (A y) = B (R y) := by
    intro y
    change P ((-Complex.I) • P (V (P y))) = (-Complex.I) • D (P y)
    rw [map_smul, hproj, hcomp]
  have h₂ : ∀ y, R (A y) = A (R y) := by
    intro y
    change P ((-Complex.I) • P (V (P y))) = (-Complex.I) • P (V (P (P y)))
    rw [map_smul, hproj, hproj]
  have hp : R x = x := hin
  have he := flow_intertwines A A R h₂ x t
  have h := flow_intertwines A B R h₁ x t
  rw [hp] at he h
  exact he.symm.trans h

/-- Exact computational amplitude for a diagonal Hamiltonian, or any complex
continuous linear eigenfunctional C. Eigenvalue d is real in the physical case. -/
theorem diagonal_coordinate (D : E →L[ℂ] E) (C : E →L[ℂ] ℂ) (d : ℂ)
    (h : ∀ y, C (D y) = d * C y) (x : E) (t : ℝ) :
    C (schrodinger D t x) = Complex.exp ((t:ℂ) * (-Complex.I * d)) * C x := by
  let k := -Complex.I * d
  let f (s : ℝ) := NormedSpace.exp ((t-s) • k) * C (schrodinger D s x)
  have hd (s : ℝ) : HasDerivAt f 0 s := by
    have hl : HasDerivAt (fun r : ℝ => t-r) (-1) s := by
      simpa using! (hasDerivAt_const s t).sub (hasDerivAt_id' s)
    have ha := (hasDerivAt_exp_smul_const k (t-s)).scomp s hl
    have hb : HasDerivAt (fun r => C (schrodinger D r x))
        (k*C (schrodinger D s x)) s := by
      have hz := (C.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
        (flow_state_deriv (generator D) x s)
      change HasDerivAt (fun r => C (schrodinger D r x))
        (C ((-Complex.I) • D (schrodinger D s x))) s at hz
      simpa [map_smul, h, k, mul_assoc] using! hz
    have hi := ha.mul hb
    convert! hi using 1
    simp
    ring
  have hf := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa [f, schrodinger, 
    ← Complex.exp_eq_exp_ℂ, Complex.real_smul, k] using hf

end ComplexHamiltonian
end Squeezing.Protection
