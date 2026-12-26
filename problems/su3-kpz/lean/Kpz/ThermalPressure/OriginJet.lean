import Kpz.ThermalPressure.OriginSweep
import Kpz.YangianEnergy.Motion
import Kpz.YangianRange.RowInterior

/-!
# The Taylor coefficients of a sweep and the conserved charges

Near zero rapidity the pair gate is close to an exchange. An operator that acts as the identity
on the sites still to be swept is moved off the register to first order by the first of them,
and each further site gains one order in the rapidity. On a periodic chain the sweep is therefore
conjugation by the transfer matrix through any given order, provided that enough sites below the
operator are free. The logarithmic derivative of the transfer matrix is the generating function
of the conserved charges, so the derivative of a sweep is the sweep of a commutator with these
charges. This determines the Taylor coefficients of the sweeps by recursion.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Yangian Kpz.Yangian.Periodic Kpz.Yangian.Range.Row Fin.NatCast
open scoped Matrix.Norms.Operator ContDiff

namespace Kpz.Yangian.Periodic

section Calculus
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] {n : ℕ}

/-- A product can be cancelled on the left if the constant coefficient is a unit. -/
theorem Same.cancel_left {f g p : ℝ → Mat ι}
    (h : Same n (fun t => p t * f t) (fun t => p t * g t))
    (hf : Smooth f) (hg : Smooth g) (hp : Smooth p) (hu : IsUnit (p 0)) : Same n f g := by
  have h₁ := h.linear (hp.mul hf) (hp.mul hg) (adjointMap ι)
  have h₂ : Same n (fun t => (f t)ᴴ) (fun t => (g t)ᴴ) := by
    refine Same.cancel_right (p := fun t => (p t)ᴴ) ?_ (smooth_star hf) (smooth_star hg)
      (smooth_star hp) ?_
    · refine (Same.of_eq fun t => ?_).trans (h₁.trans (Same.of_eq fun t => ?_))
      · exact (conjTranspose_mul _ _).symm
      · exact conjTranspose_mul _ _
    · exact hu.star
  have h₃ := h₂.linear (smooth_star hf) (smooth_star hg) (adjointMap ι)
  refine (Same.of_eq fun t => ?_).trans (h₃.trans (Same.of_eq fun t => ?_))
  · exact (conjTranspose_conjTranspose _).symm
  · exact conjTranspose_conjTranspose _

lemma apply_entries (B : Mat ι →ₗ[ℂ] Mat κ) [DecidableEq κ] (M : Mat ι) :
    B M = ∑ x : ι × ι, B (Matrix.single x.1 x.2 1) * (M x.1 x.2 • 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  rw [Fintype.sum_prod_type,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul,Matrix.mul_one,← map_smul,Matrix.smul_single,smul_eq_mul,mul_one]

/-- An entry of a matrix as a multiple of the identity. -/
def entryScalar (κ : Type*) [Fintype κ] [DecidableEq κ] (x : ι × ι) : Mat ι →ₗ[ℝ] Mat κ where
  toFun M := M x.1 x.2 • 1
  map_add' M M' := add_smul _ _ _
  map_smul' r M := by
    simp only [Matrix.smul_apply,RingHom.id_apply]
    rw [smul_assoc]

/-- The product rule for a linear map applied to a matrix, both depending on a parameter. -/
theorem iterated_apply (B : ℝ → Mat ι →ₗ[ℂ] Mat κ) (hB : ∀ Y, Smooth fun u => B u Y)
    {X : ℝ → Mat ι} (hX : Smooth X) (n : ℕ) :
    iteratedDeriv n (fun u => B u (X u)) 0 = ∑ k ∈ range (n+1),
      (n.choose k : ℂ) • iteratedDeriv k (fun u => B u (iteratedDeriv (n-k) X 0)) 0 := by
  classical
  have hE (x : ι × ι) : Smooth fun u => entryScalar κ x (X u) := smooth_linear _ hX
  have h₁ : (fun u => B u (X u)) =
      fun u => ∑ x : ι × ι, B u (Matrix.single x.1 x.2 1) * entryScalar κ x (X u) :=
    funext fun u => apply_entries (B u) (X u)
  have h₂ (k : ℕ) (M : Mat ι) : iteratedDeriv k (fun u => B u M) 0 =
      ∑ x : ι × ι, iteratedDeriv k (fun u => B u (Matrix.single x.1 x.2 1)) 0 *
        entryScalar κ x M := by
    have e : (fun u => B u M) =
        fun u => ∑ x : ι × ι, B u (Matrix.single x.1 x.2 1) * entryScalar κ x M :=
      funext fun u => apply_entries (B u) M
    rw [e,iteratedDeriv_fun_sum
      (f := fun x u => B u (Matrix.single x.1 x.2 1) * entryScalar κ x M)
      (fun x _ => smooth_at ((hB _).mul contDiff_const) k _)]
    refine sum_congr rfl fun x _ => ?_
    exact iterated_linear ((LinearMap.mulRight ℝ (entryScalar κ x M))) (hB _) k 0
  rw [h₁,iteratedDeriv_fun_sum
    (f := fun x u => B u (Matrix.single x.1 x.2 1) * entryScalar κ x (X u))
    (fun x _ => smooth_at ((hB _).mul (hE x)) n _)]
  rw [sum_congr rfl fun k _ => congrArg _ ((h₂ k _).trans rfl)]
  simp only [Finset.smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [iteratedDeriv_fun_mul (smooth_at (hB _) n _) (smooth_at (hE x) n _)]
  refine sum_congr rfl fun k _ => ?_
  rw [iterated_linear (entryScalar κ x) hX,mul_assoc,← nsmul_eq_mul,Nat.cast_smul_eq_nsmul]

end Calculus

end Kpz.Yangian.Periodic

namespace Kpz.ThermalPressure.Origin

section Sweep

variable {N d r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} (Q : RationalSquare V) [NeZero d]

/-- The product of the gates at the sites `j, …, r-1`. -/
def upper (r : ℕ) (j : ℕ) (u : ℝ) : Matrix (Fin d × Cfg d r) (Fin d × Cfg d r) ℂ :=
  Gate'.seg (physicalGate Q u) j (r-j)

lemma upper_succ {j : ℕ} (hj : j < r) (u : ℝ) :
    upper Q r j u = upper Q r (j+1) u * (physicalGate Q u).Rg ⟨j,hj⟩ := by
  unfold upper
  rw [show r - j = (r-(j+1))+1 by omega,Gate'.seg_bottom _ hj]

lemma upper_top (u : ℝ) : upper Q r r u = 1 := by
  unfold upper
  rw [Nat.sub_self]
  rfl

lemma upper_zero (u : ℝ) : upper Q r 0 u = (physicalGate Q u).Ug := by
  have h := Gate'.Uk_seg (r := r) (physicalGate Q u) 0 r
  rw [zero_add,Gate.Uk_eq_Ug] at h
  rw [h]
  exact (mul_one _).symm

lemma upper_unitary (j : ℕ) (u : ℝ) :
    (upper Q r j u)ᴴ * upper Q r j u = 1 ∧ upper Q r j u * (upper Q r j u)ᴴ = 1 :=
  Gate'.seg_unitary _ _ _

lemma smooth_gateAt (k : Fin r) : Smooth fun u => (physicalGate Q u).Rg k :=
  smooth_thA k Q.smooth_R

lemma smooth_upper (j : ℕ) : Smooth (upper Q r j) := by
  by_cases hj : j ≤ r
  · induction hj using Nat.decreasingInduction with
    | self =>
      rw [show upper Q r r = fun _ => 1 from funext fun u => upper_top Q u]
      exact contDiff_const
    | of_succ j hj ih =>
      rw [show upper Q r j = _ from funext fun u => upper_succ Q hj u]
      exact ih.mul (smooth_gateAt Q _)
  · have h : upper Q r j = fun _ => 1 := by
      funext u
      unfold upper
      rw [show r - j = 0 by omega]
      rfl
    rw [h]
    exact contDiff_const

/-- The sweep of a matrix through the sites `j, …, r-1`, before the partial trace. -/
def pulled (j : ℕ) (u : ℝ) (X : ChainOp d r) : Matrix (Fin d × Cfg d r) (Fin d × Cfg d r) ℂ :=
  (upper Q r j u)ᴴ * siteHom (Fin d) (Cfg d r) X * upper Q r j u

lemma pulled_top (u : ℝ) (X : ChainOp d r) : pulled Q r u X = siteHom (Fin d) (Cfg d r) X := by
  unfold pulled
  rw [upper_top,conjTranspose_one,one_mul,mul_one]

lemma pulled_succ {j : ℕ} (hj : j < r) (u : ℝ) (X : ChainOp d r) :
    pulled Q j u X = ((physicalGate Q u).Rg ⟨j,hj⟩)ᴴ * pulled Q (j+1) u X *
      (physicalGate Q u).Rg ⟨j,hj⟩ := by
  unfold pulled
  rw [upper_succ Q hj,conjTranspose_mul]
  simp only [mul_assoc]

lemma pulled_zero (u : ℝ) (X : ChainOp d r) :
    ptrA (pulled Q 0 u X) = (physicalGate Q u).TcU X := by
  unfold pulled Gate.TcU
  rw [upper_zero]

lemma smooth_pulled {X : ℝ → ChainOp d r} (hX : Smooth X) (j : ℕ) :
    Smooth fun u => pulled Q j u (X u) :=
  ((smooth_star (smooth_upper Q j)).mul (smooth_linear
    ((siteHom (Fin d) (Cfg d r)).toLinearMap.restrictScalars ℝ) hX)).mul (smooth_upper Q j)

lemma smooth_sweep {X : ℝ → ChainOp d r} (hX : Smooth X) :
    Smooth fun u => (physicalGate Q u).TcU (X u) := by
  simp only [← pulled_zero]
  exact smooth_ptr (smooth_pulled Q hX 0)

/-- The sweep of a fixed operator. -/
lemma smooth_fixed (Y : ChainOp d r) : Smooth fun u => (physicalGate Q u).TcU Y :=
  smooth_sweep Q (X := fun _ => Y) contDiff_const

omit [NeZero d] in
lemma idle_site {k : Fin r} {X : ChainOp d r} (h : ∀ A, Commute X (loc k A)) :
    Idle (α := Fin d) k (siteHom (Fin d) (Cfg d r) X) := fun A => (h A).map _

/-- The sweep through the sites from `j` on does not act on a lower site which was idle. -/
lemma pulled_idle {k : Fin r} {X : ChainOp d r} (h : ∀ A, Commute X (loc k A)) (u : ℝ)
    {j : ℕ} (hk : k.val < j) (hj : j ≤ r) : Idle k (pulled Q j u X) := by
  induction hj using Nat.decreasingInduction with
  | self => rw [pulled_top]; exact idle_site h
  | of_succ j hj ih =>
    rw [pulled_succ Q hj]
    exact (ih (by omega)).conj (fun e => by rw [e] at hk; exact lt_irrefl _ hk) _

omit [NeZero d] in
lemma idle_ptr {k : Fin r} {Z : Matrix (Fin d × Cfg d r) (Fin d × Cfg d r) ℂ}
    (h : Idle k Z) (A : Matrix (Fin d) (Fin d) ℂ) : Commute (ptrA Z) (loc k A) := by
  have e := congrArg ptrA (h A).eq
  rwa [ptrA_mul_siteHom,ptrA_siteHom_mul] at e

lemma exchange_regular : Exchanges (physicalGate Q 0).R := by
  intro A
  refine ⟨A,?_⟩
  change Q.R 0 * _ * (Q.R 0)ᴴ = _
  rw [Q.regular,swapM_herm]
  exact Kpz.ThermalPressure.Origin.swap_aux A

/-- The partial trace over the register, extended by the identity on the register. -/
def reduced (Z : Matrix (Fin d × Cfg d r) (Fin d × Cfg d r) ℂ) :
    Matrix (Fin d × Cfg d r) (Fin d × Cfg d r) ℂ := siteHom (Fin d) (Cfg d r) (ptrA Z)

def reducedMap (d r : ℕ) : Matrix (Fin d × Cfg d r) (Fin d × Cfg d r) ℂ →ₗ[ℝ]
    Matrix (Fin d × Cfg d r) (Fin d × Cfg d r) ℂ :=
  ((siteHom (Fin d) (Cfg d r)).toLinearMap ∘ₗ ptrAL).restrictScalars ℝ

omit [NeZero d] in
lemma reducedMap_apply (Z : Matrix (Fin d × Cfg d r) (Fin d × Cfg d r) ℂ) :
    reducedMap d r Z = reduced Z := rfl

lemma gate_adjoint (k : Fin r) (u : ℝ) :
    ((physicalGate Q u).Rg k)ᴴ * (physicalGate Q u).Rg k = 1 := (Gate.Rg_unitary _ k).1

/-- **The register is free through order `n` after the sweep passes `n + 1` idle sites.** -/
theorem pulled_free {X : ℝ → ChainOp d r} (hX : Smooth X) {p : ℕ} (hp : p ≤ r)
    (hi : ∀ u, ∀ k : Fin r, k.val < p → ∀ A, Commute (X u) (loc k A)) :
    ∀ n : ℕ, n + 1 ≤ p → Same n (fun u => pulled Q (p-1-n) u (X u))
      (fun u => reduced (pulled Q (p-1-n) u (X u)))
  | 0, h => by
    apply Same.zero
    have hj : p - 1 < r := by omega
    have e := pulled_succ Q hj 0 (X 0)
    rw [Nat.sub_zero,e]
    refine eq_site (moved_aux (exchange_regular Q) (physicalGate Q 0).unit_left
      (physicalGate Q 0).unit_right (pulled_idle Q (hi 0 _ ?_) 0 ?_ (by omega)))
    · show p - 1 < p; omega
    · show p - 1 < p - 1 + 1; omega
  | n + 1, h => by
    have ih := pulled_free hX hp hi n (by omega)
    obtain ⟨j,hj⟩ : ∃ j, j = p - 1 - (n+1) := ⟨_,rfl⟩
    have hj₁ : p - 1 - n = j + 1 := by omega
    have hjr : j < r := by omega
    rw [hj₁] at ih
    rw [← hj]
    have hs := smooth_pulled Q hX (j+1)
    have hs₀ := smooth_pulled Q hX j
    have hg := smooth_gateAt Q (⟨j,hjr⟩ : Fin r)
    have hI (u : ℝ) : Idle (⟨j,hjr⟩ : Fin r) (pulled Q (j+1) u (X u)) :=
      pulled_idle Q (hi u _ (by show j < p; omega)) u (by show j < j+1; omega) (by omega)
    have hc (u v : ℝ) : ((physicalGate Q v).Rg ⟨j,hjr⟩)ᴴ * reduced (pulled Q (j+1) u (X u)) *
        (physicalGate Q v).Rg ⟨j,hjr⟩ = reduced (pulled Q (j+1) u (X u)) := by
      have h₁ : Commute (reduced (pulled Q (j+1) u (X u))) ((physicalGate Q v).Rg ⟨j,hjr⟩) :=
        site_commute (idle_site fun A => idle_ptr (hI u) A) _
      rw [mul_assoc,h₁.eq,← mul_assoc,gate_adjoint,one_mul]
    have h₁ := Same.freeze ih hs (smooth_linear (reducedMap d r) hs) (smooth_star hg) hg
      fun u => (hc u u).trans (hc u 0).symm
    have h₂ : Same (n+1) (fun u => pulled Q j u (X u))
        (fun u => ((physicalGate Q 0).Rg ⟨j,hjr⟩)ᴴ * pulled Q (j+1) u (X u) *
          (physicalGate Q 0).Rg ⟨j,hjr⟩) :=
      (Same.of_eq fun u => pulled_succ Q hjr u (X u)).trans h₁
    have h₃ (u : ℝ) : ((physicalGate Q 0).Rg ⟨j,hjr⟩)ᴴ * pulled Q (j+1) u (X u) *
          (physicalGate Q 0).Rg ⟨j,hjr⟩ = reduced (((physicalGate Q 0).Rg ⟨j,hjr⟩)ᴴ *
            pulled Q (j+1) u (X u) * (physicalGate Q 0).Rg ⟨j,hjr⟩) :=
      eq_site (moved_aux (exchange_regular Q) (physicalGate Q 0).unit_left
        (physicalGate Q 0).unit_right (hI u))
    have hs₂ : Smooth fun u => ((physicalGate Q 0).Rg ⟨j,hjr⟩)ᴴ * pulled Q (j+1) u (X u) *
          (physicalGate Q 0).Rg ⟨j,hjr⟩ := (contDiff_const.mul hs).mul contDiff_const
    exact h₂.trans ((Same.of_eq h₃).trans (h₂.symm.linear hs₂ hs₀ (reducedMap d r)))

/-- **Through order `n` a sweep is conjugation by the transfer matrix**, for an operator with
`n + 1` idle sites below it. -/
theorem transfer_sweep {X : ℝ → ChainOp d r} (hX : Smooth X) {p n : ℕ} (hp : p ≤ r)
    (hi : ∀ u, ∀ k : Fin r, k.val < p → ∀ A, Commute (X u) (loc k A)) (hn : n + 1 ≤ p) :
    Same n (fun u => X u * Q.transfer r u)
      (fun u => Q.transfer r u * (physicalGate Q u).TcU (X u)) := by
  have h₀ : Same n (fun u => pulled Q 0 u (X u)) (fun u => reduced (pulled Q 0 u (X u))) := by
    have h := pulled_free Q hX hp hi (p-1) (by omega)
    rw [Nat.sub_self] at h
    exact h.mono (by omega)
  have hs := smooth_pulled Q hX 0
  have h₁ := (h₀.left hs (smooth_linear (reducedMap d r) hs) (smooth_upper Q 0)).linear
    ((smooth_upper Q 0).mul hs) ((smooth_upper Q 0).mul (smooth_linear (reducedMap d r) hs))
    (ptrAL.restrictScalars ℝ)
  have ht (u : ℝ) : Q.transfer r u = ptrA (upper Q r 0 u) := by
    rw [upper_zero]
    rfl
  refine (Same.of_eq fun u => ?_).trans (h₁.trans (Same.of_eq fun u => ?_))
  · change _ = ptrA (upper Q r 0 u * pulled Q 0 u (X u))
    unfold pulled
    rw [← mul_assoc,← mul_assoc,(upper_unitary Q 0 u).2,one_mul,ptrA_siteHom_mul,ht]
  · change ptrA (upper Q r 0 u * reduced (pulled Q 0 u (X u))) = _
    unfold reduced
    rw [ptrA_mul_siteHom,ht,pulled_zero]

end Sweep

/-! ### The recursion -/

section Recursion

variable {N d r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} (Q : RationalSquare V) [NeZero r]

/-- A local operator whose segment contains a site far below the support of `Y` commutes with
`Y`, provided that the segment does not reach the support around the end of the chain. -/
lemma segment_apart {i k j : Fin r} {n p q : ℕ} (hk : k ∈ segment i (n+2)) (hj : j ∈ segment i (n+2))
    (hkp : k.val + (n+1) < p) (hq : q + n + 1 ≤ r) : j.val < p ∨ q ≤ j.val := by
  obtain ⟨a,ha⟩ := mem_segment.mp hk
  obtain ⟨b,hb⟩ := mem_segment.mp hj
  by_contra hc
  push Not at hc
  have h₁ := congrArg Fin.val ha
  have h₂ := congrArg Fin.val hb
  have ha' := a.isLt
  have hb' := b.isLt
  have hi := i.isLt
  have hkr := k.isLt
  have hjr := j.isLt
  rw [Fin.val_add,Fin.val_natCast,Nat.mod_eq_of_lt (show a.val < r by omega)] at h₁
  rw [Fin.val_add,Fin.val_natCast,Nat.mod_eq_of_lt (show b.val < r by omega)] at h₂
  rcases lt_or_ge (i.val + a.val) r with h | h
  · rw [Nat.mod_eq_of_lt h] at h₁
    rcases lt_or_ge (i.val + b.val) r with h' | h'
    · rw [Nat.mod_eq_of_lt h'] at h₂; omega
    · rw [Nat.mod_eq_sub_mod h',Nat.mod_eq_of_lt (by omega)] at h₂; omega
  · rw [Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (by omega)] at h₁
    rcases lt_or_ge (i.val + b.val) r with h' | h'
    · rw [Nat.mod_eq_of_lt h'] at h₂; omega
    · rw [Nat.mod_eq_sub_mod h',Nat.mod_eq_of_lt (by omega)] at h₂; omega

/-- The commutator with a sum of local densities acts as the identity below the support, up to
the range of the densities. -/
lemma commutator_idle {n p q : ℕ} {Y : ChainOp d r} {D : Fin r → ChainOp d r}
    (hD : ∀ i, Local i (n+2) (D i)) (hq : q + n + 1 ≤ r)
    (hY : ∀ k : Fin r, k.val < p ∨ q ≤ k.val → ∀ A, Commute Y (loc k A)) (k : Fin r)
    (hk : k.val + (n+1) < p) (A : Matrix (Fin d) (Fin d) ℂ) :
    Commute (Y * (∑ i, D i) - (∑ i, D i) * Y) (loc k A) := by
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine Commute.sum_left _ _ _ fun i _ => ?_
  have hYk := hY k (Or.inl (by omega)) A
  by_cases h : k ∈ segment i (n+2)
  · have hc : Commute Y (D i) := hD i Y fun j hj B =>
      hY j (segment_apart h hj hk hq) B
    rw [hc.eq,sub_self]
    exact Commute.zero_left _
  · have hc : Commute (D i) (loc k A) := ((hD i).away h A).symm
    exact (hYk.mul_left hc).sub_left (hc.mul_left hYk)

variable [NeZero d]

/-- **The derivative of a sweep** is the sweep of the commutator with the generating function of
the conserved charges, through any order for which there are enough idle sites. -/
theorem sweep_derivative {n p q : ℕ} {Y : ChainOp d r} (hp : p ≤ r) (hn : 2*n+2 ≤ p)
    (hq : q + n + 1 ≤ r)
    (hY : ∀ k : Fin r, k.val < p ∨ q ≤ k.val → ∀ A, Commute Y (loc k A)) :
    Same n (deriv fun u => (physicalGate Q u).TcU Y)
      (fun u => (physicalGate Q u).TcU (Y * Q.generator r n u - Q.generator r n u * Y)) := by
  have hS := smooth_sweep Q (X := fun _ => Y) contDiff_const
  have hT := Q.smooth_transfer r
  have hG := Q.smooth_generator (L := r) n
  have hX : Smooth fun u => Y * Q.generator r n u - Q.generator r n u * Y :=
    (contDiff_const.mul hG).sub (hG.mul contDiff_const)
  have hT' := smooth_deriv hT
  have hS' := smooth_deriv hS
  have h₀ := transfer_sweep Q (X := fun _ => Y) contDiff_const hp
    (fun _ k hk => hY k (Or.inl hk)) (n := n+1) (by omega)
  have hlog := Q.local_log (L := r) (n := n) (by omega)
  have hd₁ : deriv (fun u => Y * Q.transfer r u) = fun u => Y * deriv (Q.transfer r) u := by
    funext u
    exact ((hT.differentiable (by simp) u).hasDerivAt.const_mul Y).deriv
  have hd₂ : deriv (fun u => Q.transfer r u * (physicalGate Q u).TcU Y) =
      fun u => deriv (Q.transfer r) u * (physicalGate Q u).TcU Y +
        Q.transfer r u * deriv (fun u => (physicalGate Q u).TcU Y) u := by
    funext u
    exact ((hT.differentiable (by simp) u).hasDerivAt.mul
      (hS.differentiable (by simp) u).hasDerivAt).deriv
  have h₁ := h₀.diff
  rw [hd₁,hd₂] at h₁
  -- `T S' = Y T' - T' S = (Y G - G Y) T`
  have h₂ : Same n (fun u => Q.transfer r u * deriv (fun u => (physicalGate Q u).TcU Y) u)
      (fun u => (Y * Q.generator r n u - Q.generator r n u * Y) * Q.transfer r u) := by
    have e₁ : Same n (fun u => Y * deriv (Q.transfer r) u)
        (fun u => Y * (Q.generator r n u * Q.transfer r u)) :=
      hlog.left hT' (hG.mul hT) contDiff_const
    have e₂ : Same n (fun u => deriv (Q.transfer r) u * (physicalGate Q u).TcU Y)
        (fun u => Q.generator r n u * (Y * Q.transfer r u)) := by
      refine (hlog.right hT' (hG.mul hT) hS).trans ?_
      refine (Same.of_eq fun u => mul_assoc _ _ _).trans ?_
      exact (h₀.symm.mono (Nat.le_succ n)).left (hT.mul hS) (contDiff_const.mul hT) hG
    have e₃ := (h₁.symm.trans e₁).sub e₂
      ((hT'.mul hS).add (hT.mul hS')) (contDiff_const.mul (hG.mul hT)) (hT'.mul hS)
      (hG.mul (contDiff_const.mul hT))
    refine (Same.of_eq fun u => ?_).trans (e₃.trans (Same.of_eq fun u => ?_))
    · exact (add_sub_cancel_left _ _).symm
    · rw [sub_mul,mul_assoc,mul_assoc]
  have h₃ := transfer_sweep Q hX (p := p-(n+1)) (n := n) (by omega) (fun u k hk A =>
    commutator_idle (fun i => Q.local_density i n u) hq hY k (by omega) A) (by omega)
  exact Same.cancel_left (h₂.trans h₃) hS' (smooth_sweep Q hX) hT Q.transfer_unit

/-- The Taylor coefficients of the sweeps at zero rapidity, without the factorials. -/
def sweepJet (r : ℕ) (n : ℕ) (Y : ChainOp d r) : ChainOp d r :=
  iteratedDeriv n (fun u => (physicalGate Q u).TcU Y) 0

omit [NeZero r] in
lemma sweepJet_zero (Y : ChainOp d r) : sweepJet Q r 0 Y = (physicalGate Q 0).TcU Y := by
  unfold sweepJet
  rw [iteratedDeriv_zero]

/-- The derivation defined by a conserved charge. -/
def chargeAction (n : ℕ) (Y : ChainOp d r) : ChainOp d r :=
  Complex.I • (Q.chargeAt r n * Y - Y * Q.chargeAt r n)

/-- The coefficients of the commutator with the generating function. -/
lemma action_coeff {n j : ℕ} (hj : j ≤ n) (hn : n + 2 ≤ r) (Y : ChainOp d r) :
    iteratedDeriv j (fun u => Y * Q.generator r n u - Q.generator r n u * Y) 0 =
      chargeAction Q j Y := by
  have h₂ : iteratedDeriv j (Q.generator r n) 0 = -Complex.I • Q.chargeAt r j := by
    rw [← Q.same_generator hj hn j le_rfl,Q.chargeAt_eq,smul_smul,neg_mul,
      Complex.I_mul_I,neg_neg,one_smul]
  have h₃ := iterated_linear ((adM Y).restrictScalars ℝ) (Q.smooth_generator (L := r) n) j 0
  refine h₃.trans ?_
  rw [h₂]
  change Y * _ - _ * Y = _
  unfold chargeAction
  rw [Matrix.mul_smul,Matrix.smul_mul,← smul_sub,neg_smul,← smul_neg,neg_sub]

omit [NeZero d] in
lemma smooth_commutator (n : ℕ) (Y : ChainOp d r) :
    Smooth fun u => Y * Q.generator r n u - Q.generator r n u * Y :=
  (contDiff_const.mul (Q.smooth_generator n)).sub ((Q.smooth_generator n).mul contDiff_const)

omit [NeZero r] in
lemma sweep_product (n : ℕ) {X : ℝ → ChainOp d r} (hX : Smooth X) :
    iteratedDeriv n (fun u => (physicalGate Q u).TcU (X u)) 0 = ∑ k ∈ range (n+1),
      (n.choose k : ℂ) • sweepJet Q r k (iteratedDeriv (n-k) X 0) :=
  iterated_apply (fun u => (physicalGate Q u).TcUL)
    (fun Y => smooth_sweep Q (X := fun _ => Y) contDiff_const) hX n

/-- **The recursion for the Taylor coefficients of a sweep.** -/
theorem sweepJet_succ {n p q : ℕ} {Y : ChainOp d r} (hp : p ≤ r) (hn : 2*n+2 ≤ p)
    (hq : q + n + 1 ≤ r)
    (hY : ∀ k : Fin r, k.val < p ∨ q ≤ k.val → ∀ A, Commute Y (loc k A)) :
    sweepJet Q r (n+1) Y = ∑ k ∈ range (n+1),
      (n.choose k : ℂ) • sweepJet Q r k (chargeAction Q (n-k) Y) := by
  have h₁ : sweepJet Q r (n+1) Y =
      iteratedDeriv n (deriv fun u => (physicalGate Q u).TcU Y) 0 := by
    unfold sweepJet
    rw [iteratedDeriv_succ']
    rfl
  rw [h₁]
  refine (sweep_derivative Q hp hn hq hY n le_rfl).trans ?_
  refine (sweep_product Q n (smooth_commutator Q n Y)).trans ?_
  refine sum_congr rfl fun k _ => ?_
  rw [action_coeff Q (Nat.sub_le n k) (by omega)]

end Recursion

/-! ### Supports of the coefficients -/

section Supports

variable {N d r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} (Q : RationalSquare V) [NeZero d]

/-- The gates above the support do nothing. -/
lemma pulled_start {q : ℕ} {Y : ChainOp d r}
    (hY : ∀ k : Fin r, q ≤ k.val → ∀ A, Commute Y (loc k A)) (u : ℝ) {j : ℕ} (hj : j ≤ r)
    (hq : q ≤ j) : pulled Q j u Y = siteHom (Fin d) (Cfg d r) Y := by
  induction hj using Nat.decreasingInduction with
  | self => exact pulled_top Q u Y
  | of_succ j hj ih =>
    rw [pulled_succ Q hj,ih (by omega)]
    have h := site_commute (α := Fin d) (idle_site (hY ⟨j,hj⟩ hq)) (physicalGate Q u).R
    rw [mul_assoc]
    refine (congrArg _ h.eq).trans ?_
    rw [← mul_assoc]
    refine (congrArg (· * _) (gate_adjoint Q ⟨j,hj⟩ u)).trans (one_mul _)

/-- The sweep acts as the identity on the sites above the support. -/
lemma pulled_above {q : ℕ} {Y : ChainOp d r} {k : Fin r} (hk : q ≤ k.val)
    (hY : ∀ k : Fin r, q ≤ k.val → ∀ A, Commute Y (loc k A)) (u : ℝ) {j : ℕ} (hj : j ≤ r) :
    Idle k (pulled Q j u Y) := by
  induction hj using Nat.decreasingInduction with
  | self => rw [pulled_top]; exact idle_site (hY k hk)
  | of_succ j hj ih =>
    by_cases h : j = k.val
    · rw [pulled_start Q hY u hj.le (by omega)]
      exact idle_site (hY k hk)
    · rw [pulled_succ Q hj]
      exact ih.conj (fun e => h (by rw [e])) _

/-- The sweep through the sites from `j` on. -/
def cutSweep (j : ℕ) (u : ℝ) (Y : ChainOp d r) : ChainOp d r := ptrA (pulled Q j u Y)

lemma smooth_cut (j : ℕ) (Y : ChainOp d r) : Smooth fun u => cutSweep Q j u Y :=
  smooth_ptr (smooth_pulled Q (X := fun _ => Y) contDiff_const j)

lemma cut_idle {p q : ℕ} {Y : ChainOp d r}
    (hY : ∀ k : Fin r, k.val < p ∨ q ≤ k.val → ∀ A, Commute Y (loc k A)) (u : ℝ) {j : ℕ}
    (hj : j ≤ p) (hp : p ≤ r) (k : Fin r) (hk : k.val < j ∨ q ≤ k.val) (A : Matrix (Fin d) (Fin d) ℂ) :
    Commute (cutSweep Q j u Y) (loc k A) := by
  apply idle_ptr
  rcases hk with hk | hk
  · exact pulled_idle Q (hY k (Or.inl (by omega))) u hk (by omega)
  · exact pulled_above Q hk (fun k hk => hY k (Or.inr hk)) u (by omega)

lemma upper_split {j : ℕ} (hj : j ≤ r) (u : ℝ) :
    upper Q r 0 u = upper Q r j u * (physicalGate Q u).Uk j := by
  have h := Gate'.Uk_seg (r := r) (physicalGate Q u) j (r-j)
  rw [Nat.add_sub_of_le hj,Gate.Uk_eq_Ug,← upper_zero] at h
  exact h

lemma smooth_lower {j : ℕ} (hj : j ≤ r) :
    Smooth fun u => (physicalGate Q u).Uk (r := r) j := by
  have e : (fun u => (physicalGate Q u).Uk (r := r) j) =
      fun u => (upper Q r j u)ᴴ * upper Q r 0 u := by
    funext u
    rw [upper_split Q hj,← mul_assoc]
    exact ((congrArg (· * _) (upper_unitary Q j u).1).trans (one_mul _)).symm
  rw [e]
  exact (smooth_star (smooth_upper Q j)).mul (smooth_upper Q 0)

lemma lower_commute {j : ℕ} (hj : j ≤ r) (u : ℝ) {B : ChainOp d r}
    (hI : ∀ k : Fin r, k.val < j → ∀ A, Commute B (loc k A)) :
    Commute (siteHom (Fin d) (Cfg d r) B) ((physicalGate Q u).Uk j) := by
  induction j with
  | zero => exact Commute.one_right _
  | succ i ih =>
    have hi : i < r := hj
    have h₁ : Commute (siteHom (Fin d) (Cfg d r) B) ((physicalGate Q u).Rg ⟨i,hi⟩) :=
      site_commute (idle_site (hI ⟨i,hi⟩ (Nat.lt_succ_self i))) (physicalGate Q u).R
    have h₂ := ih (by omega) fun k hk => hI k (by omega)
    have h₃ := h₁.mul_right h₂
    rwa [← Gate.Uk_succ] at h₃

lemma lower_free {j : ℕ} (hj : j ≤ r) (u : ℝ) {Z : Matrix (Fin d × Cfg d r) (Fin d × Cfg d r) ℂ}
    (hI : ∀ k : Fin r, k.val < j → Idle k Z) :
    ((physicalGate Q u).Uk j)ᴴ * reduced Z * (physicalGate Q u).Uk j = reduced Z :=
  conj_of_commute (lower_commute Q hj u fun k hk A => idle_ptr (hI k hk) A)
    (Gate.Uk_unitary _ j).1

omit [NeZero d] in
lemma same_conj {f g u : ℝ → Matrix (Fin d × Cfg d r) (Fin d × Cfg d r) ℂ} {n : ℕ}
    (h : Same n f g) (hf : Smooth f) (hg : Smooth g) (hu : Smooth u) :
    Same n (fun t => ptrA ((u t)ᴴ * f t * u t)) (fun t => ptrA ((u t)ᴴ * g t * u t)) :=
  ((h.left hf hg (smooth_star hu)).right ((smooth_star hu).mul hf)
    ((smooth_star hu).mul hg) hu).linear (((smooth_star hu).mul hf).mul hu)
    (((smooth_star hu).mul hg).mul hu) (ptrAL.restrictScalars ℝ)

lemma sweep_lower {j : ℕ} (hj : j ≤ r) (u : ℝ) (Y : ChainOp d r) :
    (physicalGate Q u).TcU Y =
      ptrA (((physicalGate Q u).Uk j)ᴴ * pulled Q j u Y * (physicalGate Q u).Uk j) := by
  rw [← pulled_zero]
  unfold pulled
  rw [upper_split Q hj,conjTranspose_mul]
  simp only [mul_assoc]

/-- **Through order `n` the sweep stops after `n + 1` idle sites.** -/
theorem sweep_truncated {p n : ℕ} {Y : ChainOp d r} (hp : p ≤ r)
    (hY : ∀ k : Fin r, k.val < p → ∀ A, Commute Y (loc k A)) (hn : n + 1 ≤ p) :
    Same n (fun u => (physicalGate Q u).TcU Y) (fun u => cutSweep Q (p-1-n) u Y) := by
  have h₀ := pulled_free Q (X := fun _ => Y) contDiff_const hp (fun _ => hY) n hn
  have hj : p - 1 - n ≤ r := by omega
  have hs := smooth_pulled Q (X := fun _ => Y) contDiff_const (p-1-n)
  have h₁ := same_conj h₀ hs (smooth_linear (reducedMap d r) hs) (smooth_lower Q hj)
  refine (Same.of_eq fun u => sweep_lower Q hj u Y).trans (h₁.trans (Same.of_eq fun u => ?_))
  rw [lower_free Q hj u fun k hk => pulled_idle Q (hY k (by omega)) u hk (by omega)]
  exact Gate.ptrA_siteHomG _

/-- **The support of the Taylor coefficients of a sweep** grows by one site with each order. -/
theorem sweepJet_idle {p q n : ℕ} {Y : ChainOp d r} (hp : p ≤ r)
    (hY : ∀ k : Fin r, k.val < p ∨ q ≤ k.val → ∀ A, Commute Y (loc k A)) (hn : n + 1 ≤ p)
    (k : Fin r) (hk : k.val < p-1-n ∨ q ≤ k.val) (A : Matrix (Fin d) (Fin d) ℂ) :
    Commute (sweepJet Q r n Y) (loc k A) := by
  have h := sweep_truncated Q hp (fun k hk => hY k (Or.inl hk)) hn n le_rfl
  have h₁ : sweepJet Q r n Y = iteratedDeriv n (fun u => cutSweep Q (p-1-n) u Y) 0 := h
  rw [h₁]
  exact (commute_iterated (smooth_cut Q _ Y) (fun u =>
    (cut_idle Q hY u (by omega) hp k hk A).symm) n 0).symm

end Supports

end Kpz.ThermalPressure.Origin
