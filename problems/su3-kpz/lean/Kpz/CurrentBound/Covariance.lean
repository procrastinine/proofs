import Kpz.CurrentBound.Concrete

/-!
# U(d) covariance of the concrete model

* `tpv gs = ⊗_i g_i` on `(ℂ^d)^{⊗m}`, `tp g = g^{⊗m}`, `tpS S g = g^{⊗S} ⊗ 1`;
  `list_prod_loc` (products of one-site operators), `tp_loc` (`g^{⊗m} o_j g^{*⊗m} = (g o g^*)_j`).
* `rhoA g = J^* g^{⊗s} J`, the representation of `U(d)` on `Aux_s = Sym^s ℂ^d`, and the
  covariance `ρ(g) G_ab ρ(g)^* = Σ g_{a'a} \bar g_{b'b} G_{a'b'}` (`rhoA_symG`).
* `inv_sum`, `MU.ptr_conj`: invariance of `Σ_{ab} P_ab Q_ba` and of partial traces under a
  unitary change of matrix units.
* For the frame `Fc`: the gates commute with `ρ(g) ⊗ g^{⊗r}` (`Rc_comm`), hence (after eq:finite-channel)
  `𝒯_G` and the pattern projections `P_S` commute with the conjugation action of `g^{⊗r}`
  (`chan_conj`, `PS_conj`).
-/

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker

namespace Kpz.CurrentBound

section Sums

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Type*} [Ring A] [Algebra ℂ A]

lemma two_sum (u v : n → n → ℂ) (huv : ∀ x y, ∑ k, u x k * v y k = if x = y then 1 else 0)
    (X Y : n → A) : ∑ k, (∑ x, u x k • X x) * (∑ y, v y k • Y y) = ∑ x, X x * Y x := by
  simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, huv, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq]
  simp

lemma unit_rows (h : Matrix n n ℂ) (hh : h * hᴴ = 1) (x y : n) :
    ∑ k, h x k * star (h y k) = if x = y then 1 else 0 := by
  have := congrFun (congrFun hh x) y
  simpa [Matrix.mul_apply, Matrix.one_apply, conjTranspose_apply] using this

lemma unit_rows' (h : Matrix n n ℂ) (hh : h * hᴴ = 1) (x y : n) :
    ∑ k, star (h x k) * h y k = if x = y then 1 else 0 := by
  rw [show (∑ k, star (h x k) * h y k) = ∑ k, h y k * star (h x k) from
    Finset.sum_congr rfl fun k _ => mul_comm _ _, unit_rows h hh y x]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [if_neg (Ne.symm hxy), if_neg hxy]

/-- `Σ_{ab} P_ab Q_ba` is invariant when `P` and `Q` transform as `h^T (·) \bar h`. -/
lemma inv_sum (h : Matrix n n ℂ) (hh : h * hᴴ = 1) (P Q P' Q' : n → n → A)
    (hP : ∀ a b, P' a b = ∑ a', ∑ b', (h a' a * star (h b' b)) • P a' b')
    (hQ : ∀ a b, Q' a b = ∑ a', ∑ b', (h a' a * star (h b' b)) • Q a' b') :
    ∑ a, ∑ b, P' a b * Q' b a = ∑ a, ∑ b, P a b * Q b a := by
  have eP : ∀ a b, P' a b = ∑ a', h a' a • (∑ b', star (h b' b) • P a' b') := by
    intro a b; rw [hP]; simp_rw [Finset.smul_sum, smul_smul]
  have eQ : ∀ b a, Q' b a = ∑ c', star (h c' a) • (∑ c, h c b • Q c c') := by
    intro b a; rw [hQ, Finset.sum_comm]; simp_rw [Finset.smul_sum, smul_smul, mul_comm (star _)]
  calc ∑ a, ∑ b, P' a b * Q' b a
      = ∑ b, ∑ a, (∑ a', h a' a • (∑ b', star (h b' b) • P a' b'))
          * (∑ c', star (h c' a) • (∑ c, h c b • Q c c')) := by
        rw [Finset.sum_comm]; simp_rw [eP, eQ]
    _ = ∑ b, ∑ a', (∑ b', star (h b' b) • P a' b') * (∑ c, h c b • Q c a') :=
        Finset.sum_congr rfl fun b _ => two_sum (fun x k => h x k) (fun y k => star (h y k))
          (unit_rows h hh) (fun a' => ∑ b', star (h b' b) • P a' b')
          (fun c' => ∑ c, h c b • Q c c')
    _ = ∑ a', ∑ b, (∑ b', star (h b' b) • P a' b') * (∑ c, h c b • Q c a') := Finset.sum_comm
    _ = ∑ a', ∑ b', P a' b' * Q b' a' :=
        Finset.sum_congr rfl fun a' _ => two_sum (fun x k => star (h x k)) (fun y k => h y k)
          (unit_rows' h hh) (fun b' => P a' b') (fun c => Q c a')

lemma conj_single (g : Matrix n n ℂ) (a b : n) :
    g * Matrix.single a b 1 * gᴴ
      = ∑ a', ∑ b', (g a' a * star (g b' b)) • Matrix.single a' b' (1 : ℂ) := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, conjTranspose_apply,
    Matrix.single, of_apply]
  simp [ite_and, mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']

end Sums

end Kpz.CurrentBound

namespace Kpz.Lax

open Kpz.CurrentBound

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Type*} [Ring A] [Algebra ℂ A]

/-- Partial traces are invariant under a unitary change of matrix units. -/
lemma MU.ptr_conj (U : MU A n) (u uinv : A) (hu : u * uinv = 1) (h : Matrix n n ℂ)
    (hh : h * hᴴ = 1)
    (hcov : ∀ a b, uinv * U.E a b * u = ∑ a', ∑ b', (h a' a * star (h b' b)) • U.E a' b')
    (x : A) : U.ptr (u * x * uinv) = u * U.ptr x * uinv := by
  unfold MU.ptr
  rw [mul_smul_comm, smul_mul_assoc]
  congr 1
  have e : ∀ a b, U.E a b * (u * x * uinv) * U.E b a
      = u * ((uinv * U.E a b * u) * x * (uinv * U.E b a * u)) * uinv := by
    intro a b
    calc U.E a b * (u * x * uinv) * U.E b a
        = (u * uinv) * U.E a b * (u * x * uinv) * U.E b a * (u * uinv) := by
          rw [hu]; simp only [one_mul, mul_one]
      _ = u * ((uinv * U.E a b * u) * x * (uinv * U.E b a * u)) * uinv := by
          simp only [mul_assoc]
  have hsum : ∀ F : n → n → A, ∑ a, ∑ b, u * F a b * uinv = u * (∑ a, ∑ b, F a b) * uinv := by
    intro F; simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => e a b, hsum]
  congr 2
  exact inv_sum h hh (fun a b => U.E a b * x) (fun a b => U.E a b)
    (fun a b => (uinv * U.E a b * u) * x) (fun a b => uinv * U.E a b * u)
    (fun a b => by simp only [hcov, Finset.sum_mul, smul_mul_assoc]) hcov

end Kpz.Lax

namespace Kpz.CurrentBound

open Kpz.Lax

/-! ### Tensor powers -/

variable {d : ℕ}

section TP

variable {m : ℕ}

/-- `⊗_i g_i` on `(ℂ^d)^{⊗m}`. -/
def tpv (gs : Fin m → Matrix (Fin d) (Fin d) ℂ) : Matrix (Cfg d m) (Cfg d m) ℂ :=
  fun w w' => ∏ i, gs i (w i) (w' i)

lemma tpv_mul (gs hs : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    tpv gs * tpv hs = tpv (fun i => gs i * hs i) := by
  ext w w''
  simp only [tpv, Matrix.mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun w' _ => Finset.prod_mul_distrib.symm

lemma tpv_one : tpv (fun _ : Fin m => (1 : Matrix (Fin d) (Fin d) ℂ)) = 1 := by
  ext w w'
  simp only [tpv, Matrix.one_apply]
  by_cases h : w = w'
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ w' i := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (mem_univ i) (if_neg hi)

lemma tpv_conjTranspose (gs : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    (tpv gs)ᴴ = tpv (fun i => (gs i)ᴴ) := by
  ext w w'
  simp [tpv, conjTranspose_apply, star_prod]

lemma tpv_update_one (j : Fin m) (o : Matrix (Fin d) (Fin d) ℂ) :
    tpv (Function.update (fun _ => (1 : Matrix (Fin d) (Fin d) ℂ)) j o) = loc j o := by
  ext w w'
  simp only [tpv, loc]
  rw [← Finset.mul_prod_erase univ _ (mem_univ j), Function.update_self]
  by_cases h : w' = Function.update w j (w' j)
  · rw [if_pos h, Finset.prod_eq_one, mul_one]
    intro i hi
    have hij := ne_of_mem_erase hi
    rw [Function.update_of_ne hij, Matrix.one_apply, if_pos]
    have := congrFun h i
    rw [Function.update_of_ne hij] at this
    exact this.symm
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, w' i ≠ Function.update w j (w' j) i := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    have hij : i ≠ j := by rintro rfl; simp at hi
    rw [Function.update_of_ne hij] at hi
    rw [Finset.prod_eq_zero (mem_erase.mpr ⟨hij, mem_univ i⟩), mul_zero]
    rw [Function.update_of_ne hij, Matrix.one_apply, if_neg (Ne.symm hi)]

lemma loc_mul_tpv (j : Fin m) (o : Matrix (Fin d) (Fin d) ℂ)
    (gs : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    loc j o * tpv gs = tpv (Function.update gs j (o * gs j)) := by
  rw [← tpv_update_one, tpv_mul]
  refine congrArg tpv (funext fun i => ?_)
  by_cases h : i = j
  · subst h; simp
  · simp [Function.update_of_ne h]

lemma list_prod_loc (o : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    ∀ (l : List (Fin m)), l.Nodup →
      (l.map fun j => loc j (o j)).prod = tpv (fun i => if i ∈ l then o i else 1)
  | [], _ => by simp [tpv_one]
  | j :: l, hl => by
    rw [List.map_cons, List.prod_cons, list_prod_loc o l (List.nodup_cons.mp hl).2,
      loc_mul_tpv]
    refine congrArg tpv (funext fun i => ?_)
    by_cases h : i = j
    · subst h; simp [(List.nodup_cons.mp hl).1]
    · simp [Function.update_of_ne h, h]

lemma comm_tpv {Y : Matrix (Cfg d m) (Cfg d m) ℂ} (T : Finset (Fin m))
    (hY : ∀ j ∈ T, (siteMU j).Comm Y) (gs : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hgs : ∀ i ∉ T, gs i = 1) : Y * tpv gs = tpv gs * Y := by
  have e : tpv gs = (T.toList.map fun j => loc j (gs j)).prod := by
    rw [list_prod_loc gs T.toList (Finset.nodup_toList T)]
    refine congrArg tpv (funext fun i => ?_)
    by_cases h : i ∈ T
    · simp [h]
    · simp [h, hgs i h]
  rw [e]
  exact (Commute.list_prod_right _ _ fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact comm_loc_iff j (hY j (Finset.mem_toList.mp hj)) (gs j)).eq

/-- `g^{⊗m}`. -/
def tp (g : Matrix (Fin d) (Fin d) ℂ) : Matrix (Cfg d m) (Cfg d m) ℂ := tpv (fun _ => g)

/-- `g^{⊗S} ⊗ 1`. -/
def tpS (S : Finset (Fin m)) (g : Matrix (Fin d) (Fin d) ℂ) : Matrix (Cfg d m) (Cfg d m) ℂ :=
  tpv (fun i => if i ∈ S then g else 1)

lemma tp_mul (g h : Matrix (Fin d) (Fin d) ℂ) :
    (tp g : Matrix (Cfg d m) (Cfg d m) ℂ) * tp h = tp (g * h) := tpv_mul _ _

lemma tp_one : (tp (1 : Matrix (Fin d) (Fin d) ℂ) : Matrix (Cfg d m) (Cfg d m) ℂ) = 1 := tpv_one

lemma tp_conjTranspose (g : Matrix (Fin d) (Fin d) ℂ) :
    (tp g : Matrix (Cfg d m) (Cfg d m) ℂ)ᴴ = tp gᴴ := tpv_conjTranspose _

lemma tp_unitary {g : Matrix (Fin d) (Fin d) ℂ} (hg : g * gᴴ = 1) :
    (tp g : Matrix (Cfg d m) (Cfg d m) ℂ) * (tp g)ᴴ = 1 := by
  rw [tp_conjTranspose, tp_mul, hg, tp_one]

lemma tp_loc {g : Matrix (Fin d) (Fin d) ℂ} (hg : gᴴ * g = 1) (j : Fin m)
    (o : Matrix (Fin d) (Fin d) ℂ) :
    (tp g : Matrix (Cfg d m) (Cfg d m) ℂ) * loc j o = loc j (g * o * gᴴ) * tp g := by
  unfold tp
  rw [loc_mul_tpv, ← tpv_update_one, tpv_mul]
  refine congrArg tpv (funext fun i => ?_)
  by_cases h : i = j
  · subst h; simp [Matrix.mul_assoc, hg]
  · simp [Function.update_of_ne h]

lemma tp_eq_tpS_mul (S : Finset (Fin m)) (g : Matrix (Fin d) (Fin d) ℂ) :
    (tp g : Matrix (Cfg d m) (Cfg d m) ℂ) = tpS S g * tpS Sᶜ g := by
  unfold tp tpS
  rw [tpv_mul]
  refine congrArg tpv (funext fun i => ?_)
  by_cases h : i ∈ S <;> simp [h]

lemma tpS_list (g : Matrix (Fin d) (Fin d) ℂ) (l : List (Fin m)) (hl : l.Nodup) :
    (l.map fun j => loc j g).prod = tpS l.toFinset g := by
  rw [list_prod_loc (fun _ => g) l hl]
  unfold tpS
  refine congrArg tpv (funext fun i => ?_)
  simp

end TP

/-! ### The representation on `Sym^s` -/

section Rho

variable {s : ℕ}

lemma tp_mulVec_sym (g : Matrix (Fin d) (Fin d) ℂ) {v : EuclideanSpace ℂ (Cfg d s)}
    (hv : v ∈ symSub d s) :
    (WithLp.toLp 2 ((tp g : Matrix (Cfg d s) (Cfg d s) ℂ).mulVec v))
      ∈ symSub d s := by
  intro σ w
  show ((tp g : Matrix (Cfg d s) (Cfg d s) ℂ).mulVec v) (w ∘ σ)
    = ((tp g : Matrix (Cfg d s) (Cfg d s) ℂ).mulVec v) w
  simp only [mulVec, dotProduct, tp, tpv, Function.comp_apply]
  refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl _)) _ _ fun x => ?_
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id]
  congr 1
  · exact (Equiv.prod_comp σ.symm _).symm.trans (by simp)
  · have := hv σ.symm x
    exact this.symm

/-- `ρ(g) = J^* g^{⊗s} J` on `Aux_s = Sym^s ℂ^d`. -/
def rhoA (g : Matrix (Fin d) (Fin d) ℂ) : Matrix (SymIdx d s) (SymIdx d s) ℂ :=
  (symJ d s)ᴴ * (tp g : Matrix (Cfg d s) (Cfg d s) ℂ) * symJ d s

lemma tp_symJ (g : Matrix (Fin d) (Fin d) ℂ) :
    symJ d s * ((symJ d s)ᴴ * ((tp g : Matrix (Cfg d s) (Cfg d s) ℂ) * symJ d s))
      = tp g * symJ d s :=
  symJ_fix _ fun v hv => tp_mulVec_sym g hv

lemma rhoA_mul (g h : Matrix (Fin d) (Fin d) ℂ) :
    (rhoA g : Matrix (SymIdx d s) (SymIdx d s) ℂ) * rhoA h = rhoA (g * h) := by
  unfold rhoA
  calc (symJ d s)ᴴ * (tp g : Matrix (Cfg d s) (Cfg d s) ℂ) * symJ d s
        * ((symJ d s)ᴴ * (tp h : Matrix (Cfg d s) (Cfg d s) ℂ) * symJ d s)
      = (symJ d s)ᴴ * (tp g : Matrix (Cfg d s) (Cfg d s) ℂ) * (symJ d s * ((symJ d s)ᴴ
          * ((tp h : Matrix (Cfg d s) (Cfg d s) ℂ) * symJ d s))) := by simp only [Matrix.mul_assoc]
    _ = (symJ d s)ᴴ * ((tp g : Matrix (Cfg d s) (Cfg d s) ℂ) * tp h) * symJ d s := by
        rw [tp_symJ]; simp only [Matrix.mul_assoc] <;> rfl
    _ = _ := by rw [tp_mul]

lemma rhoA_one : (rhoA (1 : Matrix (Fin d) (Fin d) ℂ) : Matrix (SymIdx d s) (SymIdx d s) ℂ) = 1 := by
  unfold rhoA; rw [tp_one, Matrix.mul_one, symJ_conj_mul]

lemma rhoA_conjTranspose (g : Matrix (Fin d) (Fin d) ℂ) :
    (rhoA g : Matrix (SymIdx d s) (SymIdx d s) ℂ)ᴴ = rhoA gᴴ := by
  unfold rhoA
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, tp_conjTranspose,
    Matrix.mul_assoc]

lemma rhoA_unitary {g : Matrix (Fin d) (Fin d) ℂ} (hg : g * gᴴ = 1) :
    (rhoA g : Matrix (SymIdx d s) (SymIdx d s) ℂ) * (rhoA g)ᴴ = 1 := by
  rw [rhoA_conjTranspose, rhoA_mul, hg, rhoA_one]

lemma tp_Gfull {g : Matrix (Fin d) (Fin d) ℂ} (hg : gᴴ * g = 1) (a b : Fin d) :
    (tp g : Matrix (Cfg d s) (Cfg d s) ℂ) * Gfull d s a b * (tp g)ᴴ
      = ∑ a', ∑ b', (g a' a * star (g b' b)) • Gfull d s a' b' := by
  have hgu : g * gᴴ = 1 := mul_eq_one_comm.mp hg
  unfold Gfull
  rw [Finset.mul_sum, Finset.sum_mul]
  have e : ∀ i : Fin s, (tp g : Matrix (Cfg d s) (Cfg d s) ℂ) * loc i (eu a b) * (tp g)ᴴ
      = loc i (g * eu a b * gᴴ) := by
    intro i
    rw [tp_loc hg, Matrix.mul_assoc, tp_unitary hgu, Matrix.mul_one]
  simp_rw [e]
  have e2 : g * eu a b * gᴴ = ∑ a', ∑ b', (g a' a * star (g b' b)) • eu a' b' := by
    unfold eu; exact conj_single g a b
  simp_rw [e2, loc_sum, loc_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [Finset.smul_sum]

lemma Gfull_tp_mulVec (g : Matrix (Fin d) (Fin d) ℂ) (a b : Fin d)
    {v : EuclideanSpace ℂ (Cfg d s)} (hv : v ∈ symSub d s) :
    (WithLp.toLp 2 ((Gfull d s a b * (tp g)ᴴ).mulVec v)) ∈ symSub d s := by
  rw [← mulVec_mulVec]
  apply Gfull_mem (v := WithLp.toLp 2 ((tp g)ᴴ.mulVec v)) _ a b
  rw [tp_conjTranspose]
  exact tp_mulVec_sym gᴴ hv

/-- After eq:finite-channel: `ρ(g) G_ab ρ(g)^* = Σ_{a'b'} g_{a'a} \bar g_{b'b} G_{a'b'}`. -/
lemma rhoA_symG {g : Matrix (Fin d) (Fin d) ℂ} (hg : gᴴ * g = 1) (a b : Fin d) :
    (rhoA g : Matrix (SymIdx d s) (SymIdx d s) ℂ) * symG a b * (rhoA g)ᴴ
      = ∑ a', ∑ b', (g a' a * star (g b' b)) • symG a' b' := by
  rw [rhoA_conjTranspose]
  unfold rhoA symG
  have h1 : symJ d s * ((symJ d s)ᴴ * ((tp gᴴ : Matrix (Cfg d s) (Cfg d s) ℂ) * symJ d s))
      = tp gᴴ * symJ d s := tp_symJ gᴴ
  have h2 : symJ d s * ((symJ d s)ᴴ * ((Gfull d s a b * (tp g)ᴴ) * symJ d s))
      = (Gfull d s a b * (tp g)ᴴ) * symJ d s :=
    symJ_fix _ fun v hv => Gfull_tp_mulVec g a b hv
  calc (symJ d s)ᴴ * (tp g : Matrix (Cfg d s) (Cfg d s) ℂ) * symJ d s
        * ((symJ d s)ᴴ * Gfull d s a b * symJ d s)
        * ((symJ d s)ᴴ * (tp gᴴ : Matrix (Cfg d s) (Cfg d s) ℂ) * symJ d s)
      = (symJ d s)ᴴ * (tp g : Matrix (Cfg d s) (Cfg d s) ℂ) * (symJ d s * ((symJ d s)ᴴ * ((Gfull d s a b
          * (symJ d s * ((symJ d s)ᴴ * ((tp gᴴ : Matrix (Cfg d s) _ ℂ) * symJ d s))))))) := by
        simp only [Matrix.mul_assoc]
    _ = (symJ d s)ᴴ * ((tp g : Matrix (Cfg d s) (Cfg d s) ℂ) * Gfull d s a b * (tp g)ᴴ)
          * symJ d s := by
        rw [h1, ← tp_conjTranspose]
        have h := congrArg (fun M => (symJ d s)ᴴ * (tp g : Matrix (Cfg d s) (Cfg d s) ℂ) * M) h2
        simp only [Matrix.mul_assoc] at h ⊢
        convert h using 1 <;> rfl
    _ = _ := by
        rw [tp_Gfull hg]
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

end Rho

end Kpz.CurrentBound
