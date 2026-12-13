module

public import Squeezing.HybridCasimir
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section


/-! # Ordinary Wineland floor for products of spin-1/2 states

The x,y,z entries of each Bloch vector are Pauli means, i.e. twice the
corresponding one-site spin means. The vectors need not be parallel. -/

noncomputable section
namespace Squeezing.ProductFloor
open Finset

def along {N : ℕ} (x y z : Fin N → ℝ) (u v w : ℝ) (i : Fin N) : ℝ :=
  u*x i + v*y i + w*z i

/-- The discarded projection vanishes in the sum because the measured axis
is orthogonal to the *total* polarization. -/
theorem bloch_floor {N : ℕ} (x y z : Fin N → ℝ) (u v w : ℝ)
    (hsite : ∀ i, x i^2+y i^2+z i^2 ≤ 1) (hunit : u^2+v^2+w^2=1)
    (horth : u*(∑ i, x i)+v*(∑ i,y i)+w*(∑ i,z i)=0) :
    (∑ i,x i)^2+(∑ i,y i)^2+(∑ i,z i)^2 ≤
      (N:ℝ)*(∑ i, (1-(along x y z u v w i)^2)) := by
  let a := along x y z u v w
  have ha : (∑ i, a i) = 0 := by
    simpa only [a,along,Finset.sum_add_distrib,← Finset.mul_sum] using! horth
  have sub (f : Fin N → ℝ) (c : ℝ) :
      (∑ i, f i)^2 ≤ (N:ℝ)*∑ i, (f i-c*a i)^2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => f i-c*a i)
    simpa only [Finset.sum_sub_distrib,←Finset.mul_sum,ha,mul_zero,sub_zero,
      Finset.card_univ,Fintype.card_fin] using h
  have hterm (i : Fin N) : (x i-u*a i)^2+(y i-v*a i)^2+(z i-w*a i)^2 ≤ 1-(a i)^2 := by
    calc
      _ = (x i^2+y i^2+z i^2)-(a i)^2 := by
        dsimp [a,along]; linear_combination (u*x i+v*y i+w*z i)^2*hunit
      _ ≤ _ := sub_le_sub_right (hsite i) _
  have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => hterm i)) (Nat.cast_nonneg (α:=ℝ) N)
  simp only [Finset.sum_add_distrib,mul_add] at hsum
  change _ ≤ (N:ℝ)*∑ i, (1-(a i)^2)
  linarith only [sub x u,sub y v,sub z w,hsum]

/-- Physical normalization: mean spin is half the Bloch-vector sum and the
product's spin projection variance is one quarter of Σ(1−a_i²). -/
theorem product_sql {N : ℕ} (x y z : Fin N → ℝ) (u v w M2 var : ℝ)
    (hsite : ∀ i, x i^2+y i^2+z i^2 ≤ 1) (hunit : u^2+v^2+w^2=1)
    (horth : u*(∑ i, x i)+v*(∑ i,y i)+w*(∑ i,z i)=0)
    (hM : M2=((∑ i,x i)^2+(∑ i,y i)^2+(∑ i,z i)^2)/4)
    (hvar : var=(∑ i,(1-(along x y z u v w i)^2))/4) :
    M2 ≤ N*var := by
  rw [hM,hvar]
  linarith only [bloch_floor x y z u v w hsite hunit horth]

/-- The argument includes arbitrary pure on-site spinors, including
different directions and phases on every site. -/
def bx (a b : ℂ) : ℝ := 2*(a.re*b.re+a.im*b.im)
def bySpin (a b : ℂ) : ℝ := 2*(a.re*b.im-a.im*b.re)
def bz (a b : ℂ) : ℝ := Complex.normSq a - Complex.normSq b

theorem pure_bloch (a b : ℂ) (hn : Complex.normSq a+Complex.normSq b=1) :
    bx a b^2 + bySpin a b^2 + bz a b^2 = 1 := by
  calc
    _ = (Complex.normSq a+Complex.normSq b)^2 := by
      simp only [bx,bySpin,bz,Complex.normSq_apply]; ring
    _ = _ := by rw [hn]; norm_num

open ChainOperators SpinTraces Exchange CollectiveTraces GuardHilbert
open scoped BigOperators InnerProductSpace

variable {N : ℕ}
def tensor (u : Fin N → Bool → ℂ) : Space N := WithLp.toLp 2 (fun x => ∏ i, u i (x i))
def dot (f g : Bool → ℂ) : ℂ := ∑ i, g i * star (f i)
def act (A : Bool → Bool → ℂ) (f : Bool → ℂ) (i : Bool) : ℂ := ∑ j, A i j*f j
def oneMean (A : Bool → Bool → ℂ) (f : Bool → ℂ) : ℂ := dot f (act A f)

theorem tensor_inner (u v : Fin N → Bool → ℂ) :
    ⟪tensor u,tensor v⟫_ℂ = ∏ i, dot (u i) (v i) := by
  rw [PiLp.inner_apply]
  change (∑ x : Config N, (∏ i, v i (x i))*star (∏ i,u i (x i)))=_
  simp_rw [star_prod,←Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : Fin N) (b : Bool) => v i b*star (u i b))).symm

theorem tensor_local (u : Fin N → Bool → ℂ) (A : Bool → Bool → ℂ) (i : Fin N) :
    localOp A i (tensor u) = tensor (Function.update u i (act A (u i))) := by
  apply PiLp.ext
  intro x
  let r := ∏ j ∈ Finset.univ.erase i, u j (x j)
  have hs (b : Bool) : tensor u (Function.update x i b) = u i b*r := by
    change (∏ j, u j (Function.update x i b j))=_
    rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ i),Function.update_self]
    congr 1; apply Finset.prod_congr rfl; intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have ht : tensor (Function.update u i (act A (u i))) x = act A (u i) (x i)*r := by
    change (∏ j, Function.update u i (act A (u i)) j (x j))=_
    rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ i),Function.update_self]
    congr 1; apply Finset.prod_congr rfl; intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [localOp_apply,ht]
  simp only [act,Finset.sum_mul,hs,mul_assoc]

private theorem reduced_update (u v : Fin N → Bool → ℂ) (f : Bool → ℂ)
    (i : Fin N) :
    ⟪tensor u,tensor (Function.update v i f)⟫_ℂ =
      dot (u i) f*∏ j ∈ Finset.univ.erase i,dot (u j) (v j) := by
  rw [tensor_inner,←Finset.mul_prod_erase _ _ (Finset.mem_univ i),Function.update_self]
  congr 1; apply Finset.prod_congr rfl; intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem tensor_one (u : Fin N → Bool → ℂ) (h : ∀i, dot (u i) (u i)=1)
    (A : Bool → Bool → ℂ) (i : Fin N) :
    ⟪tensor u,localOp A i (tensor u)⟫_ℂ = oneMean A (u i) := by
  simp [tensor_local,reduced_update,h,oneMean]

theorem tensor_two (u : Fin N → Bool → ℂ) (h : ∀i, dot (u i) (u i)=1)
    (A : Bool → Bool → ℂ) (i j : Fin N) (hne : i≠j) :
    ⟪tensor u,localOp A i (localOp A j (tensor u))⟫_ℂ = oneMean A (u i)*oneMean A (u j) := by
  rw [tensor_local,tensor_local,reduced_update,Function.update_of_ne hne]
  unfold oneMean; congr 1
  have mem : j ∈ Finset.univ.erase i := by simp [hne.symm]
  rw [←Finset.mul_prod_erase _ _ mem,Function.update_self]
  suffices (∏ k ∈ (Finset.univ.erase i).erase j,
      dot (u k) (Function.update u j (act A (u j)) k)) = 1 by rw [this,mul_one]
  apply Finset.prod_eq_one
  intro k hk
  rw [Function.update_of_ne (Finset.mem_erase.mp hk).1,h]

def pauli (x y z : ℝ) (i j : Bool) : ℂ :=
  (x:ℂ)*OAT.X i j + (y:ℂ)*OAT.Y i j + (z:ℂ)*OAT.Z i j

theorem pauli_mean (x y z : ℝ) (f : Bool → ℂ) :
    oneMean (pauli x y z) f =
      ((x*bx (f true) (f false) + y*bySpin (f true) (f false) + z*bz (f true) (f false) : ℝ):ℂ) := by
  apply Complex.ext <;> simp [oneMean,dot,act,pauli,OAT.X,OAT.Y,OAT.Z,OAT.sign,
    Complex.mul_re,Complex.mul_im,bx,bySpin,bz,Complex.normSq_apply] <;> ring

theorem pauli_square (x y z : ℝ) (h : x^2+y^2+z^2=1) (i j : Bool) :
    (∑ k, pauli x y z i k*pauli x y z k j) = if i=j then 1 else 0 := by
  cases i <;> cases j <;> apply Complex.ext <;>
    simp [pauli,OAT.X,OAT.Y,OAT.Z,OAT.sign,Complex.mul_re,Complex.mul_im] <;>
    nlinarith only [h]

theorem spin_pauli (N : ℕ) (u v w : ℝ) :
    FieldRotation.spin (N:=N) u v w = ((1/2 : ℝ):ℂ) • sumLocal N (pauli u v w) := by
  rw [FieldRotation.spin,HybridCasimir.transverse_split,HybridCasimir.x_halfSpin,
    HybridCasimir.y_halfSpin,HybridCasimir.z_halfSpin]
  simp only [HybridCasimir.halfSpin,sumLocal,Finset.smul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply ContinuousLinearMap.ext; intro ψ; apply PiLp.ext; intro x
  simp only [add_apply,smul_apply,PiLp.add_apply,
    PiLp.smul_apply,smul_eq_mul,localOp_apply,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  push_cast; unfold pauli; ring

private theorem sumMean (u : Fin N → Bool → ℂ) (h : ∀i, dot (u i) (u i)=1)
    (A : Bool → Bool → ℂ) (a : Fin N→ℝ) (ha : ∀i, oneMean A (u i) = (a i:ℂ)) :
    expval (sumLocal N A) (tensor u) = ∑i,a i := by
  simp only [expval,sumLocal,sum_apply,inner_sum,Complex.re_sum,
    tensor_one u h,ha,Complex.ofReal_re]

private theorem sumVar (u : Fin N → Bool → ℂ) (h : ∀i, dot (u i) (u i)=1)
    (A : Bool → Bool → ℂ) (a : Fin N→ℝ) (ha : ∀i, oneMean A (u i) = (a i:ℂ))
    (hA : ∀i j, (∑ k,A i k*A k j)=if i=j then 1 else 0) :
    variance (sumLocal N A) (tensor u) = ∑ i,(1-(a i)^2) := by
  have pair (i j : Fin N) : (⟪tensor u,localOp A i (localOp A j (tensor u))⟫_ℂ).re =
      a i*a j+(if i=j then 1-(a i)^2 else 0) := by
    by_cases hij : i=j
    · subst j; rw [same_site,tensor_one _ h]
      have ha' : act (fun i j => ∑ k,A i k*A k j) (u i) = u i := by
        funext j; unfold act; simp_rw [hA]; simp [ite_mul]
      unfold oneMean; rw [ha',h]; simp; ring
    · rw [tensor_two _ h _ _ _ hij,ha,ha,←Complex.ofReal_mul,Complex.ofReal_re,ite_eq_right hij,add_zero]
  rw [variance,sumMean u h A a ha]
  simp only [expval,ContinuousLinearMap.comp_apply,sumLocal,sum_apply,
    map_sum,inner_sum,Complex.re_sum,pair,Finset.sum_add_distrib]
  simp only [←Finset.mul_sum, ←Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ,ite_true]
  ring

private def localX (f : Bool→ℂ) := bx (f true) (f false)
private def localY (f : Bool→ℂ) := bySpin (f true) (f false)
private def localZ (f : Bool→ℂ) := bz (f true) (f false)

private theorem spinMean (u : Fin N → Bool → ℂ) (hu : ∀i, dot (u i) (u i)=1)
    (x y z : ℝ) : expval (FieldRotation.spin (N:=N) x y z) (tensor u) =
    (∑ i, along (localX ∘ u) (localY ∘ u) (localZ ∘ u) x y z i)/2 := by
  rw [spin_pauli,expval_rsmul,sumMean u hu _ _ (fun i => pauli_mean _ _ _ _)]
  dsimp [along,localX,localY,localZ]; ring

private theorem spinVar (u : Fin N → Bool → ℂ) (hu : ∀i, dot (u i) (u i)=1)
    (x y z : ℝ) (h : x^2+y^2+z^2=1) :
    variance (FieldRotation.spin (N:=N) x y z) (tensor u) =
    (∑ i,(1-(along (localX ∘ u) (localY ∘ u) (localZ ∘ u) x y z i)^2))/4 := by
  rw [spin_pauli,variance_rsmul,sumVar u hu _ _ (fun i => pauli_mean _ _ _ _) (pauli_square _ _ _ h)]
  dsimp [along,localX,localY,localZ]; ring

/-- No on-site product of arbitrary pure spinors can have an ordinary
Wineland witness below one. This theorem uses the microscopic definition of
IsProduct and computes both moments on the full tensor Hilbert space. -/
theorem isProduct_no_gain {ψ : Space N} (hprod : Conjecture.IsProduct ψ) {q : ℝ}
    (hsq : Conjecture.squeezeWitness ψ q) : 1≤q := by
  obtain ⟨u,hn,hψ⟩ := hprod
  have hket : ψ=tensor u := by apply PiLp.ext; intro x; exact hψ x
  subst ψ
  have hu (i : Fin N) : dot (u i) (u i)=1 := by
    simpa [dot,Complex.star_def,Complex.mul_conj,←Complex.ofReal_add] using
      congrArg Complex.ofReal (hn i)
  let x := localX ∘ u
  let y := localY ∘ u
  let z := localZ ∘ u
  have hzero (O : Op N) : (0:ℂ) • O = 0 := by
    ext φ k; change (0:ℂ)*(O φ k)=0; ring
  have hex : expval (jx N) (tensor u) = (∑ i,x i)/2 := by
    have h := spinMean u hu 1 0 0
    rw [FieldRotation.spin,HybridCasimir.transverse_split] at h
    simpa [along,x,hzero] using! h
  have hey : expval (Conjecture.jy N) (tensor u) = (∑ i,y i)/2 := by
    have h := spinMean u hu 0 1 0
    rw [FieldRotation.spin,HybridCasimir.transverse_split] at h
    simpa [Conjecture.jy,along,y,hzero] using! h
  have hez : expval (jz N) (tensor u) = (∑ i,z i)/2 := by
    have h := spinMean u hu 0 0 1
    rw [FieldRotation.spin,HybridCasimir.transverse_split] at h
    simpa [along,z,hzero] using! h
  let M2 := (expval (jx N) (tensor u))^2 + (expval (Conjecture.jy N) (tensor u))^2 +
    (expval (jz N) (tensor u))^2
  obtain ⟨hpos,a,b,c,habc,horth,hwin⟩ := hsq
  change 0<M2 at hpos
  change N*variance (FieldRotation.spin (N:=N) a b c) (tensor u) ≤ q*M2 at hwin
  have hh : a*(∑ i,x i)+b*(∑ i,y i)+c*(∑ i,z i)=0 := by
    rw [hex,hey,hez] at horth
    linarith only [horth]
  have hM : M2=((∑ i,x i)^2+(∑ i,y i)^2+(∑ i,z i)^2)/4 := by
    unfold M2; rw [hex,hey,hez]; ring
  have hs (i : Fin N) : x i^2+y i^2+z i^2 ≤ 1 :=
    (pure_bloch (u i true) (u i false) (hn i)).le
  have hb := product_sql x y z a b c M2 _ hs habc hh hM (spinVar u hu _ _ _ habc)
  exact le_of_mul_le_mul_right (a:=M2) (by simpa only [one_mul] using! hb.trans hwin) hpos

end Squeezing.ProductFloor
