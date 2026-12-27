module

public import ExactResults.PellIndex

/-!
# Recovering the signed fraction

The two coordinates of the squared surd determine m and w. After multiplication
by a prescribed unit, a norm calculation detects the allowed sign.
-/

@[expose] public section

namespace ExactResults.PellSquare

open PellIndex DriftTest

def z (p q : ℤ) : Surd := ⟨p-q,q⟩

def coefficients (u v : ℤ) : Surd := ⟨u+2*v,-u-v⟩

def top (J Q δ ν : ℤ) : Surd :=
  if ν=1 then ⟨Q,(J+δ)/2⟩ else ⟨J+δ,Q⟩

def scaled (J Q δ ν : ℤ) : Surd := ⟨ν*(J*δ+2*Q^2),ν*Q*(J+δ)⟩

def signAt (d : ℕ) (ν : ℤ) := if ν=1 then (-1:ℤ)^d else -(-1:ℤ)^d

variable {p q n J Q δ ν : ℤ} {d : ℕ}

lemma square_z (p q : ℤ) : z p q ^ 2 = coefficients (m p q) (w p q) := by
  rw [sq]
  apply Zsqrtd.ext
  · rw [Zsqrtd.re_mul]
    change (p-q)*(p-q)+2*q*q = m p q + 2*w p q
    unfold m j w
    ring
  · rw [Zsqrtd.im_mul]
    change (p-q)*q+q*(p-q) = -m p q - w p q
    unfold m j w
    ring

lemma norm_z (p q : ℤ) : (z p q).norm = -j p q := by
  rw [Zsqrtd.norm_def]
  change (p-q)*(p-q)-2*q*q = _
  unfold j
  ring

lemma coefficients_inj {u v x y : ℤ} (h : coefficients u v = coefficients x y) :
    u=x ∧ v=y := by
  have e : u+2*v=x+2*y := congrArg Zsqrtd.re h
  have f : -u-v= -x-y := congrArg Zsqrtd.im h
  omega

lemma rotate (u v : ℤ) : coefficients u v * root = (⟨-u,v⟩ : Surd) := by
  apply Zsqrtd.ext
  · rw [Zsqrtd.re_mul]
    change (u+2*v)*1+2*(-u-v)*1 = -u
    ring
  · rw [Zsqrtd.im_mul]
    change (u+2*v)*1+(-u-v)*1 = v
    ring

lemma half (h : Shape J Q δ ν) (ho : J%2=1) :
    2*((J+δ)/2) = J+δ := by
  have := h.2.2.2.1
  omega

lemma top_squared (h : Shape J Q δ ν) (ho : J%2=1) :
    top J Q δ ν ^ 2 = scaled J Q δ ν := by
  have hp := h.2.2.1
  have he := half h ho
  have hd : δ^2=1 := by rcases h.2.2.2.1 with rfl|rfl <;> norm_num
  rw [sq]
  rcases h.2.2.2.2 with rfl|rfl
  · apply Zsqrtd.ext
    · change Q*Q+2*((J+δ)/2)*((J+δ)/2)=1*(J*δ+2*Q^2)
      apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
      linear_combination hp + hd + (2*((J+δ)/2)+J+δ)*he
    · change Q*((J+δ)/2)+((J+δ)/2)*Q=1*Q*(J+δ)
      linear_combination Q*he
  · apply Zsqrtd.ext
    · change (J+δ)*(J+δ)+2*Q*Q=2*(J*δ+2*Q^2)
      linear_combination hp+hd
    · change (J+δ)*Q+Q*(J+δ)=2*Q*(J+δ)
      ring


lemma square_rotate (he : J^2+1=2*Q^2) (hn : n=Q*(J-δ)) :
    coefficients (ν*(4*Q*n+δ)) (ν*(2*J*n+Q)) * root * (⟨J,Q⟩ : Surd)^2 =
      (⟨ν*δ,ν*Q⟩ : Surd) := by
  rw [rotate,sq]
  subst n
  apply Zsqrtd.ext
  · simp only [Zsqrtd.re_mul,Zsqrtd.im_mul]
    norm_num
    linear_combination ν*(4*Q*(Q*(J-δ))-δ)*he
  · simp only [Zsqrtd.im_mul,Zsqrtd.re_mul]
    norm_num
    linear_combination ν*(2*J*(Q*(J-δ))-Q)*he

lemma scale_squared (h : Shape J Q δ ν) (ht : term d = (⟨J,Q⟩ : Surd))
    (hn : n=Q*(J-δ)) :
    coefficients (ν*(4*Q*n+δ)) (ν*(2*J*n+Q)) * (root^(3*d+2))^2 =
      top J Q δ ν ^2 := by
  have ho : J%2=1 := by simpa only [ht] using (term_odd d).1
  have hu : (root^(3*d+2))^2 = root * term d^2 * term d := by
    rw [term,←pow_mul,←pow_mul,←pow_succ',←pow_add]
    congr 1
    omega
  rw [hu,ht,←mul_assoc,←mul_assoc,square_rotate h.2.2.1 hn,top_squared h ho]
  apply Zsqrtd.ext
  · simp only [Zsqrtd.re_mul,scaled]
    norm_num
    ring
  · simp only [Zsqrtd.im_mul,scaled]
    ring


lemma sign_square (d : ℕ) : ((-1:ℤ)^d)^2=1 := by
  rw [← pow_mul,mul_comm,pow_mul]
  norm_num

lemma sign_alt (d : ℕ) (ν : ℤ) : signAt d ν = 1 ∨ signAt d ν = -1 := by
  have e : signAt d ν ^ 2 = (1:ℤ)^2 := by
    unfold signAt
    split <;> simp only [neg_sq,sign_square,one_pow]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp e

lemma sign_formula (d : ℕ) (hv : ν=1 ∨ ν=2) :
    signAt d ν = (-1:ℤ)^(d+ν.toNat-1) := by
  rcases hv with rfl | rfl
  · simp [signAt]
  · rw [show d+Int.toNat 2-1=d+1 by omega,pow_succ]
    norm_num [signAt]

lemma norm_top (h : Shape J Q δ ν) (ho : J%2=1) :
    (top J Q δ ν).norm = (if ν=1 then -δ else δ)*(ν*J) := by
  have hh := half h ho
  have hp := h.2.2.1
  have he : δ^2=1 := by rcases h.2.2.2.1 with rfl|rfl <;> norm_num
  rw [Zsqrtd.norm_def]
  rcases h.2.2.2.2 with rfl|rfl
  · rw [ite_eq_left rfl]
    change Q*Q-2*((J+δ)/2)*((J+δ)/2)= -δ*(1*J)
    apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
    linear_combination -hp - he - (2*((J+δ)/2)+J+δ)*hh
  · rw [ite_eq_right (by decide : (2:ℤ) ≠ 1)]
    change (J+δ)*(J+δ)-2*Q*Q=δ*(2*J)
    linear_combination hp+he

lemma norm_iff (h : Shape J Q δ ν) (ho : J%2=1) (d : ℕ) :
    (top J Q δ ν).norm = -(ν*J) * (root^(3*d+2)).norm ↔ δ=signAt d ν := by
  rw [norm_top h ho,root_norm,neg_mul,← mul_neg,mul_comm (ν*J)]
  have hn : ν*J ≠ 0 := mul_ne_zero (by rcases h.2.2.2.2 with rfl|rfl <;> decide) h.1.ne'
  rw [mul_left_inj' hn]
  unfold signAt
  split <;> simp


lemma power_pos (d : ℕ) : 0 < (root^(d+1)).re ∧ 0 < (root^(d+1)).im := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [pow_succ root (d+1),Zsqrtd.re_mul,Zsqrtd.im_mul]
    change 0 < (root^(d+1)).re*1 + 2*(root^(d+1)).im*1 ∧
           0 < (root^(d+1)).re*1 + (root^(d+1)).im*1
    omega

lemma top_nonneg (h : Shape J Q δ ν) :
    0 ≤ (top J Q δ ν).re ∧ 0 ≤ (top J Q δ ν).im := by
  have hj := h.1
  have hq := h.2.1
  have hd := h.2.2.2.1
  rcases h.2.2.2.2 with rfl|rfl
  · change 0 ≤ Q ∧ 0 ≤ (J+δ)/2
    omega
  · change 0 ≤ J+δ ∧ 0 ≤ Q
    omega

lemma positive_coordinate {x y : Surd} (hx : x.norm < 0) (hi : 0 < x.im)
    (hy : 0 < y.re ∧ 0 < y.im) :
    0 < (x*y).re ∨ 0 < (x*y).im := by
  by_contra! he
  have hs : x.re < 0 := by
    by_contra! h
    have hk := he.2
    rw [Zsqrtd.im_mul] at hk
    linarith [mul_nonneg h hy.2.le,mul_pos hi hy.1]
  have hb : x.im * (x*y).re - x.re * (x*y).im = -x.norm * y.im := by
    rw [Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.norm_def]
    ring
  linarith [mul_pos (neg_pos.mpr hx) hy.2,
    mul_nonpos_of_nonneg_of_nonpos hi.le he.1,mul_nonneg_of_nonpos_of_nonpos hs.le he.2]

lemma sign_choice {x y : Surd} (hx : x.norm < 0) (hi : 0 < x.im)
    (hy : 0 < y.re ∧ 0 < y.im) {u : Surd} (hu : 0 ≤ u.re ∧ 0 ≤ u.im)
    (he : (x*y)^2=u^2) : x*y = u := by
  let _ : Zsqrtd.Nonsquare 2 := two_nonsquare
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · exact h
  have hh := positive_coordinate hx hi hy
  rw [h,Zsqrtd.re_neg,Zsqrtd.im_neg] at hh
  omega

lemma sign_reverse {x y : Surd} (hx : x.norm < 0)
    (hy : 0 < y.re ∧ 0 < y.im) (hu : 0 ≤ (x*y).re ∧ 0 ≤ (x*y).im) : 0 < x.im := by
  by_contra! h
  obtain h|h := h.lt_or_eq
  · have hh := positive_coordinate (x := -x) (y := y) (by simpa only [Zsqrtd.norm_neg])
      (by rw [Zsqrtd.im_neg];omega) hy
    rw [neg_mul,Zsqrtd.re_neg,Zsqrtd.im_neg] at hh
    omega
  rw [Zsqrtd.norm_def,h] at hx
  nlinarith [sq_nonneg x.re]


lemma top_primitive (h : Shape J Q δ ν) (ho : J%2=1) (hq : Q%2=1) :
    IsCoprime (top J Q δ ν).re (top J Q δ ν).im := by
  have hh := half h ho
  have hp := h.2.2.1
  have hd : δ^2=1 := by rcases h.2.2.2.1 with rfl|rfl <;> norm_num
  have hu : 2*(Q/2) + 1 = Q := by omega
  have he : (-(Q/2)*(δ-J))*(J+δ)+(1-2*(Q/2)*Q)*Q=1 := by
    linear_combination (Q/2)*hp - (Q/2)*hd - hu
  rcases h.2.2.2.2 with rfl|rfl
  · change IsCoprime Q ((J+δ)/2)
    refine ⟨1-2*(Q/2)*Q,2*(-(Q/2)*(δ-J)),?_⟩
    linear_combination he + (-(Q/2)*(δ-J))*hh
  · exact ⟨-(Q/2)*(δ-J),1-2*(Q/2)*Q,he⟩

lemma primitive_pullback (p q : ℤ) (u : Surd)
    (h : IsCoprime (z p q*u).re (z p q*u).im) : IsCoprime p q := by
  obtain ⟨c,e,he⟩ := h
  refine ⟨c*u.re+e*u.im,c*(2*u.im-u.re)+e*(u.re-u.im),?_⟩
  rw [Zsqrtd.re_mul,Zsqrtd.im_mul] at he
  change c*((p-q)*u.re+2*q*u.im)+e*((p-q)*u.im+q*u.re)=1 at he
  linear_combination he

theorem forward (h : Shape J Q δ ν) (ht : term d = (⟨J,Q⟩ : Surd))
    (hn : n=Q*(J-δ)) (hj : j p q=ν*J) (hk : k n p q=ν*Q)
    (ha : a n p q=ν*δ) (hq : 0 < q) :
    z p q * root^(3*d+2) = top J Q δ ν ∧ δ = signAt d ν := by
  have hm : m p q = ν*(4*Q*n+δ) := by
    unfold a at ha
    rw [hk] at ha
    linarith
  have hw : w p q = ν*(2*J*n+Q) := by
    unfold k at hk
    rw [hj] at hk
    linarith
  have ht' : (z p q).norm = -(ν*J) := by rw [norm_z,hj]
  have hv : 0 < ν := by rcases h.2.2.2.2 with rfl|rfl <;> decide
  have hr : z p q * root^(3*d+2) = top J Q δ ν := by
    apply sign_choice (by rw [ht']; exact neg_neg_of_pos (mul_pos hv h.1)) hq
      (power_pos (3*d+1)) (top_nonneg h)
    rw [mul_pow,square_z,hm,hw,scale_squared h ht hn]
  refine ⟨hr, (norm_iff h (by simpa only [ht] using (term_odd d).1) d).mp ?_⟩
  rw [←hr,Zsqrtd.norm_mul,ht']


lemma reflected_square (h : Shape J Q δ ν) (ht : term d = (⟨J,Q⟩ : Surd))
    (hn : n=Q*(J-δ)) (hz : z p q * root^(3*d+2) = top J Q δ ν) :
    m p q=ν*(4*Q*n+δ) ∧ w p q=ν*(2*J*n+Q) := by
  have he := scale_squared h ht hn
  rw [←hz,mul_pow,square_z] at he
  have hu : (root^(3*d+2))^2 * (invRoot^(3*d+2))^2 = 1 := by
    rw [←mul_pow,←mul_pow,root_unit,one_pow,one_pow]
  have hh := congrArg (fun x => x * (invRoot^(3*d+2))^2) he
  simp only [mul_assoc _ ((root^(3*d+2))^2) _,hu,mul_one] at hh
  exact coefficients_inj hh.symm

theorem backward (h : Shape J Q δ ν) (ht : term d = (⟨J,Q⟩ : Surd))
    (hn : n=Q*(J-δ)) (hz : z p q * root^(3*d+2) = top J Q δ ν)
    (hs : δ = signAt d ν) :
    0 < q ∧ IsCoprime p q ∧ j p q=ν*J ∧ k n p q=ν*Q ∧ a n p q=ν*δ ∧ b n p q=0 := by
  have ho : J%2=1 := by simpa only [ht] using (term_odd d).1
  have hq : Q%2=1 := by simpa only [ht] using (term_odd d).2
  have hv : 0 < ν := by rcases h.2.2.2.2 with rfl|rfl <;> decide
  have he := (norm_iff h ho d).mpr hs
  rw [←hz,Zsqrtd.norm_mul,root_norm] at he
  have hh := mul_right_cancel₀ (pow_ne_zero d (by decide : (-1 : ℤ) ≠ 0)) he
  have hj : j p q=ν*J := by rw [norm_z] at hh; linarith
  have hi : 0 < q := by
    have hg := top_nonneg h
    rw [←hz] at hg
    exact sign_reverse (by rw [hh];exact neg_neg_of_pos (mul_pos hv h.1)) (power_pos (3*d+1)) hg
  have hu := top_primitive h ho hq
  rw [←hz] at hu
  obtain ⟨hm,hw⟩ := reflected_square h ht hn hz
  have hk : k n p q=ν*Q := by unfold k;rw [hw,hj];ring
  have ha : a n p q=ν*δ := by unfold a;rw [hm,hk];ring
  refine ⟨hi,primitive_pullback _ _ _ hu,hj,hk,ha,?_⟩
  unfold b disc
  rw [hk,hj,ha,hn]
  linear_combination ν^2*Q*(J-δ)*h.2.2.1

end ExactResults.PellSquare
