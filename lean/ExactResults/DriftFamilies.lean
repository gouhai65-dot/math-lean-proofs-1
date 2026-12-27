module

public import ExactResults.PellSquare

/-!
# The two exceptional families

Both the parametrization and its converse are over integers. The isolated small
solution has index 2, numerator −1 and denominator 3. The first family is indexed
from 1, so its term with index zero and vanishing target index is excluded.
-/

@[expose] public section

namespace ExactResults.DriftFamilies

open PellIndex DriftTest PellSquare

def level (d : ℕ) (ν : ℤ) : ℤ :=
  (term d).im * ((term d).re - signAt d ν)

def vector (d : ℕ) (ν : ℤ) : Surd :=
  top (term d).re (term d).im (signAt d ν) ν * invRoot^(3*d+2)

def numer (d : ℕ) (ν : ℤ) := (vector d ν).re + (vector d ν).im
def denom (d : ℕ) (ν : ℤ) := (vector d ν).im

def Family (ν n p q : ℤ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ n=level d ν ∧ p=numer d ν ∧ q=denom d ν

variable {p q n J Q δ ν : ℤ} {d : ℕ}

lemma cancel_root (i : ℕ) (x y : Surd) : x * root^i = y ↔ x = y * invRoot^i := by
  constructor
  · rintro rfl
    rw [mul_assoc,← mul_pow,root_unit,one_pow,mul_one]
  · rintro rfl
    rw [mul_assoc,← mul_pow,mul_comm invRoot root,root_unit,one_pow,mul_one]

theorem coordinates (d : ℕ) (ν p q : ℤ) :
    z p q * root^(3*d+2) = top (term d).re (term d).im (signAt d ν) ν ↔
      p=numer d ν ∧ q=denom d ν := by
  rw [cancel_root]
  change z p q = vector d ν ↔ _
  constructor
  · intro he
    have he₁ : p-q=(vector d ν).re := congrArg Zsqrtd.re he
    have he₂ : q=(vector d ν).im := congrArg Zsqrtd.im he
    exact ⟨by unfold numer; omega,he₂⟩
  · rintro ⟨rfl,rfl⟩
    exact Zsqrtd.ext (show (vector d ν).re+(vector d ν).im-(vector d ν).im =
      (vector d ν).re by ring) rfl

lemma valid_shape (d : ℕ) (hv : ν=1 ∨ ν=2) :
    Shape (term d).re (term d).im (signAt d ν) ν :=
  ⟨(term_pos d).1,(term_pos d).2,pell d,sign_alt d ν,hv⟩

lemma level_pos (hd : 0 < d) (ν : ℤ) : 0 < level d ν := by
  have hh := (large_term hd).1
  have hs := sign_alt d ν
  exact mul_pos (term_pos d).2 (by omega)

theorem realization (d : ℕ) (hv : ν=1 ∨ ν=2) :
    let n := level d ν
    let p := numer d ν
    let q := denom d ν
    0 < q ∧ IsCoprime p q ∧ j p q=ν*(term d).re ∧ k n p q=ν*(term d).im ∧
      a n p q=ν*signAt d ν ∧ b n p q=0 := by
  exact backward (d := d) (n := level d ν) (valid_shape d hv) rfl rfl
    ((coordinates d ν _ _).mpr ⟨rfl,rfl⟩) rfl

lemma recover (hn : 0 < n) (hq : 0 < q) (hpq : IsCoprime p q) (hb : b n p q=0) :
    ∃ d : ℕ, ∃ ν : ℤ, (ν=1 ∨ ν=2) ∧ n=level d ν ∧ p=numer d ν ∧ q=denom d ν := by
  obtain ⟨J,Q,δ,ν,h,he,hj,hk,ha⟩ := scale_sign hn hq hpq hb
  obtain ⟨d,hd⟩ := classify J Q h.1 h.2.1 h.2.2.1
  obtain ⟨hz,hs⟩ := forward h hd he hj hk ha hq
  refine ⟨d,ν,h.2.2.2.2,?_,(coordinates d ν p q).mp ?_⟩
  · rw [level,hd,←hs]
    exact he
  · rw [hd,←hs]
    exact hz


lemma family_valid (hv : ν=1 ∨ ν=2) (hf : Family ν n p q) :
    0 < n ∧ 0 < q ∧ IsCoprime p q ∧ b n p q=0 := by
  obtain ⟨d,hd,rfl,rfl,rfl⟩ := hf
  obtain ⟨hq,hc,_,_,_,hb⟩ := realization d hv
  exact ⟨level_pos hd _,hq,hc,hb⟩

theorem classification (n p q : ℤ) :
    (0 < n ∧ 0 < q ∧ IsCoprime p q ∧ b n p q=0) ↔
    Family 1 n p q ∨ Family 2 n p q ∨ (n=2 ∧ p= -1 ∧ q=3) := by
  constructor
  · rintro ⟨hn,hq,hc,hb⟩
    obtain ⟨d,ν,hv,rfl,rfl,rfl⟩ := recover hn hq hc hb
    rcases Nat.eq_zero_or_pos d with rfl|hd
    · rcases hv with rfl|rfl
      · exact False.elim ((by decide : ¬ 0 < level 0 1) hn)
      · exact Or.inr (Or.inr (by decide))
    rcases hv with rfl|rfl
    · exact Or.inl ⟨d,hd,rfl,rfl,rfl⟩
    · exact Or.inr (Or.inl ⟨d,hd,rfl,rfl,rfl⟩)
  · rintro (h|h|⟨rfl,rfl,rfl⟩)
    · exact family_valid (.inl rfl) h
    · exact family_valid (.inr rfl) h
    · exact ⟨by decide,by decide,⟨-1,0,by decide⟩,by decide⟩

theorem first_rows : Family 1 40 (-9) 22 ∧ Family 2 30 (-11) 27 :=
  ⟨⟨1,by decide,by decide,by decide,by decide⟩,
   ⟨1,by decide,by decide,by decide,by decide⟩⟩


def height (p q : ℤ) := max |p| q

lemma height_of_positive (hq : 0 < q) (hj : 0 < j p q) (hm : 0 < m p q) :
    height p q = q := by
  have hw : 0 < w p q := by unfold w; nlinarith [sq_nonneg p]
  have h : m p q + w p q = 2 * (q-p)*q := by unfold m j w;ring
  have hu : p < q := by
    by_contra! hp
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp) hq.le]
  have hl : -q < p := by
    by_contra! hp
    unfold j at hj
    have hh : 2*q ≤ q-p := by omega
    nlinarith [mul_self_le_mul_self (by omega : 0 ≤ 2*q) hh]
  exact max_eq_right (abs_le.mpr ⟨hl.le,hu.le⟩)

theorem height_formula (hd : 0 < d) (hv : ν=1 ∨ ν=2) :
    let n := level d ν
    let p := numer d ν
    let q := denom d ν
    let J := (term d).re
    let Q := (term d).im
    height p q = q ∧ 4*q^2 = ν*(4*(J+Q)*n+J+2*Q+signAt d ν) := by
  dsimp only
  let J := (term d).re
  let Q := (term d).im
  let n := level d ν
  let p := numer d ν
  let q := denom d ν
  obtain ⟨hq,_,hj,hk,ha,_⟩ := realization d hv
  have hn : 0 < n := level_pos hd ν
  have hν : 0 < ν := by omega
  have hQ : 0 < Q := (term_pos d).2
  have hm : m p q=ν*(4*Q*n+signAt d ν) := by
    unfold a at ha
    rw [hk] at ha
    unfold p q Q n
    linarith
  have hw : w p q=ν*(2*J*n+Q) := by
    unfold k at hk
    rw [hj] at hk
    unfold p q J n Q
    linarith
  constructor
  · apply height_of_positive hq
    · rw [hj]
      exact mul_pos hν (term_pos d).1
    · change 0 < m p q
      rw [hm]
      apply mul_pos hν
      have hh : 1 ≤ Q*n := mul_pos hQ hn
      have hs := sign_alt d ν
      nlinarith [show -1 ≤ signAt d ν by omega]
  · change 4*q^2 = ν*(4*(J+Q)*n+J+2*Q+signAt d ν)
    have hj' : j p q=ν*J := hj
    rw [gap_square p q,hm,hw,hj']
    ring


theorem scale_eq_gcd (hn : 0 < n) (hpq : IsCoprime p q) (hb : b n p q=0) :
    (a n p q).natAbs = Int.gcd (j p q) 2 := by
  have hm := a_mod_four n p q
  rw [Int.gcd_comm,Int.gcd_def,Nat.gcd_rec]
  change (a n p q).natAbs = Nat.gcd ((j p q).natAbs % 2) 2
  rcases a_values hn hpq hb with e|e|e|e
  · rw [e,show (j p q).natAbs % 2 = 1 by omega]
    decide
  · rw [e,show (j p q).natAbs % 2 = 1 by omega]
    decide
  · rw [e,show (j p q).natAbs % 2 = 0 by omega]
    decide
  · rw [e,show (j p q).natAbs % 2 = 0 by omega]
    decide

theorem parameters_unique {e : ℕ} {t : ℤ} (hv : ν=1 ∨ ν=2) (ht : t=1 ∨ t=2)
    (hp : numer d ν = numer e t) (hq : denom d ν = denom e t) :
    ν=t ∧ d=e := by
  have hj := (realization d hv).2.2.1
  rw [hp,hq,(realization e ht).2.2.1] at hj
  have hd := (term_odd d).1
  have he := (term_odd e).1
  have vv : ν=t := by
    rcases hv with rfl|rfl <;> rcases ht with rfl|rfl <;> omega
  subst t
  exact ⟨rfl,index_unique.injective
    (mul_left_cancel₀ (show ν ≠ 0 by omega) hj.symm)⟩

end ExactResults.DriftFamilies
