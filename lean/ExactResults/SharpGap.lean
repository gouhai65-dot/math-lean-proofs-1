module

public import ExactResults.GapProfiles

/-!
# Exact minimum for two three-term sums at an even power

The constraint is on the second weight relative to the first. We minimize
over the full closed right semicircle for the second multiplier. The
minimum includes all zero-weight faces of the simplex. The classification
of equality applies at and above the sharp transition.
-/

@[expose] public section

namespace ExactResults.SharpGap

open Real ComplexConjugate PhaseResidues RotationFrame Balance PhaseChoice GapProfiles

variable {N : ℕ} {R g a b d : ℝ} {z v s : ℂ}

noncomputable def minimum (n : ℕ) (r : ℝ) :=
  if r ≤ cutoff n then 0 else gap n r

lemma at_threshold (n : ℕ) : gap n (cutoff n) = 0 := by
  simp [gap,excess_zero]

lemma upper_formula (hr : cutoff N ≤ R) : minimum N R = gap N R := by
  unfold minimum
  split
  next h => rw [le_antisymm h hr, at_threshold]
  next => rfl

/-- Exact equality cases above and at the cutoff. The second signed
choice is available only for powers divisible by four at the cutoff. -/
theorem equality_iff (hN : Even N) (hn : 0 < N) (hr : cutoff N ≤ R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hnorm : a+b+d = 1) (hab : R*a ≤ b)
    (hz : ‖z‖ = 1) (hv : ‖v‖ = 1) (hc : ‖s‖ = 1) (hs : 0 ≤ s.re) :
    score N a b d z v s = minimum N R ↔
      0 < a ∧ b = R*a ∧ ∃ g, Choice N R g ∧ d = ratioD N R g * a ∧
        (Pattern N g z v s ∨ Pattern N g (conj z) (conj v) (conj s)) := by
  rw [upper_formula hr]
  constructor
  · intro he
    obtain ⟨hw,ha',g,hg,hp⟩ := equality_phases hN hn hr ha hb hd hnorm hab hz hv hc hs he
    subst b
    exact ⟨ha',rfl,g,hg,(optimal_ratio hN hn hr hg hp hnorm).mp he,hp⟩
  · rintro ⟨_,hw,g,hg,hd',hp⟩
    subst b
    exact (optimal_ratio hN hn hr hg hp hnorm).mpr hd'

theorem witness (hN : Even N) (hn : 0 < N) (hr : cutoff N ≤ R) (hg : Choice N R g) :
    ∃ (a d : ℝ) (z v : ℂ),
      0 < a ∧ 0 < R*a ∧ 0 < d ∧ a+R*a+d = 1 ∧ d = ratioD N R g * a ∧
      ‖z‖ = 1 ∧ ‖v‖ = 1 ∧ Pattern N g z v Complex.I ∧
      score N a (R*a) d z v Complex.I = gap N R := by
  let a₀ := 1 / (1+R+ratioD N R g)
  let d₀ := ratioD N R g * a₀
  let z₀ := Complex.I * cis (θ N-g)
  let v₀ := -z₀ * cis (-θ N)
  have hr' : 0 < R := by linarith [two_le_cutoff hN hn]
  have hd := ratioD_pos hN hn hr g
  have ha : 0 < a₀ := by unfold a₀; positivity
  have he : a₀+R*a₀+d₀ = 1 := by
    have hh : 0 < 1 + R + ratioD N R g := by positivity
    unfold d₀ a₀
    field_simp
  have hz : ‖z₀‖ = 1 := by simp [z₀, cis_norm]
  have hv : ‖v₀‖ = 1 := by simp [v₀, hz, cis_norm]
  have hp : Pattern N g z₀ v₀ Complex.I := ⟨rfl,rfl,rfl⟩
  refine ⟨a₀,d₀,z₀,v₀,ha,mul_pos hr' ha,mul_pos hd ha,he,rfl,hz,hv,hp,?_⟩
  exact (optimal_ratio hN hn hr hg (Or.inl hp) he).mpr rfl

/-- Full minimization over all real weights in the indicated closed
simplex and three unit complex numbers with the given half-plane condition. -/
theorem exact_minimum (hN : Even N) (hn : 0 < N) (r : ℝ) :
    IsLeast {u : ℝ | ∃ (a b d : ℝ) (z v s : ℂ),
      0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ d ∧ a+b+d = 1 ∧ r*a ≤ b ∧
      ‖z‖ = 1 ∧ ‖v‖ = 1 ∧ ‖s‖ = 1 ∧ 0 ≤ s.re ∧
      u = max ‖(a : ℂ) + (b : ℂ)*z + (d : ℂ)*v‖
        ‖s*((a : ℂ) + (b : ℂ)*z^N) + (d : ℂ)*v^N‖} (minimum N r) := by
  constructor
  · rcases le_total (cutoff N) r with hr | hr
    · obtain ⟨t,u,w,y,ha,hb,hd,he,_,hz,hv,_,h⟩ := witness hN hn hr (g := γ N) (Or.inl rfl)
      exact ⟨t,r*t,u,w,y,Complex.I,ha.le,hb.le,hd.le,he,le_rfl,hz,hv,
        Complex.norm_I,by simp,(upper_formula hr).trans h.symm⟩
    · obtain ⟨t,u,w,y,ha,hb,hd,he,_,hz,hv,_,h⟩ :=
        witness hN hn (R := cutoff N) le_rfl (g := γ N) (Or.inl rfl)
      rw [at_threshold] at h
      exact ⟨t,cutoff N*t,u,w,y,Complex.I,ha.le,hb.le,hd.le,he,
        mul_le_mul_of_nonneg_right hr ha.le,hz,hv,Complex.norm_I,by simp,
        (show minimum N r = 0 by simp [minimum,hr]).trans h.symm⟩
  · rintro _ ⟨a,b,d,z,v,s,ha,hb,hd,he,hw,hz,hv,hc,hs,rfl⟩
    rcases le_total (cutoff N) r with hr | hr
    · rw [upper_formula hr]
      exact (optimal_bound hN hn hr ha hb hd he hw hz hv hc hs).1
    · rw [show minimum N r = 0 by simp [minimum,hr]]
      exact score_nonneg N a b d z v s

end ExactResults.SharpGap
