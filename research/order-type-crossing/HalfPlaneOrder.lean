import CrossingSoundness

namespace UniversalSets

theorem orient_cyclic (a b c : Pt45) : orient a b c = orient b c a := by
  unfold orient
  ring

theorem orient_swap_rays (p x y : Pt45) : orient p y x = -orient p x y := by
  unfold orient
  ring

/-- On one open side of a line through the pivot, positive orientation orders
the rays transitively. The determinant identity avoids choosing angles. -/
theorem orient_trans_on_side {p q x y z : Pt45}
    (sideX : 0 < orient p q x) (sideY : 0 < orient p q y) (sideZ : 0 < orient p q z)
    (xy : 0 < orient p x y) (yz : 0 < orient p y z) : 0 < orient p x z := by
  have identity : orient p x z * orient p q y =
      orient p x y * orient p q z + orient p y z * orient p q x := by
    unfold orient
    ring
  exact (mul_pos_iff_of_pos_right sideY).mp
    (identity.symm ▸ add_pos (mul_pos xy sideZ) (mul_pos yz sideX))

noncomputable def predecessorRays (p v : Pt45) (points : Finset Pt45) : Finset Pt45 := by
  classical
  exact points.filter fun u => 0 < orient p u v

/-- A positive turn from one ray to another yields a strictly larger count
because the first ray itself is an additional predecessor of the second. -/
theorem predecessorRays_card_lt {points : Finset Pt45} {p q x y : Pt45}
    (oneSide : ∀ u ∈ points, 0 < orient p q u)
    (hx : x ∈ points) (hy : y ∈ points) (xy : 0 < orient p x y) :
    (predecessorRays p x points).card < (predecessorRays p y points).card := by
  classical
  have smaller : predecessorRays p x points ⊆ predecessorRays p y points := by
    intro u hu
    obtain ⟨member, ux⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨member, orient_trans_on_side (oneSide u member)
      (oneSide x hx) (oneSide y hy) ux xy⟩
  have differs : predecessorRays p x points ≠ predecessorRays p y points := by
    intro equal
    have incoming : x ∈ predecessorRays p y points := Finset.mem_filter.mpr ⟨hx,xy⟩
    rw [← equal] at incoming
    have self := (Finset.mem_filter.mp incoming).2
    have zero : orient p x x = 0 := by
      unfold orient
      ring
    exact (lt_irrefl (0 : ℝ)) (zero ▸ self)
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨smaller,differs⟩)

/-- On one side of the supporting line, the two predecessor counts recover
the orientation of any noncollinear pair in the set. -/
theorem orient_pos_iff_predecessors_lt {points : Finset Pt45} {p q x y : Pt45}
    (oneSide : ∀ u ∈ points, 0 < orient p q u)
    (hx : x ∈ points) (hy : y ∈ points) (nonzero : orient p x y ≠ 0) :
    0 < orient p x y ↔
      (predecessorRays p x points).card < (predecessorRays p y points).card := by
  constructor
  · exact predecessorRays_card_lt oneSide hx hy
  · intro ranked
    rcases lt_or_gt_of_ne nonzero with negative | positive
    · have reverse : 0 < orient p y x := by
        rw [orient_swap_rays]
        exact neg_pos.mpr negative
      exact False.elim ((not_lt_of_ge (predecessorRays_card_lt oneSide hy hx reverse).le) ranked)
    · exact positive

/-- A positive turn from the earlier anchor through the pivot places every
later point on the same side of a line through the pivot. -/
theorem orient_pos_iff_predecessors_lt_of_anchor {points : Finset Pt45} {o p x y : Pt45}
    (positiveFromAnchor : ∀ u ∈ points, 0 < orient o p u)
    (hx : x ∈ points) (hy : y ∈ points) (nonzero : orient p x y ≠ 0) :
    0 < orient p x y ↔
      (predecessorRays p x points).card < (predecessorRays p y points).card := by
  apply orient_pos_iff_predecessors_lt (q := p + (p - o)) _ hx hy nonzero
  intro u hu
  have same : orient p (p + (p - o)) u = orient o p u := by
    simp only [orient, PiLp.add_apply, PiLp.sub_apply]
    ring
  rw [same]
  exact positiveFromAnchor u hu

end UniversalSets

#print axioms UniversalSets.orient_trans_on_side
#print axioms UniversalSets.orient_pos_iff_predecessors_lt
#print axioms UniversalSets.orient_pos_iff_predecessors_lt_of_anchor
