import Ground.Hexagon
import Ground.Plane

/-! Propagation along a basal plane. No compatibility between the rotations
chosen by the star classification is assumed. -/
noncomputable section
open scoped Classical
namespace Ground
set_option linter.all false
set_option maxHeartbeats 800000

variable {X : Set E} {x u v : E}

lemma Marked.reverse (m : Marked X x u) (hx : x ∈ X) :
    Marked X (x+u) (-u) := by
  obtain ⟨hu,a,ha,b,hb,da,db,d⟩ := m
  have shift (w : E) (hw : w ∈ Contacts X x) (e : ‖w-u‖ = 1) :
      w-u ∈ Contacts X (x+u) := ⟨by rw [add_assoc,add_sub_cancel]; exact hw.1,e⟩
  refine ⟨⟨by simpa,by rw [norm_neg,hu.2]⟩,_,shift a ha da,_,shift b hb db,?_⟩
  simpa using And.intro ha.2 (And.intro hb.2 d)

lemma Marked.rules (m : Marked X x u) (c : Classified X) (hx : x ∈ X) :
    Marked X x (-u) ∧
    ∀ v ∈ Contacts X x, u-v ∈ Contacts X x → Marked X x v := by
  obtain ⟨Q,h|h⟩ := c x hx
  · exact (Hexagon.no_cubic h m).elim
  · exact Hexagon.closed h m

/-- Three marked directions suffice since reversing each one gives the
other half of the hexagon. -/
private def Frame6 (X : Set E) (x u v : E) :=
  x ∈ X ∧ Marked X x u ∧ Marked X x v ∧ Marked X x (u-v)

private lemma Frame6.swap (f : Frame6 X x u v) (c : Classified X) :
    Frame6 X x v u := by
  obtain ⟨hx,a,b,d⟩ := f
  exact ⟨hx,b,a,by simpa using (d.rules c hx).1⟩

private lemma Frame6.neg (f : Frame6 X x u v) (c : Classified X) :
    Frame6 X x (-u) (-v) := by
  obtain ⟨hx,a,b,d⟩ := f
  exact ⟨hx,(a.rules c hx).1,(b.rules c hx).1,
    by rw [neg_sub_neg]; simpa using (d.rules c hx).1⟩

/-- At x+u the incoming edge -u splits as (-v)+(v-u). Both summands
are contacts by the old frame, hence both are marked by the local rule. -/
private lemma Frame6.step (f : Frame6 X x u v) (c : Classified X) :
    Frame6 X (x+u) u v := by
  obtain ⟨hx,a,b,d⟩ := f
  have hy := a.1.1
  obtain ⟨forward,split⟩ := (a.reverse hx).rules c hy
  have j : -v ∈ Contacts X (x+u) :=
    ⟨by rw [add_assoc,← sub_eq_add_neg]; exact d.1.1,by rw [norm_neg,b.1.2]⟩
  have k : v-u ∈ Contacts X (x+u) :=
    ⟨by rw [add_assoc,add_sub_cancel]; exact b.1.1,by rw [norm_sub_rev,d.1.2]⟩
  have j' := split _ j (by rw [neg_sub_neg]; exact k)
  have k' := split _ k (by rw [show -u-(v-u) = -v by abel]; exact j)
  exact ⟨hy,by simpa using forward,by simpa using (j'.rules c hy).1,
    by simpa using (k'.rules c hy).1⟩

private lemma Frame6.move (f : Frame6 X x u v) (c : Classified X) :
    Frame6 X (x+u) u v ∧ Frame6 X (x-u) u v := by
  exact ⟨f.step c,by simpa [sub_eq_add_neg] using (((f.neg c).step c).neg c)⟩

private lemma sheet_iff (x : E) (Q : Rotation) : Sheet ⟨x,Q⟩ X ↔
    ∀ i j : ℤ, x + Q (site (i,j,0)) ∈ X := by
  simp [Sheet,Chart.pt,site]

lemma hcp_sheet (c : Classified X) (hx : x ∈ X) {Q : Rotation}
    (h : Contacts X x = Q '' HCPStar) : Sheet ⟨x,Q⟩ X := by
  let u := Q (site (1,0,0))
  let v := Q (site (0,1,0))
  let f (i j : ℤ) := x + Q (site (i,j,0))
  have start : Frame6 X (f 0 0) u v := by
    have e : f 0 0 = x := by simp [f,site]
    rw [e]
    refine ⟨hx,(Hexagon.marked h).mpr ⟨(3,0,0),by decide,?_⟩,
      (Hexagon.marked h).mpr ⟨(0,3,0),by decide,?_⟩,
      (Hexagon.marked h).mpr ⟨(3,-3,0),by decide,?_⟩⟩
    · norm_num [u,site,Hexagon.point]
    · norm_num [v,site,Hexagon.point]
    · unfold u v
      rw [← map_sub]
      norm_num [site,vec_sub,Hexagon.point]
  have move (i j : ℤ) (g : Frame6 X (f i j) u v) :
      Frame6 X (f (i+1) j) u v ∧ Frame6 X (f (i-1) j) u v ∧
      Frame6 X (f i (j+1)) u v ∧ Frame6 X (f i (j-1)) u v := by
    have a := g.move c
    have b := (g.swap c).move c
    have both := And.intro a.1 (And.intro a.2 (And.intro (b.1.swap c) (b.2.swap c)))
    simpa [f,u,v,site,add_assoc,add_sub_assoc,← map_add,← map_sub,vec_add,vec_sub] using both
  rw [sheet_iff]
  intro i j
  suffices Frame6 X (f i j) u v from this.1
  induction i using Int.induction_on generalizing j with
  | succ i ih => exact (move _ _ (ih j)).1
  | pred i ih => exact (move _ _ (ih j)).2.1
  | zero =>
    induction j using Int.induction_on with
    | succ j ih => exact (move _ _ ih).2.2.1
    | pred j ih => exact (move _ _ ih).2.2.2
    | zero => exact start

lemma first_sheet (H : L12) (B : Stars) (p : Packing X) (t : Twelve X)
    (ne : X.Nonempty) : ∃ c : Chart, Sheet c X := by
  have cl := classified H B p t
  by_cases hc : Cubic X
  · obtain ⟨z,hz⟩ := ne
    obtain ⟨x,Q,e⟩ := rigid H p t hc hz
    refine ⟨⟨x,Q⟩,(sheet_iff x Q).mpr ?_⟩
    intro i j
    rw [e]
    exact ⟨_,⟨(i,j,0),rfl⟩,rfl⟩
  · unfold Cubic at hc
    push Not at hc
    obtain ⟨x,hx,hn⟩ := hc
    obtain ⟨Q,h⟩ := cl x hx
    exact ⟨⟨x,Q⟩,hcp_sheet cl hx (h.resolve_left (hn Q))⟩

end Ground
