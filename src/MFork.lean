import MElem

/-!
# An unbounded image gives a candidate (fork)

`a` is a fixed ordinal, `ν = nextLim a`.  If the images `app t x` of the ordinal `x` under the maps
`t` of `DCls C a y t` (`x ∈ y`) are unbounded, then two such maps have the same restriction to
`Vof ν` but send `x` to different places (there is only a set of possible restrictions), and the
two maps form a candidate.
-/
set_option autoImplicit false
namespace Bk
noncomputable section
variable {V : Type} [ZF V]

namespace MFork

variable {C : V → V → Prop} {a x y t y₁ t₁ y₂ t₂ : V}

/-- The image of an ordinal below `y` is an ordinal. -/
theorem ord_app (hC : GoodClass C) (h : DCls C a y t) (hx : x ∈ y) : Ord (app t x) :=
  h.1.mem (DCls.lt hC h hx)

/-- Step 1: an ordinal with unbounded images lies above `ν`. -/
theorem nu_mem (hC : GoodClass C) (ha : Ord a) (hx : Ord x) (h : ¬ BddIm C a x) :
    nextLim a ∈ x := by
  have hν : Ord (nextLim a) := (isLimit_nextLim ha).ord
  rcases Ord.mem_or_subset hν hx with h1 | h1
  · exact h1
  · exfalso
    apply h
    refine ⟨succ (nextLim a), hν.succ, ?_⟩
    intro y t hxy hD
    exact (Ord.mem_succ_iff (ord_app hC hD hxy) hν).mpr (DCls.le_nu hC hD hx h1)

/-- Steps 2 and 3: two maps with the same restriction to `Vof ν` which differ at `x`. -/
theorem fork (hC : GoodClass C) (h : ¬ BddIm C a x) :
    ∃ y₁ t₁ y₂ t₂ : V, x ∈ y₁ ∧ x ∈ y₂ ∧ DCls C a y₁ t₁ ∧ DCls C a y₂ t₂ ∧
      restr t₁ (Vof (nextLim a)) = restr t₂ (Vof (nextLim a)) ∧ app t₁ x ≠ app t₂ x := by
  apply Classical.byContradiction
  intro hn
  have huniq : ∀ y₁ t₁ y₂ t₂ : V, x ∈ y₁ → x ∈ y₂ → DCls C a y₁ t₁ → DCls C a y₂ t₂ →
      restr t₁ (Vof (nextLim a)) = restr t₂ (Vof (nextLim a)) → app t₁ x = app t₂ x := by
    intro y₁ t₁ y₂ t₂ h1 h2 h3 h4 h5
    apply Classical.byContradiction
    intro h6
    exact hn ⟨y₁, t₁, y₂, t₂, h1, h2, h3, h4, h5, h6⟩
  apply h
  have hdf : D₂ C := hC.df
  have dF : T₁ (fun r : V => desc (fun v : V => ∃ y t : V, x ∈ y ∧ DCls C a y t ∧
      restr t (Vof (nextLim a)) = r ∧ v = app t x)) := by definable
  have hF : ∀ y t : V, x ∈ y → DCls C a y t →
      desc (fun v : V => ∃ y' t' : V, x ∈ y' ∧ DCls C a y' t' ∧
        restr t' (Vof (nextLim a)) = restr t (Vof (nextLim a)) ∧ v = app t' x) = app t x := by
    intro y t hxy hD
    refine desc_eq ⟨y, t, hxy, hD, rfl, rfl⟩ ?_
    rintro v ⟨y', t', hxy', hD', hr, rfl⟩
    exact huniq y' t' y t hxy' hxy hD' hD hr
  have dO : D₁ (fun u : V => Ord u) := by definable
  have hS : ∀ y t : V, x ∈ y → DCls C a y t →
      app t x ∈ sep (repl (funcs (Vof (nextLim a)) (Vof (nextLim a)))
        (fun r : V => desc (fun v : V => ∃ y t : V, x ∈ y ∧ DCls C a y t ∧
          restr t (Vof (nextLim a)) = r ∧ v = app t x))) (fun u : V => Ord u) := by
    intro y t hxy hD
    refine (mem_sep dO).mpr ⟨(mem_repl dF).mpr ⟨restr t (Vof (nextLim a)), ?_, ?_⟩,
      ord_app hC hD hxy⟩
    · exact mem_funcs.mpr (isFun_restr (fun z hz => DCls.maps_Vof_nu hC hD hz))
    · exact (hF y t hxy hD).symm
  have hSo : ∀ u : V, u ∈ sep (repl (funcs (Vof (nextLim a)) (Vof (nextLim a)))
        (fun r : V => desc (fun v : V => ∃ y t : V, x ∈ y ∧ DCls C a y t ∧
          restr t (Vof (nextLim a)) = r ∧ v = app t x))) (fun u : V => Ord u) → Ord u :=
    fun u hu => ((mem_sep dO).mp hu).2
  have hU := ord_un_of_ord_members hSo
  refine ⟨succ (un _), hU.succ, ?_⟩
  intro y t hxy hD
  exact (Ord.mem_succ_iff (ord_app hC hD hxy) hU).mpr (subset_un_of_mem (hS y t hxy hD))

/-- Step 4: the two maps form a candidate. -/
theorem cand (hC : GoodClass C) (hx : Ord x) (hν : nextLim a ∈ x) (h1 : x ∈ y₁) (h2 : x ∈ y₂)
    (hD1 : DCls C a y₁ t₁) (hD2 : DCls C a y₂ t₂)
    (hr : restr t₁ (Vof (nextLim a)) = restr t₂ (Vof (nextLim a)))
    (hlt : app t₁ x ∈ app t₂ x) : Cand C a t₁ (G y₁) t₂ (G y₂) x := by
  have i1 := DCls.lt hC hD1 h1
  have i2 := DCls.lt hC hD2 h2
  obtain ⟨oy1, _, c1, fa1, _, cr1⟩ := hD1
  obtain ⟨oy2, _, c2, fa2, _, cr2⟩ := hD2
  refine ⟨c1, c2, fa1, fa2, cr1, cr2, ?_, hx, hν, ?_, ?_, hlt, ?_, ?_⟩
  · intro z hz
    rw [← app_restr (j := t₁) hz, hr, app_restr hz]
  · exact (G_ord oy1).mem_trans (self_mem_G oy1) h1
  · exact (G_ord oy2).mem_trans (self_mem_G oy2) h2
  · exact G_mono (oy1.mem i1) oy1 (oy1.mem_subset i1)
  · exact G_mono (oy2.mem i2) oy2 (oy2.mem_subset i2)

end MFork

/-- If the images of the ordinal `x` under the class maps are unbounded, there is a candidate. -/
theorem cand_of_unbdd {C : V → V → Prop} {a x : V} (hC : GoodClass C) (ha : Ord a) (hx : Ord x)
    (h : ¬ BddIm C a x) : ∃ d σ e τ x' : V, Cand C a d σ e τ x' := by
  have hν := MFork.nu_mem hC ha hx h
  obtain ⟨y₁, t₁, y₂, t₂, h1, h2, hD1, hD2, hr, hne⟩ := MFork.fork hC h
  have o1 : Ord (app t₁ x) := MFork.ord_app hC hD1 h1
  have o2 : Ord (app t₂ x) := MFork.ord_app hC hD2 h2
  rcases Ord.trichotomy o1 o2 with hlt | heq | hgt
  · exact ⟨t₁, G y₁, t₂, G y₂, x, MFork.cand hC hx hν h1 h2 hD1 hD2 hr hlt⟩
  · exact absurd heq hne
  · exact ⟨t₂, G y₂, t₁, G y₁, x, MFork.cand hC hx hν h2 h1 hD2 hD1 hr.symm hgt⟩

end
end Bk
