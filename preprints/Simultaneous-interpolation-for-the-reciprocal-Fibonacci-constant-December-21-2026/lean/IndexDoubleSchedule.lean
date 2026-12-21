module

public import IndexStride

@[expose] public section

noncomputable section
namespace FibFrame
namespace IndexPath

/-- The alternate path for a simultaneous double zero at the second
crossing. The initial and final fixed-L height moves avoid the single
vanishing slope-seven normalization factor. -/
def doubleCrossingRoute (m r D J H : ℕ) (hm : 2 ∣ m)
    (hD : 1 ≤ D ∧ D ≤ 2*r) (hJ : 2 ≤ J ∧ J ≤ 16*r+1) (hH : H ≤ r)
    (hmr : 14*r+2 ≤ m) :
    IndexPath ⟨6*m,m/2,m⟩ ⟨6*(m+2*r),(m+2*r)/2,m+2*r⟩ := by
  let a := 6*m
  let h := m/2
  let t₀ := m-2*H
  let t₁ := t₀-(6*D-1)
  let t₂ := t₁+(J-2)
  let t₃ := t₂+(16*r+1-J)
  let t₄ := t₃-2*(r-H)
  let t₅ := t₄-(12*r-6*D)
  let A₁ := a+(6*D-1)
  let A₂ := a+6*D
  let A₃ := a+12*r
  have ha : 2 ∣ a := by dsimp [a]; omega
  have ha₂ : 2 ∣ A₂ := by dsimp [A₂,a]; omega
  let P₀ : IndexPath ⟨a,h,m⟩ ⟨a,h+H,t₀⟩ :=
    reindex (by rw [show t₀+2*H=m by dsimp [t₀]; omega]) rfl
      (manyFixedLH a h t₀ ha H)
  let P₁ : IndexPath ⟨a,h+H,t₀⟩ ⟨A₁,h+H,t₁⟩ :=
    reindex (by rw [show t₁+(6*D-1)=t₀ by dsimp [t₁,t₀]; omega]) rfl
      (manyFixedLA a (h+H) t₁ (6*D-1))
  let P₂ : IndexPath ⟨A₁,h+H,t₁⟩ ⟨A₁,h+H,t₂⟩ := manyT A₁ (h+H) t₁ (J-2)
  let P₃ : IndexPath ⟨A₁,h+H,t₂⟩ ⟨A₂,h+H,t₂⟩ :=
    reindex rfl (by rw [show A₁+1=A₂ by dsimp [A₁,A₂]; omega]) (stepA A₁ (h+H) t₂)
  let P₄ : IndexPath ⟨A₂,h+H,t₂⟩ ⟨A₂,h+H,t₃⟩ := manyT A₂ (h+H) t₂ (16*r+1-J)
  let P₅ : IndexPath ⟨A₂,h+H,t₃⟩ ⟨A₂,h+r,t₄⟩ :=
    reindex (by rw [show t₄+2*(r-H)=t₃ by dsimp [t₄,t₃,t₂,t₁,t₀]; omega])
      (by rw [show h+H+(r-H)=h+r by omega]) (manyFixedLH A₂ (h+H) t₄ ha₂ (r-H))
  let P₆ : IndexPath ⟨A₂,h+r,t₄⟩ ⟨A₃,h+r,t₅⟩ :=
    reindex (by rw [show t₅+(12*r-6*D)=t₄ by dsimp [t₅,t₄,t₃,t₂,t₁,t₀]; omega])
      (by rw [show A₂+(12*r-6*D)=A₃ by dsimp [A₂,A₃]; omega])
      (manyFixedLA A₂ (h+r) t₅ (12*r-6*D))
  exact reindex rfl (by
    rw [show A₃=6*(m+2*r) by dsimp [A₃,a]; omega,
      show h+r=(m+2*r)/2 by dsimp [h]; omega,
      show t₅=m+2*r by dsimp [t₅,t₄,t₃,t₂,t₁,t₀]; omega])
    (P₀.trans (P₁.trans (P₂.trans (P₃.trans (P₄.trans (P₅.trans P₆))))))

theorem strideMany_doubleRoute (m r D J H : ℕ) (hm : 2 ∣ m)
    (hD : 1 ≤ D ∧ D ≤ 2*r) (hJ : 2 ≤ J ∧ J ≤ 16*r+1) (hH : H ≤ r)
    (hmr : 14*r+2 ≤ m) :
    (strideMany m hm r).edge.scale (strideMany m hm r).den =
      (doubleCrossingRoute m r D J H hm hD hJ hH hmr).edge.scale
        (doubleCrossingRoute m r D J H hm hD hJ hH hmr).den :=
  indexPath_equal _ _

end IndexPath
end FibFrame
