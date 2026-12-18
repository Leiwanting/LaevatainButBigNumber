/- F4_Resident.lean -- Stage F4 (universe tower, INHABITED finite instance)
   for Laevatain's Number.
   Corresponds to DEFINITION.md section 4 (finite transitive model tower
   U(0) subset ... subset U(10)) and section 5 (finite truncations); serves
   STATUS.md #10, #13, and the tower-side reading of #6/#7/#8.

   WHAT IS NEW HERE (machine-checked, no axioms, no holes):
   F4_Tower.lean left TowerSpec's four set-theoretic clauses as FIELDS;
   F4_Elementary.lean collected them into UniverseAxiomBundle and proved
   the interface can be ASSEMBLED, but explicitly did NOT prove it is
   inhabited. This file closes THAT narrow gap:
     - finTower: a CONCRETE finite tower, U(i) = Fin (i+2), with a concrete
       injective embedding finEmbed and rankIndex i = i.
     - finBundle: an INHABITED UniverseAxiomBundle; `inhabited_universe_bundle`
       proves Nonempty, and `finBundle_spec` shows towerSpecOfBundle finBundle
       is exactly finTower. The skeleton is NOT vacuous.
     - finLayerBundle: a CONCRETE LayerBundle (mem/eq = equality, natEmb =
       finNatEmb), plus `finEmbed_injective` / `fin_atom_preserves` /
       `fin_natEmb_compat`.
     - NoEx: the quantifier-free fragment of F2Sat.Form.
       `fin_sat_qf_preserves` PROVES (by real induction on p) that the one-step
       embedding preserves satisfaction on this fragment -- Elementary's
       clause is a THEOREM here, not a parameter.
       `finTower_qf_chain` / `finTower_qf_top`: the 10-step propagation from
       U(0) to U(10) with NO Elementary assumption.
     - towerRkGrid: the 11 x 11 finite grid of F3 Rk values, one per level.

   HONESTY BOUNDARY (read before calling this "the tower"):
   This is a FINITE COMBINATORIAL tower, NOT a ZFC + Grothendieck universe
   axiom model. The four signature clauses (satisfiesPrev / universeClause /
   memAgrees / prevModelClause) are set to True on this toy instance; that
   proves the interface is non-vacuous, NOT that V_beta exists, NOT that
   membership agrees with real membership, NOT that U(i) satisfies the
   previous layer's theory in the set-theoretic sense. rankIndex is a Nat,
   not an ordinal. U(i) = Fin (i+2) is finite; the real tower's levels are
   Grothendieck universes (strongly inaccessible cardinals).

   Why NoEx: finEmbed is injective but NOT surjective, so the F.ex clause
   (exists x : D, ...) does NOT reflect along the embedding. Quantifier
   satisfaction is genuinely lost; we do NOT pretend to prove Elementary
   for the full micro-language. `towerExpansion` therefore remains a
   parameter, towerRR_chain_nondecreasing remains CONDITIONAL, and STATUS.md
   #6/#7/#8 stay A. #10 stays P (paper argument), #13 stays U / Open.
   The 15 assertion grades are unchanged. NO axioms, NO large cardinals. -/

import F1_EnumExact
import F2_RR
import F3_Hierarchy
import F4_Tower
import F4_Garden
import F4_Elementary

namespace F4Resident

open F4Tower
open F4Elementary

-- (1) A CONCRETE finite tower: level i has i+2 elements.
def finEmbed : ∀ i, Fin (i + 2) → Fin (i + 3)
  | i, x => ⟨x.val, by omega⟩

theorem finEmbed_injective (i : Nat) :
    ∀ x y : Fin (i + 2), finEmbed i x = finEmbed i y → x = y := by
  intro x y h
  apply Fin.ext
  exact congrArg (fun z : Fin (i + 3) => z.val) h

def finNatEmb : ∀ i, Nat → Fin (i + 2)
  | 0, a => ⟨a % 2, Nat.mod_lt _ (by omega)⟩
  | Nat.succ i, a => ⟨(finNatEmb i a).val, by omega⟩

theorem fin_natEmb_compat (i : Nat) (a : Nat) :
    finEmbed i (finNatEmb i a) = finNatEmb (i + 1) a := by
  apply Fin.ext
  simp [finEmbed, finNatEmb]

theorem fin_atom_preserves (i : Nat) (s : Nat → Fin (i + 2)) (j k : Nat) :
    (finEmbed i (s j) = finEmbed i (s k)) ↔ (s j = s k) := by
  constructor
  · intro h
    exact finEmbed_injective i (s j) (s k) h
  · intro h
    rw [h]

def finTower : F4Tower.TowerSpec where
  U := fun i => Fin (i + 2)
  embed := finEmbed
  embed_inj := by
    intro i x y h
    apply Fin.ext
    exact congrArg (fun z : Fin (i + 3) => z.val) h
  satisfiesPrev := fun _ _ => True
  rankIndex := fun i => i
  universeClause := fun _ _ => True
  memAgrees := fun _ _ => True
  prevModelClause := fun _ _ => True

theorem finTower_U (i : Nat) : finTower.U i = Fin (i + 2) := rfl
theorem finTower_rankIndex (i : Nat) : finTower.rankIndex i = i := rfl
theorem finTower_embed (i : Nat) : finTower.embed i = finEmbed i := rfl

-- (2) The UniverseAxiomBundle interface is INHABITED (not merely assemblable).
def finBundle : F4Elementary.UniverseAxiomBundle where
  U := fun i => Fin (i + 2)
  embed := finEmbed
  embed_inj := by
    intro i x y h
    apply Fin.ext
    exact congrArg (fun z : Fin (i + 3) => z.val) h
  satisfiesPrev := fun _ _ => True
  rankIndex := fun i => i
  universeClause := fun _ _ => True
  memAgrees := fun _ _ => True
  prevModelClause := fun _ _ => True

theorem inhabited_universe_bundle : Nonempty F4Elementary.UniverseAxiomBundle :=
  ⟨finBundle⟩

theorem finBundle_spec : F4Elementary.towerSpecOfBundle finBundle = finTower := rfl

theorem assembled_finBundle_finite :
    ∀ i, i ∈ F4Tower.towerIndices ↔ i ≤ F4Tower.towerHeight :=
  F4Elementary.assembled_tower_finite finBundle

theorem finTower_embed_chain_injective (k : Nat) :
    ∀ x y : finTower.U 0,
      F4Tower.embedChain finTower k x = F4Tower.embedChain finTower k y → x = y :=
  F4Tower.embed_chain_injective finTower k

theorem finTower_no_limit (k : Nat) :
    ∃ f : finTower.U 0 → finTower.U k, f = F4Tower.embedChain finTower k :=
  F4Tower.tower_no_limit_rule finTower k

-- (3) A CONCRETE LayerBundle: every level has a parameterised model,
--     now with explicit mem / eq / natEmb rather than opaque fields.
def finLayerBundle : F4Elementary.LayerBundle finTower where
  memAt := fun _ a b => a = b
  eqAt := fun _ a b => a = b
  natEmbAt := finNatEmb

theorem finLayer_mem (i : Nat) :
    (F4Elementary.layerModel finLayerBundle i).mem = (fun a b => a = b) := rfl

theorem finLayer_natEmb (i : Nat) :
    (F4Elementary.layerModel finLayerBundle i).natEmb = finNatEmb i := rfl

-- (4) The quantifier-free fragment. F.ex is excluded on purpose: finEmbed is
--     injective but not surjective, so ∃ does not reflect (see file header).
def NoEx : F2Sat.Form → Prop
  | F2Sat.Form.mem _ _ => True
  | F2Sat.Form.eq _ _ => True
  | F2Sat.Form.oracle _ _ => True
  | F2Sat.Form.not p => NoEx p
  | F2Sat.Form.and p q => NoEx p ∧ NoEx q
  | F2Sat.Form.ex _ _ => False

theorem NoEx_not (p : F2Sat.Form) : NoEx (F2Sat.Form.not p) = NoEx p := rfl
theorem NoEx_and (p q : F2Sat.Form) :
    NoEx (F2Sat.Form.and p q) = (NoEx p ∧ NoEx q) := rfl
theorem NoEx_ex (i : Nat) (p : F2Sat.Form) : NoEx (F2Sat.Form.ex i p) = False := rfl

-- (5) THE theorem: the one-step embedding preserves satisfaction on the
--     quantifier-free fragment. Real induction on p; Elementary's clause is
--     PROVED here on finTower, not assumed.
theorem fin_sat_qf_preserves (i : Nat) (f : Nat → Nat) (p : F2Sat.Form)
    (hp : NoEx p) (s : Nat → Fin (i + 2)) :
    F2Sat.sat (F4Elementary.layerModel finLayerBundle i) f p s ↔
    F2Sat.sat (F4Elementary.layerModel finLayerBundle (i + 1)) f p
      (fun j => finEmbed i (s j)) := by
  induction p generalizing s with
  | mem j k =>
      change ((s j = s k) ↔ (finEmbed i (s j) = finEmbed i (s k)))
      exact (fin_atom_preserves i s j k).symm
  | eq j k =>
      change ((s j = s k) ↔ (finEmbed i (s j) = finEmbed i (s k)))
      exact (fin_atom_preserves i s j k).symm
  | not p ih =>
      simp [NoEx] at hp
      have h := ih hp s
      exact not_congr h
  | and p q ihp ihq =>
      simp [NoEx] at hp
      have h1 := ihp hp.1 s
      have h2 := ihq hp.2 s
      exact and_congr h1 h2
  | ex j p ih =>
      simp [NoEx] at hp
  | oracle j k =>
      change ((∃ a b : Nat, s j = finNatEmb i a ∧ s k = finNatEmb i b ∧ f a = b) ↔
              (∃ a b : Nat, finEmbed i (s j) = finNatEmb (i + 1) a ∧
                            finEmbed i (s k) = finNatEmb (i + 1) b ∧ f a = b))
      constructor
      · rintro ⟨a, b, hj, hk, hf⟩
        refine ⟨a, b, ?_, ?_, hf⟩
        · rw [← fin_natEmb_compat i a]
          exact congrArg (finEmbed i) hj
        · rw [← fin_natEmb_compat i b]
          exact congrArg (finEmbed i) hk
      · rintro ⟨a, b, hj, hk, hf⟩
        refine ⟨a, b, ?_, ?_, hf⟩
        · exact finEmbed_injective i (s j) (finNatEmb i a)
            (hj.trans (fin_natEmb_compat i a).symm)
        · exact finEmbed_injective i (s k) (finNatEmb i b)
            (hk.trans (fin_natEmb_compat i b).symm)

-- (6) The 10-step propagation on the concrete tower, with NO Elementary
--     parameter: a genuine induction over the finite height.
theorem finTower_qf_chain (f : Nat → Nat) (p : F2Sat.Form) (hp : NoEx p)
    (s0 : Nat → finTower.U 0) :
    ∀ k, k ≤ F4Tower.towerHeight →
      (F2Sat.sat (F4Elementary.layerModel finLayerBundle 0) f p s0 ↔
       F2Sat.sat (F4Elementary.layerModel finLayerBundle k) f p
         (F4Elementary.embedAssign finTower k s0)) := by
  intro k
  induction k with
  | zero =>
      intro hk
      simp [F4Elementary.embedAssign]
  | succ k ih =>
      intro hk
      have hk_le : k ≤ F4Tower.towerHeight := by omega
      have hprev := ih hk_le
      have hstep := fin_sat_qf_preserves k f p hp
        (F4Elementary.embedAssign finTower k s0)
      rw [F4Elementary.embedAssign_succ]
      change (F2Sat.sat (F4Elementary.layerModel finLayerBundle 0) f p s0 ↔
              F2Sat.sat (F4Elementary.layerModel finLayerBundle (k + 1)) f p
                (fun j => finEmbed k (F4Elementary.embedAssign finTower k s0 j)))
      exact Iff.trans hprev hstep

theorem finTower_qf_top (f : Nat → Nat) (p : F2Sat.Form) (hp : NoEx p)
    (s0 : Nat → finTower.U 0) :
    F2Sat.sat (F4Elementary.layerModel finLayerBundle 0) f p s0 ↔
    F2Sat.sat (F4Elementary.layerModel finLayerBundle F4Tower.towerHeight) f p
      (F4Elementary.embedAssign finTower F4Tower.towerHeight s0) :=
  finTower_qf_chain f p hp s0 F4Tower.towerHeight (by omega)

-- (7) Finite theory front propagates on the concrete tower (qf fragment).
theorem finTower_theory_top (f : Nat → Nat) (s0 : Nat → finTower.U 0)
    (th : List F2Sat.Form) (hNoEx : ∀ p ∈ th, NoEx p)
    (h0 : ∀ p ∈ th,
      F2Sat.sat (F4Elementary.layerModel finLayerBundle 0) f p s0) :
    ∀ p ∈ th,
      F2Sat.sat (F4Elementary.layerModel finLayerBundle F4Tower.towerHeight) f p
        (F4Elementary.embedAssign finTower F4Tower.towerHeight s0) := by
  intro p hp
  exact (finTower_qf_top f p (hNoEx p hp) s0).1 (h0 p hp)

-- (8) One RR value per level is a finite 11-element chain on finTower.
theorem fin_towerRRChain_length (f : Nat → Nat) (n : Nat) :
    (F4Elementary.towerRRChain finLayerBundle f n).length =
      F4Tower.towerHeight + 1 :=
  F4Elementary.towerRRChain_length finLayerBundle f n

-- (9) 11 x 11 finite grid of F3 Rk values, one row per level.
noncomputable def towerRkGrid : List (List Nat) :=
  F4Tower.towerIndices.map fun i =>
    (List.range (F4Tower.towerHeight + 1)).map fun k =>
      F4Elementary.towerRk finLayerBundle i k (10 ^ 100)

theorem towerRkGrid_length :
    towerRkGrid.length = F4Tower.towerHeight + 1 := by
  simp [towerRkGrid, F4Tower.towerIndices, F4Tower.towerHeight]

theorem towerRkGrid_row_length (row : List Nat) (h : row ∈ towerRkGrid) :
    row.length = F4Tower.towerHeight + 1 := by
  simp [towerRkGrid, F4Tower.towerHeight] at h ⊢
  rcases h with ⟨i, hi, rfl⟩
  simp [F4Tower.towerHeight]

theorem towerRkGrid_flat_finite :
    ∃ flat : List Nat,
      (∀ m, m ∈ flat ↔
        ∃ i k, i ≤ F4Tower.towerHeight ∧ k ≤ F4Tower.towerHeight ∧
          m = F4Elementary.towerRk finLayerBundle i k (10 ^ 100)) ∧
      flat.length = (F4Tower.towerHeight + 1) * (F4Tower.towerHeight + 1) := by
  refine ⟨towerRkGrid.flatten, ?_, ?_⟩
  · intro m
    simp only [List.mem_flatten, towerRkGrid, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨row, ⟨i, hi, rfl⟩, hm⟩
      rcases List.mem_map.mp hm with ⟨k, hk, rfl⟩
      have hi' : i ≤ F4Tower.towerHeight :=
        (F4Tower.tower_indices_finite finTower i).1 hi
      have hk' : k ≤ F4Tower.towerHeight := by
        simpa [F4Tower.towerHeight] using (Nat.le_of_lt_succ (List.mem_range.mp hk))
      exact ⟨i, k, hi', hk', rfl⟩
    · rintro ⟨i, k, hi, hk, rfl⟩
      refine ⟨(List.range (F4Tower.towerHeight + 1)).map
        (fun k => F4Elementary.towerRk finLayerBundle i k (10 ^ 100)), ?_, ?_⟩
      · exact ⟨i, (F4Tower.tower_indices_finite finTower i).2 hi, rfl⟩
      · apply List.mem_map.mpr
        exact ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩
  · simp only [towerRkGrid, List.length_flatten, List.length_map,
               List.length_range, F4Tower.towerHeight]
    change (List.map (fun _ : Nat => 11) (List.range 11)).sum = 121
    decide

-- (10) Explicit statement that the real tower is still NOT built.
theorem real_tower_not_built :
    (∀ i, finTower.U i = Fin (i + 2)) ∧
    (∀ i (_hi : i < F4Tower.towerHeight), finTower.satisfiesPrev i ‹_› = True) ∧
    (∀ i, finTower.rankIndex i = i) := by
  constructor
  · intro i; rfl
  constructor
  · intro i hi; rfl
  · intro i; rfl

end F4Resident
