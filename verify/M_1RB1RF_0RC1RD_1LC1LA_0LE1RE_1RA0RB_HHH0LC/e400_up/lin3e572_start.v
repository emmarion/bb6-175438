From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e536_flow lin3e539_limit lin3e41_tow lin3e42_fast lin3e537_cross lin3e520_gaps lin3e299_loose lin3e521_scale lin3e558_quiet lin3e558_chain lin3e560_gap lin3e560_touch lin3e560_bank lin3e570_row.
Local Open Scope nat_scope.
Definition singleton P v := [loose P v].
Lemma fresh_present d r y :
 stocked (dP d) (dM d) (fresh y) -> present d r 1 (fresh y).
Proof.
 intro H. split;[|exact H]. split;[|reflexivity].
 exists (@nil Z),(N.of_nat (y-2)),(@None N),(@None N),(@nil lev).
 split;[reflexivity|]. split;[constructor|].
 split;[reflexivity|]. split;[exact (Nat.le_0_l 1)|exact (le_n 1)].
Qed.
Theorem row_contact d r p v :
 RegA (dP d) -> spacing (dP d) p -> loneAdmission d r -> narrowSeed (dP d) v ->
 exists y,strongPrice (dbHeight (dP d) p) y /\
  rowActions (dP d) (rowIn d r) 0 1 false p (singleton (dP d) v)
    true (dbHeight (dP d) p) (fresh y) /\
  present d r 1 (fresh y).
Proof.
 intros R S0 A N. destruct (contact_stock d p r v R S0 A N) as (_ & V & B & Y).
 exists (Z.to_nat (reward (dP d) p r v)). split;[exact Y|].
 split;[|exact (fresh_present _ _ _ B)].
 exists true,(dbHeight (dP d) p),(paidContact (dP d) p r v). split;[exact V|].
 repeat split;reflexivity.
Qed.
