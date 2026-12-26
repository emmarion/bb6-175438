(* lin3xg3_wide (written by work/lin3xg3/gen197.py): lineSW accepts whatever lin3xg3_level.lineS or lin3xg2_wide.lineWide (the widest checker before) accepts; index = level - 4, a variable *)
From Coq Require Import List Arith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3xg3_level lin3xg2_branch lin3xg2_wide lin3xf2_level.
From L3 Require Import lin3ex6u_base.
Definition lineSW (N:nat) (r:LineLevel) : bool := if lin3xg3_level.lineS N r then true else lin3xg2_wide.lineWide N r.
Theorem lineSW_level : lin3xg2_branch.levelSound lineSW.
Proof.
 intros N r src dst0 Start Run En H. unfold lineSW in H. destruct (lin3xg3_level.lineS N r) eqn:E;[exact (lin3xg3_level.lineS_level N r src dst0 Start Run En E)|].
 exact (lin3xg2_wide.lineWide_level N r src dst0 Start Run En H).
Qed.
Theorem lineSW_keep N r : lin3xg2_wide.lineWide N r=true -> lineSW N r=true.
Proof. intro H. unfold lineSW. destruct (lin3xg3_level.lineS N r);[reflexivity|exact H]. Qed.
