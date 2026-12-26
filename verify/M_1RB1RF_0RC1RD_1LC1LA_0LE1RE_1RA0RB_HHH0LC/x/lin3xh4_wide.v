(* lin3xh4_wide: the short merge at 352 < c <= 412 (test shortT2, any parity of the last turn, any number of markers passed) as a stop of the line checker.
   shortOver old accepts whatever old accepts, and every table with the stop above over the root tests and the row tests of lineDates.  First argument = INDEX = level - 4. *)
From Coq Require Import List Arith Lia ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3y01h_cap lin3ex6u_y01h_free lin3ex6u_base.
From L3 Require lin3w48_c_y01g_num lin3x32_frame lin3v05_end lin3i22_rear lin3xe5_level lin3xg2_root lin3xg2_wide lin3xg3_wide lin3xh4_pass.
From L3 Require Import lin3xg2_level lin3xg2_branch lin3xg2_dates.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Section Any.
Variables tab root : nat -> LineLevel -> bool.
Hypothesis Tab : tableSound tab.
Hypothesis Root : rootSound root.
Definition shortG (N:nat) (r:LineLevel) : bool := match lS r with
 | MergeShort | MergeFull => lin3xh4_pass.shortT2 (level N) (lQ r) &&& baseG tab root N r | _ => false end.
Theorem shortG_level : levelSound shortG.
Proof.
 intros N r src dst0 Start Run En H. unfold shortG in H.
 assert (E:(lS r=MergeShort \/ lS r=MergeFull) /\ lin3xh4_pass.shortT2 (level N) (lQ r)=true /\ baseG tab root N r=true).
 { destruct (lS r);try discriminate H;apply lazy_and in H;tauto. }
 destruct E as (ES & B & T). destruct (facts_n tab root N r T) as (Tu & K9 & K41).
 destruct (lin3xh4_pass.pass_short2 N (lQ r) K9 Tu K41 B) as (Pa & Near).
 refine (line_pass tab root Tab Root N r src dst0 Start Run En _ _ T _ _ Pa Near);intro F;rewrite F in ES;destruct ES;discriminate.
Qed.
End Any.
Definition shortLine : nat -> LineLevel -> bool := shortG (onRow rowsD) lin3xe5_level.rootT32.
Definition shortLineF : nat -> LineLevel -> bool := shortG (onRow rowsDF) lin3xe5_level.rootT32.
Theorem shortLine_eq N r : shortLineF N r=shortLine N r.
Proof. unfold shortLineF,shortLine,shortG,baseG,onRow,rowsDF,rowsD. rewrite nums_eqD. reflexivity. Qed.
Theorem shortLine_level : levelSound shortLine.
Proof. exact (shortG_level _ _ tableD_sound lin3xg2_root.root32_sound). Qed.
Definition shortOver (old:nat->LineLevel->bool) (N:nat) (r:LineLevel) : bool := if shortLine N r then true else old N r.
Theorem shortOver_level old : levelSound old -> levelSound (shortOver old).
Proof.
 intros Old N r src dst0 Start Run En H. unfold shortOver in H. destruct (shortLine N r) eqn:E;[exact (shortLine_level N r src dst0 Start Run En E)|].
 exact (Old N r src dst0 Start Run En H).
Qed.
Theorem shortOver_keep old N r : old N r=true -> shortOver old N r=true.
Proof. intro H. unfold shortOver. destruct (shortLine N r);[reflexivity|exact H]. Qed.
Theorem shortOver_new old N r : shortLineF N r=true -> shortOver old N r=true.
Proof. intro H. unfold shortOver. rewrite <-shortLine_eq,H. reflexivity. Qed.
(* over the widest checker so far, lin3xg3_wide.lineSW (itself over lin3xg2_wide.lineWide) *)
Definition lineShort : nat -> LineLevel -> bool := shortOver lin3xg3_wide.lineSW.
Theorem lineShort_level : levelSound lineShort.
Proof. exact (shortOver_level _ lin3xg3_wide.lineSW_level). Qed.
Theorem lineShort_keep N r : lin3xg3_wide.lineSW N r=true -> lineShort N r=true.
Proof. exact (shortOver_keep _ N r). Qed.
Theorem lineShort_wide N r : lin3xg2_wide.lineWide N r=true -> lineShort N r=true.
Proof. intro H. exact (lineShort_keep N r (lin3xg3_wide.lineSW_keep N r H)). Qed.
