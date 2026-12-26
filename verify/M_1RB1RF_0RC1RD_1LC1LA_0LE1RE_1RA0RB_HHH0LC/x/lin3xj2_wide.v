(* lin3xj2_wide: CrossFour with R up to 60/13 (test fourLeanT) as a stop of the line checker, any of the three roots.
   leanOver old accepts whatever old accepts (old = any sound line checker), and every table with the stop above over the root tests and the row tests of lineDates.  First argument = INDEX = level - 4. *)
From Coq Require Import List Arith Lia ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3y01h_cap lin3ex6u_y01h_free lin3ex6u_base.
From L3 Require lin3w48_c_y01g_num lin3x32_frame lin3v05_end lin3i22_rear lin3xe5_level lin3xg2_root lin3xg2_wide lin3xg3_wide lin3xh4_wide lin3xe1_wire lin3xj2_pass.
From L3 Require Import lin3xg2_level lin3xg2_branch lin3xg2_dates.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Section Any.
Variables tab root : nat -> LineLevel -> bool.
Hypothesis Tab : tableSound tab.
Hypothesis Root : rootSound root.
Definition fourLeanG (N:nat) (r:LineLevel) : bool := match lS r with
 | CrossFour => lin3xj2_pass.fourLeanT (level N) (lQ r) &&& baseG tab root N (lin3xe1_wire.asPass r) | _ => false end.
Theorem fourLeanG_level : levelSound fourLeanG.
Proof.
 intros N r src dst0 Start Run En H. unfold fourLeanG in H.
 assert (E:lin3xj2_pass.fourLeanT (level N) (lQ r)=true /\ baseG tab root N (lin3xe1_wire.asPass r)=true).
 { destruct (lS r);try discriminate H;apply lazy_and in H;exact H. }
 destruct E as (B & T). destruct (facts_n tab root N _ T) as (Tu & K9 & K41). cbn [lin3xe1_wire.asPass lQ] in Tu.
 refine (line_pass tab root Tab Root N (lin3xe1_wire.asPass r) src dst0 Start Run En _ _ T ltac:(discriminate) ltac:(discriminate) (lin3xj2_pass.pass_lean N (lQ r) K9 Tu K41 B) _).
 rewrite (lin3xe1_wire.size_four _ K9 K41). clear. lia.
Qed.
End Any.
Definition leanLine : nat -> LineLevel -> bool := fourLeanG (onRow rowsD) lin3xe5_level.rootT32.
Definition leanLineF : nat -> LineLevel -> bool := fourLeanG (onRow rowsDF) lin3xe5_level.rootT32.
Theorem leanLine_eq N r : leanLineF N r=leanLine N r.
Proof. unfold leanLineF,leanLine,fourLeanG,baseG,onRow,rowsDF,rowsD. rewrite nums_eqD. reflexivity. Qed.
Theorem leanLine_level : levelSound leanLine.
Proof. exact (fourLeanG_level _ _ tableD_sound lin3xg2_root.root32_sound). Qed.
Definition leanOver (old:nat->LineLevel->bool) (N:nat) (r:LineLevel) : bool := if leanLine N r then true else old N r.
Theorem leanOver_level old : levelSound old -> levelSound (leanOver old).
Proof.
 intros Old N r src dst0 Start Run En H. unfold leanOver in H. destruct (leanLine N r) eqn:E;[exact (leanLine_level N r src dst0 Start Run En E)|].
 exact (Old N r src dst0 Start Run En H).
Qed.
Theorem leanOver_keep old N r : old N r=true -> leanOver old N r=true.
Proof. intro H. unfold leanOver. destruct (leanLine N r);[reflexivity|exact H]. Qed.
Theorem leanOver_new old N r : leanLineF N r=true -> leanOver old N r=true.
Proof. intro H. unfold leanOver. rewrite <-leanLine_eq,H. reflexivity. Qed.
(* over the widest checker so far, lin3xh4_wide.lineShort *)
Definition lineLean : nat -> LineLevel -> bool := leanOver lin3xh4_wide.lineShort.
Theorem lineLean_level : levelSound lineLean.
Proof. exact (leanOver_level _ lin3xh4_wide.lineShort_level). Qed.
Theorem lineLean_keep N r : lin3xh4_wide.lineShort N r=true -> lineLean N r=true.
Proof. exact (leanOver_keep _ N r). Qed.
Theorem lineLean_wide N r : lin3xg2_wide.lineWide N r=true -> lineLean N r=true.
Proof. intro H. exact (lineLean_keep N r (lin3xh4_wide.lineShort_wide N r H)). Qed.
