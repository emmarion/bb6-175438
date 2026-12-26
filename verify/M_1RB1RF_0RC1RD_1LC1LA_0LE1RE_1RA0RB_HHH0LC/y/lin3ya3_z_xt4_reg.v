(* lin3ya3_z_xt4_reg: lin3xt4_reg over the base of lin3ya0: NO LEVEL CAP, THE NUMBER WIDTH AN ARGUMENT (class lin3ya0_width.Width).  Written by work/lin3ya3/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From BusyCoq Require BB62 TM.
From L3 Require lin3xt4_ostop lin3w02_s16gen lin3e787_stop lin3e699_guard lin3i22_rear lin3v05_end.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e83_law lin3w48_fast lin3xs6_z_w48_fast lin3ya0_z_w48_fast lin3y03_num lin3ya0_z_y03_num lin3y03_level lin3xs6_z_y03_level lin3ya0_z_y03_level lin3xh0_reg lin3ya0_z_xh0_reg.
From L3 Require lin3ya0_width.
From L3 Require Import lin3xt4_reg.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Definition oneOddT (k:nat) (Q:Z) : bool := (1<=?Q)%Z &&& ltT k Q 15 4 &&& geT k Q 5 1.
Theorem one_odd_ok k Q : 7<=k -> oneOddT k Q=true -> Z.of_nat (lin3e699_guard.lastTurn k)=Q /\ lin3xt4_ostop.oneOddP k.
Proof.
 intros K H. unfold oneOddT in H. apply both in H. destruct H as (H & B). apply both in H. destruct H as (Q1 & A). apply Z.leb_le in Q1.
 pose proof (meas_pos k Q) as P. pose proof (q_val Q Q1) as V. pose proof (q_succ Q Q1) as Sq.
 apply (lt_ok k Q K Q1) in A;[|discriminate|discriminate]. apply (ge_ok k Q K Q1) in B;[|discriminate|discriminate].
 set (q:=Z.to_nat Q) in *.
 assert (S0:lin3e787_stop.chooseStop k q=lin3e787_stop.CrossOne).
 { unfold lin3e787_stop.chooseStop. cbv zeta. rewrite (proj2 (Z.leb_le _ _)) by (clear - B;lia). reflexivity. }
 assert (E:lin3e699_guard.lastTurn k=q).
 { rewrite Sq in *. apply (lin3w02_s16gen.turn_band k (Z.to_nat (Q-1)) K);[clear - B P;lia|rewrite lin3w02_s16gen.lam2_num;clear - A P;lia]. }
 split;[rewrite E;exact V|]. unfold lin3xt4_ostop.oneOddP. rewrite E. split;[exact S0|]. clear - A. exact A.
Qed.
Local Notation entry n0 z := (lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z)).
End WidthS.
