(* lin3ya8_z_xt0_lrow: lin3xt0_lrow over the base of lin3ya0: NO LEVEL CAP, THE NUMBER WIDTH AN ARGUMENT (class lin3ya0_width.Width).  Written by work/lin3ya8/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From Coq Require Import List Arith Lia ZArith.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3y01h_cap lin3ex6u_y01h_free lin3xs6_z_ex6u_y01h_free lin3ex6u_base lin3xs6_z_ex6u_base lin3ya0_z_ex6u_base.
From L3 Require lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_fast lin3ya0_z_xe5_level lin3xe1_wire lin3ya0_z_xg2_root.
From L3 Require Import lin3xe5_num lin3ya0_z_xe5_num lin3xf2_num lin3ya0_z_xf2_num lin3xg2_num lin3ya0_z_xg2_num lin3xg2_level lin3xs6_z_xg2_level lin3ya0_z_xg2_level lin3xg2_branch lin3xs6_z_xg2_branch lin3ya0_z_xg2_branch lin3xg2_dates lin3ya0_z_xg2_dates.
From L3 Require lin3ya8_z_xt0_ltab lin3xt0_lrest lin3ya8_z_xt0_lrest lin3ya3_z_xs4_line.
From L3 Require lin3ya0_width.
From L3 Require Import lin3xt0_lrow.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Section Tests.
Variables (ka M c:nat) (X m hx qx:Z) (D:list Z).
Notation cutLT := lin3ya8_z_xt0_ltab.cutLT.
Definition numsL : bool :=
 lin3ya0_z_w48_c_y01g_fast.tightLZ ka 0 (8+4*hx+qx) (5+2*hx) X &&& allZ (fun j=>lin3ya0_z_w48_c_y01g_fast.tightLZ ka (S j) (8+4*hzOf D j+qzOf D j) (5+2*hzOf D j) X) (List.seq 0 (S M)) &&&
 cutLT ka X 0 (9+4*hx+qx) m &&& allZ (fun j=>if kindZ hx D j then cutLT ka X (S j) (tz D j) (mz hx D j-1)%Z else true) (List.seq 0 (S c)).
Definition rowsL (C Q:Z) : bool := chainW M c m hx qx D &&& sizesT ka M c hx D &&& tiesT M c D &&& growT M X m hx qx D C Q &&& frontM M hx qx D &&& numsL.
End Tests.
Theorem tableL_linked : lin3ya8_z_xt0_lrest.tableLinked (onRow rowsL).
Proof.
 intros N r m CR QE K V Lf Lim Room Cap Late EC EQ T. unfold onRow,rowsL,numsL in T. rewrite !lazy_and in T.
 destruct T as (((((Ch & Sz) & Ti) & Gr) & Fr) & (((T2 & T3) & C2) & Cu)).
 assert (KM:level N=N-2+6) by (clear - K;unfold level in *;lia). assert (K7:7<=level N) by (clear - K;lia).
 assert (B:lin3ya8_z_xt0_ltab.baseLT (level N) (N-2) (indexC r) (lin3w48_c_y01g_num.scaleZ (level N)) (lM r) (idx (lU r)) (quo (lU r)) (datesZ (N-2) (lCut r)) (startZ r) (endZ r)=true).
 { unfold lin3ya8_z_xt0_ltab.baseLT. rewrite !lazy_and. tauto. }
 refine (lin3ya8_z_xt0_ltab.dates_linked N (N-2) (indexC r) m _ _ _ _ _ _ K7 V (quo_range (lU r)) B K KM Lf Lim Room CR QE Late EC EQ C2 _ Fr).
 intros j J E. pose proof (all_seq _ _ _ Cu j ltac:(clear - J;lia)) as F. cbv beta in F. rewrite E in F. exact F.
Qed.
Definition restL (N:nat) (r:LineLevel) : bool := lin3xt0_lrest.notLean r &&& baseG (onRow rowsL) lin3ya0_z_xe5_level.rootT32 N (lin3xe1_wire.asPass r).
Theorem rest_tall N r : restL N r=true -> lin3ya3_z_xs4_line.LineRest N /\ lin3ya3_z_xs4_line.factsOf N r.
Proof.
 intro H. unfold restL in H. apply lazy_and in H. destruct H as (A & B).
 exact (lin3ya8_z_xt0_lrest.rest_links _ _ tableL_linked lin3ya0_z_xg2_root.root32_sound N r B A).
Qed.
End WidthS.
