(* lin3ya3_wire, by hand (stage lin3ya3): THE LINE WITH EVERY STOP AND ONE KIND PER ROW.
   lineS := the line product lineV of lin3ya7_incl (its exits, all its roots) with the stop tests stopS of lin3ya3_stops and the table tabS: a kind per row (lin3ya3_tab: paid, tall, unpaid) or the old corner table.
   keep_lineN: lineS contains lin3ya7_incl.lineN, hence lineT and lineT2 of the base (keep_lineT, keep_lineT2).  line_by: one kind of stop and its rest over the new rows, by the fast forms.
   No level, no step bound, not a statement that the machine never halts. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith ZArith Bool Lia.
From L3 Require lin3ya0_z_ex6u_base lin3ya0_z_xk4_wide lin3ya0_z_xf2_num lin3xt0_ltab lin3ya8_z_xt0_ltab lin3ya8_z_xt0_lrow lin3ya0_width lin3xg2_dates lin3xh0_line lin3ya3_tab lin3ya3_tabf.
From L3 Require Import lin3y01h_cap lin3e221_loop lin3ex6u_base lin3ya0_free lin3ya3_line lin3ya3_lstop lin3ya7_rest lin3ya7_inst lin3ya7_fast lin3ya7_incl lin3ya3_stops.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Definition tabS : nat->LineLevel->bool := tabOr (lin3xg2_dates.onRow lin3ya3_tab.rowsA) lin3ya0_z_ex6u_base.tableT.
Theorem tabS_given : tableGiven tabS. Proof. exact (tab_or (lin3xg2_dates.onRow lin3ya3_tab.rowsA) lin3ya0_z_ex6u_base.tableT lin3ya3_tab.given_auto tabT_given). Qed.
Theorem paid_rows ka M c X m hx qx D C Q : lin3ya0_z_xk4_wide.rowsK ka M c X m hx qx D C Q=true -> lin3ya8_z_xt0_lrow.rowsL ka M c X m hx qx D C Q=true.
Proof.
 unfold lin3ya0_z_xk4_wide.rowsK,lin3ya8_z_xt0_lrow.rowsL. rewrite !(lazy_and _ (lin3ya0_z_xk4_wide.numsK _ _ _ _ _ _ _ _)),!(lazy_and _ (lin3ya8_z_xt0_lrow.numsL _ _ _ _ _ _ _ _)). intros (Hd & H). split;[exact Hd|]. clear Hd.
 unfold lin3ya0_z_xk4_wide.numsK in H. unfold lin3ya8_z_xt0_lrow.numsL,lin3ya8_z_xt0_ltab.cutLT. rewrite lazy_and in H. destruct H as (H & Cu). rewrite lazy_and in H. destruct H as (Ti & C2).
 rewrite lazy_and. split;[rewrite lazy_and;split;[exact Ti|rewrite C2;reflexivity]|].
 apply lin3xt0_ltab.all_of. intros j J. pose proof (all_seq _ _ _ Cu j ltac:(clear - J;lia)) as F. cbv beta in F. destruct (lin3ya0_z_xf2_num.kindZ _ _ j);[rewrite F|];reflexivity.
Qed.
Theorem paid_in N r : tabK N r=true -> lin3xg2_dates.onRow lin3ya3_tab.rowsA N r=true.
Proof. intro H. exact (lin3ya3_tab.keep_onRow N r (paid_rows _ _ _ _ _ _ _ _ _ _ H)). Qed.
Theorem tabA_in N r : tabA N r=true -> tabS N r=true.
Proof. unfold tabA,tabS,tabOr. intro H. destruct (tabK N r) eqn:E;[rewrite (paid_in _ _ E);reflexivity|]. rewrite H. destruct (lin3xg2_dates.onRow _ N r);reflexivity. Qed.
(* THE LINE *)
Definition lineS : nat->lin3xh0_line.anyLine->bool := lineV (stopS KPass) (stopS KLift) (stopS KFull) tabS.
Theorem lineS_line : lineSoundF lineS. Proof. exact (lineV_line _ _ _ _ (stopS_ok KPass) (stopS_ok KLift) (stopS_ok KFull) tabS_given). Qed.
Theorem keep_lineN N t : lineN N t=true -> lineS N t=true.
Proof. exact (lineV_keep tabA tabS tabA_in _ _ _ _ _ _ passM_in (fun _ _ P=>P) (fun _ _ P=>P) N t). Qed.
Theorem keep_lineT N t : lineT N t=true -> lineS N t=true. Proof. intro H. exact (keep_lineN N t (incl_lineT N t H)). Qed.
Theorem keep_lineT2 N t : lineT2 N t=true -> lineS N t=true. Proof. intro H. exact (keep_lineN N t (incl_lineT2 N t H)). Qed.
(* by the fast forms: one kind of stop and its rest over the new rows *)
Definition restQ (kd:lineKind) : restTest := match kd with KPass => passQ lin3ya3_tabf.tabAq rootKq | KLift => liftQ lin3ya3_tabf.tabAq rootKq | KFull => goneQ lin3ya3_tabf.tabAq rootKq end.
Theorem line_by kd N r : stopS kd (level N) (lQ r)=true -> restQ kd N r=true -> lineS N (lin3xh0_line.Line r)=true.
Proof.
 intros A B. assert (Sub:forall N r,lin3xg2_dates.onRow lin3ya3_tab.rowsA N r=true -> tabS N r=true) by (intros N0 r0 H;unfold tabS,tabOr;rewrite H;reflexivity).
 unfold lineS,lineV. destruct kd;cbn [restQ] in B.
 - apply or_a. cbn [lineG]. rewrite A. apply orT_new. apply (pass_keep _ _ Sub). rewrite (pass_q _ _ _ _ lin3ya3_tabf.tabA_q root_q) in B. exact B.
 - apply orL_keep,or_a. cbn [lineG]. rewrite A. apply orT_new. apply (lift_keep _ _ Sub). rewrite (lift_q _ _ _ _ lin3ya3_tabf.tabA_q root_q) in B. exact B.
 - apply orL_keep,orL_keep. cbn [lineG]. rewrite A. apply orT_new. apply (gone_keep _ _ Sub). rewrite (gone_q _ _ _ _ lin3ya3_tabf.tabA_q root_q) in B. exact B.
Qed.
End WidthS.
