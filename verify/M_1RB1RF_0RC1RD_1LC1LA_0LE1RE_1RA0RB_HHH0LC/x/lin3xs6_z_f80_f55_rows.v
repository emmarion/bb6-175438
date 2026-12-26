(* lin3xs6_z_f80_f55_rows: lin3f80_f55_rows WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f80_f55_rows. *)
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e20_zone lin3e331_unit lin3e41_tow lin3e716_iter lin3e766_roll lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f17_row lin3xs6_z_f17_row lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3f31_ten lin3xs6_z_f31_ten lin3f55_rows lin3xs6_z_f55_rows lin3f79_base lin3f80_f26_generic lin3xs6_z_f80_f26_generic lin3f80_f54_fee lin3xs6_z_f80_f54_fee.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e41_tow lin3e331_unit lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3f17_row lin3xs6_z_f17_row lin3e93_sweep.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e766_roll lin3f17_row lin3xs6_z_f17_row lin3e93_sweep.
From L3 Require Import lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e331_unit lin3f10_guard lin3xs6_z_f10_guard lin3e716_iter lin3f17_row lin3xs6_z_f17_row lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3f17_row lin3xs6_z_f17_row lin3f27_link lin3xs6_z_f27_link lin3f27_fold lin3e93_sweep.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3f27_fold lin3f31_ten lin3xs6_z_f31_ten lin3f55_rows lin3xs6_z_f55_rows.
From L3 Require Import lin3f80_f55_rows.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA rearAfter lin3e653_start.horizonX.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Theorem row_link2 mg d r u m v fr lo hi q s :
 let P:=dP d in
 rowGuard2 mg d r u m v fr lo hi -> lo<=q<=hi -> frontAt mg P fr q s ->
 exists obj len e q',lin3f79_base.StepOKL s obj len e /\
  frontAt (mg+botMg v) (Pnx P) (rowFront d r u m v fr) q' e /\
  q<=q'<=q+rowGrow d r u m /\
  forall T,den (rowRuns d r u m v T) 0inf=obj (den T 0inf).
Proof.
 intros P G Q H. unfold rowGuard2,rowGrow,midLow,rowFront,rowRuns,afterPasses in *. cbv zeta in G. fold P in G|-*.
 remember (m-u) as t eqn:Et.
 remember (savedCount d r u (u/2) t) as c eqn:Ec.
 destruct G as (R0 & R2 & L & Ln & Lean & Gd & [Len Tg] & Nv & Bg & Lo & Mid & Hi).
 assert (R1:(1<=mg)%Z) by (unfold rOK in R0;lia).
 destruct (gaps_front mg P fr _ q s R1 L Tg ltac:(lia) ltac:(rewrite Len;lia) H) as (e1 & E1 & M1).
 rewrite Len in M1. pose proof (gapAdj_le fr c) as Adj.
 pose proof (lin3f79_base.vtrainC_okL _ _ _ E1) as Run1.
 destruct t as [|a].
 - cbn [midFront rearAfter] in *. rewrite <-Ec in Mid.
   destruct (lin3xs6_z_f80_f54_fee.bottom_link2 mg P (afterGaps fr c) v (q+c-gapAdj fr c) e1 R0 R2 L Bg (botRoom_weak P v ((q+c-gapAdj fr c)-Z.to_nat (mg-536870912)) ltac:(lia)) ltac:(lia) M1) as (o & l & e & q' & Run & M & W & D).
   do 3 eexists. exists q'.
   split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run)|]. split;[exact M|]. split;[lia|].
   intro T. rewrite trailRuns_den,markers,D. reflexivity.
 - cbn [midFront] in *. specialize (Nv ltac:(lia)).
   destruct (Lean ltac:(lia)) as (Hp & Hm & He).
   set (f:=match afterGaps fr c with F1=>true | _=>false end).
   assert (M1':lin3xs6_z_f17_row.rowAt mg P f (q+c-gapAdj fr c) 3 e1).
   { unfold f. unfold frontAt in M1. destruct (afterGaps fr c);[exact M1|exact M1|congruence]. }
   destruct (lin3xs6_z_f80_f26_generic.row_rewind_c d r u L Ln Hp Hm He mg u (u/2) (S a) R1 (le_n u) Gd f (q+c-gapAdj fr c) e1 ltac:(lia)
     ltac:(fold P;rewrite <-Ec;destruct f;lia) M1') as (o2 & l2 & e2 & y & Run2 & M2 & Sz & D2).
   fold P in Sz. rewrite <-Ec in Sz.
   assert (Y:y+gapAdj fr c=q+S a*(P+3)+u/2+(if f then 1 else 0)) by lia.
   destruct (lin3xs6_z_f80_f54_fee.bottom_link2 mg P FE v y e2 R0 R2 L Bg (botRoom_weak P v (y-Z.to_nat (mg-536870912)) ltac:(lia)) ltac:(destruct f;lia) M2)
     as (o & l & e & q' & Run & M & W & D).
   do 3 eexists. exists q'.
   split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run2 Run))|].
   split;[exact M|]. split;[destruct f;lia|].
   intro T. rewrite trailRuns_den,markers,D2,D. reflexivity.
Qed.
