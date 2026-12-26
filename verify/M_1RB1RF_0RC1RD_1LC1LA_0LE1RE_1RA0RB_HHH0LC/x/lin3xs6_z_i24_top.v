(* lin3xs6_z_i24_top: lin3i24_top WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3i24_top. *)
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e20_zone lin3e257_budget lin3e41_tow lin3e695_drop lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e729_slots lin3f10_guard lin3xs6_z_f10_guard lin3f17_row lin3xs6_z_f17_row lin3f26_generic lin3f27_link lin3xs6_z_f27_link lin3f31_ten lin3xs6_z_f31_ten lin3f54_fee lin3f79_base lin3f80_f26_generic lin3xs6_z_f80_f26_generic lin3f80_f54_fee lin3xs6_z_f80_f54_fee.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e41_tow lin3e714_train lin3xs6_z_e714_train.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e695_drop.
From L3 Require Import lin3f17_row lin3xs6_z_f17_row.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard.
From L3 Require Import lin3e714_train lin3xs6_z_e714_train lin3e729_slots.
From L3 Require Import lin3e257_budget lin3e729_slots lin3f17_row lin3xs6_z_f17_row lin3f26_generic.
From L3 Require Import lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard lin3e716_iter lin3e714_train lin3xs6_z_e714_train lin3f17_row lin3xs6_z_f17_row.
From L3 Require Import lin3f17_row lin3xs6_z_f17_row lin3e257_budget lin3e729_slots lin3f26_generic lin3f27_link lin3xs6_z_f27_link.
From L3 Require Import lin3e20_zone lin3f27_link lin3xs6_z_f27_link.
Import ListNotations.
From L3 Require Import lin3f31_ten lin3xs6_z_f31_ten.
From L3 Require Import lin3f54_fee lin3e695_drop lin3f27_link lin3xs6_z_f27_link lin3f26_generic lin3e716_iter.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3f54_fee lin3f31_ten lin3xs6_z_f31_ten.
From L3 Require Import lin3i24_top.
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
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA rearAfter lin3e653_start.horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e653_start.horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund lin3e729_caller.returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt.
Local Open Scope nat_scope.
Definition bodyGuard2 mg d r u t (v:lin3e257_budget.fields) lo hi :=
 let P:=dP d in let h:=u/2 in
 rOK mg /\ rOK (mg+2) /\ 128<=P /\ linedUp d /\ paidOK d r u /\ midOK d r u /\ leanOK d r u /\
 row_guards d r u h t /\ savedCount d r u h t<=h /\
 botGuard2 P lin3f27_link.FE v /\
 64<=lo /\ Z.to_nat (mg-536870912)+(Pnx P+36)<=lo+t*(P+3) /\ hi+t*(P+3)+h+3*P+14<=limit P.
Theorem body_link2 mg d r u a v f lo hi q s :
 let P:=dP d in let t:=S a in
 bodyGuard2 mg d r u t v lo hi -> lo<=q<=hi -> lin3xs6_z_f17_row.rowAt mg P f q 3 s ->
 exists obj len e q',lin3f79_base.StepOKL s obj len e /\
  frontAt (mg+botMg v) (Pnx P) (botFront lin3f27_link.FE v) q' e /\
  q+t*(P+3)<=q'<=q+t*(P+3)+u/2+3*P+10 /\
  forall T,den (rearAfter d r u (u/2) t (slotRuns P v T)) 0inf=obj (den T 0inf).
Proof.
 intros P t G Q H. unfold bodyGuard2 in G. cbv zeta in G. fold P in G.
 destruct G as (R0 & R2 & L & Ln & Hp & Hm & He & Gd & Sv & Bg & Lo & Mid & Hi).
 assert (R1:(1<=mg)%Z) by (unfold rOK in R0;lia).
 destruct (lin3xs6_z_f80_f26_generic.row_rewind_c d r u L Ln Hp Hm He mg u (u/2) t R1 (le_n u) Gd f q s ltac:(lia)
   ltac:(fold P;destruct f;lia) H) as (o2 & l2 & e2 & y & Run2 & M2 & Sz & D2).
 fold P in Sz. unfold t in Sz at 3. cbv iota in Sz. unfold t in M2. cbv iota in M2.
 destruct (lin3xs6_z_f80_f54_fee.bottom_link2 mg P lin3f27_link.FE v y e2 R0 R2 L Bg (lin3f31_ten.botRoom_weak P v (y-Z.to_nat (mg-536870912)) ltac:(destruct f;lia)) ltac:(destruct f;lia) M2)
   as (o & l & e & q' & Run & M & W & D).
 do 3 eexists. exists q'.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run2 Run)|].
 split;[exact M|]. split;[destruct f;lia|].
 intro T. rewrite D2,D. reflexivity.
Qed.
