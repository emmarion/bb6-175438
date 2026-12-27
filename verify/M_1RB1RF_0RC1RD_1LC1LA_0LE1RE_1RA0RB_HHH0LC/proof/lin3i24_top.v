From L3 Require Import b2_to_e25_far2 e110_to_h08_path e111_to_e612_bound e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie
 e232_to_e493_land e259_to_i38_budget e289_to_f80_f31_ten e343_to_e695_law e445_to_i49_final e448_to_f23_slots e491_to_e706_join e674_to_i47_put
 e678_to_e716_rear e708_to_x04_series e714_to_x04_gap e734_to_x03_tape e736_to_x05_slot e74_to_e196_spill f17_to_h93_rows.
From L3 Require lin3e27_geo lin3e35_kap lin3e93_sweep.
From L3 Require Import lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Import lin3b2_rle.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import lin3f10_guard lin3e714_train lin3f17_row lin3e257_budget lin3e729_slots lin3e20_zone lin3e695_drop lin3f26_generic lin3e716_iter lin3f27_link
 lin3f54_fee lin3f31_ten.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e27_geo.lam2 lin3e554_source.initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps rearAfter lin3e93_sweep.p4 lin3e111_marg.BQ
 lin3e653_start.horizonX lin3e653_start.horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow
 lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund lin3e729_caller.returnFields rowGrow midLow
 rowFront botMg lin3e653_find.limitAt.
Definition bodyGuard2 mg d r u t (v:lin3e257_budget.fields) lo hi :=
 let P:=dP d in let h:=u/2 in
 rOK mg /\ rOK (mg+2) /\ 128<=P /\ linedUp d /\ paidOK d r u /\ midOK d r u /\ leanOK d r u /\
 row_guards d r u h t /\ savedCount d r u h t<=h /\
 botGuard2 P lin3f27_link.FE v /\
 64<=lo /\ Z.to_nat (mg-536870912)+(Pnx P+36)<=lo+t*(P+3) /\ hi+t*(P+3)+h+3*P+14<=limit P.
Theorem body_link2 mg d r u a v f lo hi q s :
 let P:=dP d in let t:=S a in
 bodyGuard2 mg d r u t v lo hi -> lo<=q<=hi -> lin3f17_row.rowAt mg P f q 3 s ->
 exists obj len e q',lin3f79_base.StepOKL s obj len e /\
  frontAt (mg+botMg v) (Pnx P) (botFront lin3f27_link.FE v) q' e /\
  q+t*(P+3)<=q'<=q+t*(P+3)+u/2+3*P+10 /\
  forall T,den (rearAfter d r u (u/2) t (slotRuns P v T)) 0inf=obj (den T 0inf).
Proof.
 intros P t G Q H. unfold bodyGuard2 in G. cbv zeta in G. fold P in G.
 destruct G as (R0 & R2 & L & Ln & Hp & Hm & He & Gd & Sv & Bg & Lo & Mid & Hi).
 assert (R1:(1<=mg)%Z) by (unfold rOK in R0;lia).
 destruct (lin3f80_f26_generic.row_rewind_c d r u L Ln Hp Hm He mg u (u/2) t R1 (le_n u) Gd f q s ltac:(lia)
   ltac:(fold P;destruct f;lia) H) as (o2 & l2 & e2 & y & Run2 & M2 & Sz & D2).
 fold P in Sz. unfold t in Sz at 3. cbv iota in Sz. unfold t in M2. cbv iota in M2.
 destruct (lin3f80_f54_fee.bottom_link2 mg P lin3f27_link.FE v y e2 R0 R2 L Bg (lin3f31_ten.botRoom_weak P v (y-Z.to_nat (mg-536870912)) ltac:(destruct f;lia)) ltac:(destruct f;lia) M2)
   as (o & l & e & q' & Run & M & W & D).
 do 3 eexists. exists q'.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run2 Run)|].
 split;[exact M|]. split;[destruct f;lia|].
 intro T. rewrite D2,D. reflexivity.
Qed.
