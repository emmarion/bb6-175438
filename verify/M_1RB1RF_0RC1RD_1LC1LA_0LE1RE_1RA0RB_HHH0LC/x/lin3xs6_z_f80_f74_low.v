(* lin3xs6_z_f80_f74_low: lin3f80_f74_low WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f80_f74_low. *)
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e0_fastphi lin3e20_zone lin3e227_upper lin3e257_budget lin3e299_loose lin3e331_unit lin3e525_tick lin3e572_start lin3e714_reserve lin3xs6_z_e714_reserve lin3e729_slots lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3f30_ten lin3f31_ten lin3xs6_z_f31_ten lin3f40_pay lin3xs6_z_f40_pay lin3f74_low lin3f79_base lin3f80_f30_ten lin3xs6_z_f80_f30_ten lin3f80_f31_ten lin3xs6_z_f80_f31_ten.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e0_fastphi lin3e20_zone lin3e227_upper lin3e331_unit lin3e525_tick lin3e714_reserve lin3xs6_z_e714_reserve lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard lin3e93_sweep.
From L3 Require Import lin3e729_slots lin3e93_sweep.
From L3 Require Import lin3e257_budget lin3e729_slots lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e525_tick lin3e0_fastphi lin3e93_sweep.
From L3 Require Import lin3e331_unit lin3f10_guard lin3xs6_z_f10_guard lin3e714_reserve lin3xs6_z_e714_reserve lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e257_budget lin3e729_slots lin3f27_link lin3xs6_z_f27_link lin3f27_fold lin3e93_sweep.
From L3 Require Import lin3e20_zone lin3f27_link lin3xs6_z_f27_link lin3f27_fold.
Import ListNotations.
From L3 Require Import lin3f30_ten lin3f31_ten lin3xs6_z_f31_ten.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3f27_fold.
From L3 Require Import lin3f40_pay lin3xs6_z_f40_pay lin3e572_start lin3e299_loose lin3f27_link lin3xs6_z_f27_link lin3f31_ten lin3xs6_z_f31_ten lin3f74_low.
From L3 Require Import lin3f80_f74_low.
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
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e716_iter.rearAfter lin3e653_start.horizonX.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e653_start.horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice tollL lin3e570_row.rowFund lin3e729_caller.returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt.
Local Open Scope nat_scope.
Theorem ten_link2 mg D fr w lo hi fr10 bd yhi q s :
 tenGuard1 mg D fr w lo hi fr10 bd yhi -> lo<=q<=hi -> frontAt mg D fr q s ->
 exists obj len e mg' y,lin3f79_base.StepOKL s obj len e /\ rOK mg' /\
  margin mg' (p4 (PEof (Pnx D))) (looseK (fK fr10)) 0 y bd e /\
  q+tenLow D w+Pnx D+4<=y<=q+tenLen w+3*D+Pnx D+12 /\ y<=yhi /\
  forall T,den (runsZ D w T) 0inf=obj (den T 0inf).
Proof.
 intros (gs & G & oa & ob & u & -> & R0 & R3 & L & Lo & Rm & Lr & Hi1 & Hi2 & Yh & Tg & Bg & Fr & Nv & Band & Dg) Q H.
 assert (TLw:tenLow D ((gs++[G],oa,ob)::singleton (Pnx D) u)=botLow D (0,G,oa,ob)) by (destruct oa,ob;reflexivity).
 assert (TLn:tenLen ((gs++[G],oa,ob)::singleton (Pnx D) u)=S (length gs)) by (cbn [tenLen];apply last_length).
 rewrite TLw,TLn. clear TLw TLn.
 set (C:=Pnx D) in *. set (g:=Z.to_N (u-tollL C)) in *.
 assert (R1:(1<=mg)%Z) by (unfold rOK in R0;lia).
 assert (CD:C=4*D+8) by reflexivity.
 destruct (gaps_front mg D fr gs q s R1 L Tg ltac:(lia) ltac:(lia) H) as (e1 & E1 & M1).
 pose proof (lin3f79_base.vtrainC_okL _ _ _ E1) as Run1.
 pose proof (gapAdj_le fr (length gs)) as Adj.
 set (fr1:=afterGaps fr (length gs)) in *. set (q1:=q+length gs-gapAdj fr (length gs)) in *.
 set (v:=(0,G,oa,ob):lin3e257_budget.fields) in *.
 assert (Rm1:botRoom D v (q1-Z.to_nat (mg-536870912))) by (apply (botRoom_mono D v (lo+length gs-gapAdj fr (length gs)-Z.to_nat (mg-536870912)));[unfold q1;lia|exact Rm]).
 destruct (lin3xs6_z_f80_f31_ten.bottom_link1 mg D fr1 v q1 e1 R0 ltac:(unfold rOK in *;lia) L Bg Rm1 ltac:(unfold q1;lia) M1)
   as (o2 & l2 & e2 & q2 & Run2 & M2 & W2 & D2).
 rewrite Fr in M2. pose proof (botMg_bound v) as Bm.
 assert (R2:rOK (mg+botMg v)) by (unfold rOK in *;lia).
 assert (Jk:fK fr10<>KV) by (destruct fr10;try discriminate;congruence).
 destruct (lin3xs6_z_f80_f30_ten.loose_link (mg+botMg v) C (fK fr10) (fH fr10) q2 e2 g R2 ltac:(lia) Jk Band
   ltac:(unfold q1 in W2;lia) ltac:(unfold q1 in W2;lia) M2) as (o3 & l3 & e3 & Run3 & M3 & D3).
 destruct (loose_front fr10 (q2+C+1) Nv) as [Eq Eh]. rewrite Eq,Eh,Dg in M3.
 do 3 eexists. exists (mg+botMg v+1)%Z,(3+(q2+C+1)).
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run2 Run3))|].
 split;[unfold rOK in *;lia|]. split;[exact M3|]. split;[unfold q1 in W2;lia|]. split;[unfold q1 in W2;lia|].
 intro T. unfold singleton,loose. cbn [runsZ].
 change (runsB (Pnx D) None T) with T.
 rewrite trailRuns_cat,trailRuns_den,markers.
 change (trailRuns [G] (runsA D oa (runsB D ob ?X))) with (slotRuns D v X).
 rewrite D2. fold C. change (6*lin3e0_fastphi.LpF C)%N with (sixGap C). fold g.
 rewrite D3. reflexivity.
Qed.
