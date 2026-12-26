(* lin3xs6_z_f56_rear: lin3f56_rear WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f56_rear. *)
From L3 Require lin3e20_zone lin3e41_tow lin3e42_fast lin3e570_row lin3e659_bound lin3e695_drop lin3e714_train lin3xs6_z_e714_train lin3e725_tag lin3e729_caller lin3f10_guard lin3xs6_z_f10_guard lin3f26_generic lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3f55_rows lin3xs6_z_f55_rows lin3f56_shape lin3xs6_z_f56_shape.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e659_bound lin3e714_train lin3xs6_z_e714_train.
Import ListNotations.
From L3 Require Import lin3e695_drop.
From L3 Require Import lin3e42_fast lin3f10_guard lin3xs6_z_f10_guard.
From L3 Require Import lin3e42_fast lin3e570_row lin3e714_train lin3xs6_z_e714_train lin3e725_tag.
From L3 Require Import lin3f26_generic.
From L3 Require Import lin3e41_tow lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard lin3e659_bound lin3e714_train lin3xs6_z_e714_train.
From L3 Require Import lin3e725_tag.
From L3 Require Import lin3e729_caller lin3f26_generic lin3f27_link lin3xs6_z_f27_link lin3f27_fold.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3f27_fold lin3e714_train lin3xs6_z_e714_train.
From L3 Require Import lin3e714_train lin3xs6_z_e714_train lin3f55_rows lin3xs6_z_f55_rows lin3f56_shape lin3xs6_z_f56_shape lin3e570_row lin3e725_tag lin3e695_drop lin3f27_link lin3xs6_z_f27_link lin3f26_generic lin3e659_bound lin3e729_caller.
From L3 Require Import lin3f56_rear.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e716_iter.rearAfter lin3e653_start.horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend.
Local Open Scope nat_scope.
Definition rowPlain mg (w:rowD) fr lo hi : Prop :=
 let '(d,r,u,m,v):=w in let P:=dP d in
 v=returnFields d r u /\ rOK mg /\ rOK (mg+2) /\ RegA P /\ plainRow d r /\ (4*dM d<=4^Z.of_nat P)%Z /\
 linedUp d /\ 9<=u /\ (forall i,i<u -> rowFund d r i) /\ 64<=lo /\
 ((m=u /\ frontFits (afterGaps fr (u/2)) u /\ Z.to_nat (mg-536870912)+(Pnx P+37)<=lo+u/2 /\
   hi+(u/2+u/2+3*P+10)+3<=lin3e714_train.limit P)
  \/ (u<m /\ u mod 4<>0 /\ paidOK d r u /\ midOK d r u /\ leanOK d r u /\
      row_guards d r u (u/2) (m-u) /\ afterGaps fr (wideMarker d r (m-1))<>FV /\
      Z.to_nat (mg-536870912)+(Pnx P+37)<=lo+midLow d r u m /\ hi+rowGrow d r u m+3<=lin3e714_train.limit P)).
Lemma row_plain mg d r u m v fr lo hi :
 rowPlain mg (d,r,u,m,v) fr lo hi -> rowGuard2 mg d r u m v fr lo hi.
Proof.
 intros (-> & R0 & R2 & R & A & M & Ln & U9 & Fund & Lo & [(-> & Fr & Mid & Hi)|(Um & Nz & Hp & Hm & He & Gd & Fr & Mid & Hi)]).
 - exact (quiet_guard mg d r u fr lo hi R0 R2 R A M Ln U9 Fund Fr Lo Mid Hi).
 - exact (lean_guard mg d r u m fr lo hi R0 R2 R A M Ln U9 Um Fund Nz Hp Hm He Gd Fr Lo Mid Hi).
Qed.
