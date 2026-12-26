(* lin3xs6_z_f57_rear: lin3f57_rear WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f57_rear. *)
From L3 Require lin3e20_zone lin3e318_three lin3e39_inst lin3e41_tow lin3e42_fast lin3e570_row lin3e659_bound lin3e663_drift lin3e665_align lin3e675_zero lin3e695_drop lin3e695_turn lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e725_tag lin3e729_caller lin3e735_read lin3e735_train lin3e9_unit lin3f10_guard lin3xs6_z_f10_guard lin3f26_generic lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3f56_lean lin3f56_rear lin3xs6_z_f56_rear lin3f56_shape lin3xs6_z_f56_shape.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e20_zone lin3e41_tow lin3e659_bound lin3e663_drift lin3e714_train lin3xs6_z_e714_train.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e695_drop lin3e39_inst lin3e318_three.
From L3 Require Import lin3e42_fast lin3f10_guard lin3xs6_z_f10_guard.
From L3 Require Import lin3e42_fast lin3e570_row lin3e714_train lin3xs6_z_e714_train lin3e725_tag.
From L3 Require Import lin3f26_generic.
From L3 Require Import lin3e41_tow lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard lin3e659_bound lin3e716_iter lin3e714_train lin3xs6_z_e714_train.
From L3 Require Import lin3e725_tag.
From L3 Require Import lin3e729_caller lin3f26_generic lin3f27_link lin3xs6_z_f27_link lin3f27_fold.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3f27_fold lin3e714_train lin3xs6_z_e714_train.
From L3 Require Import lin3e714_train lin3xs6_z_e714_train lin3f56_shape lin3xs6_z_f56_shape lin3e570_row lin3e695_drop lin3f27_link lin3xs6_z_f27_link lin3f26_generic lin3e659_bound lin3e729_caller lin3f56_rear lin3xs6_z_f56_rear lin3f56_lean lin3e716_iter lin3e318_three lin3e735_train lin3e735_read lin3e663_drift lin3e665_align lin3e675_zero lin3e695_turn lin3e725_tag.
From L3 Require Import lin3f57_rear.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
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
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA rearAfter lin3e653_start.horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend.
Local Open Scope nat_scope.
Definition rowPlain2 mg (w:rowD) fr lo hi : Prop :=
 let '(d,r,u,m,v):=w in let P:=dP d in
 v=returnFields d r u /\ rOK mg /\ rOK (mg+2) /\ RegA P /\ plainRow d r /\ (4*dM d<=4^Z.of_nat P)%Z /\
 linedUp d /\ 9<=u /\ (forall i,i<u -> rowFund d r i) /\ 64<=lo /\
 ((m=u /\ frontFits (afterGaps fr (u/2)) u /\ Z.to_nat (mg-536870912)+(Pnx P+37)<=lo+u/2 /\
   hi+(u/2+u/2+3*P+10)+3<=lin3e714_train.limit P)
  \/ (u<m /\ u mod 4<>0 /\ rapid d /\ clearOK d r u /\ shortKeep d r u (m-u) /\
      afterGaps fr (wideMarker d r (m-1))<>FV /\
      Z.to_nat (mg-536870912)+(Pnx P+37)<=lo+midLow d r u m /\ hi+rowGrow d r u m+3<=lin3e714_train.limit P)).
Lemma row_plain2 mg w fr lo hi : rowPlain2 mg w fr lo hi -> rowPlain mg w fr lo hi.
Proof.
 destruct w as [[[[d r] u] m] v].
 intros (E & R0 & R2 & R & A & M & Ln & U9 & Fund & Lo & [Q|(Um & Nz & Rp & Cl & Kp & Fr & Mid & Hi)]).
 - exact (conj E (conj R0 (conj R2 (conj R (conj A (conj M (conj Ln (conj U9 (conj Fund (conj Lo (or_introl Q))))))))))).
 - destruct (lean_triple d r u A Rp ltac:(lia) Cl) as (Hp & Hm & He).
   pose proof (guards_from_keep d r u (m-u) A Rp (marker_room d R M) ltac:(lia) (Fund (u-1) ltac:(lia)) Kp) as Gd.
   refine (conj E (conj R0 (conj R2 (conj R (conj A (conj M (conj Ln (conj U9 (conj Fund (conj Lo (or_intror _))))))))))).
   exact (conj Um (conj Nz (conj Hp (conj Hm (conj He (conj Gd (conj Fr (conj Mid Hi)))))))).
Qed.
