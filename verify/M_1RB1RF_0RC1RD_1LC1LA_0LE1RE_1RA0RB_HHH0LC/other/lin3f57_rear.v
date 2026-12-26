From L3 Require lin3e20_zone lin3e318_three lin3e39_inst lin3e41_tow lin3e42_fast lin3e570_row lin3e659_bound lin3e663_drift lin3e665_align lin3e675_zero lin3e695_drop lin3e695_turn lin3e714_train lin3e716_iter lin3e725_tag lin3e729_caller lin3e735_read lin3e735_train lin3e9_unit lin3f10_guard lin3f26_generic lin3f27_fold lin3f27_link lin3f56_lean lin3f56_rear lin3f56_shape.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e20_zone lin3e41_tow lin3e659_bound lin3e663_drift lin3e714_train.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e716_iter lin3e695_drop lin3e39_inst lin3e318_three.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e42_fast lin3f10_guard.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e42_fast lin3e570_row lin3e714_train lin3e725_tag.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3f26_generic.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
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
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
From L3 Require Import lin3f10_guard lin3e659_bound lin3e716_iter lin3e714_train.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA.
From L3 Require Import lin3e725_tag.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA rearAfter lin3e653_start.horizonX.
From L3 Require Import lin3e729_caller lin3f26_generic lin3f27_link lin3f27_fold.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3f27_link lin3f27_fold lin3e714_train.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend.
From L3 Require Import lin3e714_train lin3f56_shape lin3e570_row lin3e695_drop lin3f27_link lin3f26_generic lin3e659_bound lin3e729_caller lin3f56_rear lin3f56_lean lin3e716_iter lin3e318_three lin3e735_train lin3e735_read lin3e663_drift lin3e665_align lin3e675_zero lin3e695_turn lin3e725_tag.
Local Open Scope nat_scope.
Definition shortKeep d r u t :=
 (exists i,dlam d=lamT i) /\ durable d r u /\ fitsRow d r u (u/2) /\ forced d r u /\ markedFrom d r u /\
 forall a,a<t -> 0<wideMarker d r (u+a) /\ wideMarker d r (u+a)+2<=savedCount d r u (u/2) a.
Lemma guards_from_keep d r u t :
 plainRow d r -> rapid d -> (dM d<=AP (dP d))%Z -> 0<u -> rowFund d r (u-1) ->
 shortKeep d r u t -> row_guards d r u (u/2) t.
Proof.
 intros A Rp M U F ([i Li] & Du & Fi & Fo & Mk & Hs) a T. cbv zeta.
 destruct (Hs a T) as [H0 H2]. split;[exact H0|]. split;[exact H2|].
 split;[exact (keep_later d r u (u/2) i (proj1 A) Li Rp Du ltac:(pose proof (Nat.Div0.mul_div_le u 2);lia) Fi Fo Mk a)|].
 destruct a as [|a];cbn [savedCount].
 - rewrite Nat.add_0_r. exact (original_prices d r u A U M F).
 - replace (u+S a) with (S (u+a)) by lia. exact (emitted_tags d r (u+a) A).
Qed.
Definition rowPlain2 mg (w:rowD) fr lo hi : Prop :=
 let '(d,r,u,m,v):=w in let P:=dP d in
 v=returnFields d r u /\ rOK mg /\ rOK (mg+2) /\ RegA P /\ plainRow d r /\ (4*dM d<=4^Z.of_nat P)%Z /\
 linedUp d /\ 9<=u /\ (forall i,i<u -> rowFund d r i) /\ 64<=lo /\
 ((m=u /\ frontFits (afterGaps fr (u/2)) u /\ Pnx P+37<=lo+u/2 /\
   hi+(u/2+u/2+3*P+10)+3<=lin3e714_train.limit P)
  \/ (u<m /\ u mod 4<>0 /\ rapid d /\ clearOK d r u /\ shortKeep d r u (m-u) /\
      afterGaps fr (wideMarker d r (m-1))<>FV /\
      Pnx P+37<=lo+midLow d r u m /\ hi+rowGrow d r u m+3<=lin3e714_train.limit P)).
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
