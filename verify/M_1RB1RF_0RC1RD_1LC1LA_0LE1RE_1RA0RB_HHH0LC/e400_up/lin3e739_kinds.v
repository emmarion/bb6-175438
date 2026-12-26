From L3 Require lin3e233_train lin3e292_choose lin3e366_train lin3e472_room lin3e584_plan lin3e605_split lin3e626_kind lin3e711_scale lin3e739_last lin3e739_merge.
From Coq Require Import Arith Lia ZArith NArith List.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e584_plan.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K altitude lin3e597_height.contactHeight lin3e476_step.reserve_at.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e681_scale.ceilingAt lin3e681_scale.leafAt lin3e197_guard.minGap lin3e91_chain.thrD lin3e606_gate.LevelInv lin3e605_dispatch.inRange.
Local Open Scope nat_scope.
Local Transparent lin3e681_scale.ceilingAt lin3e476_step.reserve_at.
From L3 Require Import lin3e626_kind lin3e233_train lin3e292_choose lin3e366_train.
Local Open Scope nat_scope.
Local Opaque lin3e653_site.selected lin3e654_focus.pinned suffix.
From L3 Require Import lin3e605_split lin3e472_room.
Local Open Scope nat_scope.
Local Opaque lin3e681_scale.ceilingAt lin3e681_scale.leafAt finalQ.
From L3 Require Import lin3e739_merge lin3e739_last lin3e711_scale.
Local Open Scope nat_scope.
Local Transparent finalQ.
Lemma start_width : Z.of_nat finalQ=262914490%Z.
Proof. unfold finalQ;rewrite N_nat_Z;reflexivity. Qed.
Local Opaque finalQ finalScale.
Lemma widths j e q rho digit :
 2<=j ->
 let s:=nextKind (Swept true) rho in let p:=nextSize (Swept true) j e rho in
 nextKind s digit=(if Nat.eqb rho 0 then PlainB else if Nat.even digit then PlainB else DeathTrain) /\
 nextSize s p q digit=j+e+q+(if Nat.eqb rho 0 then 2 else if Nat.eqb rho 1 then 0 else 1).
Proof.
 intro J. cbv zeta. unfold nextKind,nextSize,farSize,sizeD,z3,heightAt,widthAt.
 destruct (rho =? 0);destruct (rho =? 1);destruct (Nat.even digit);cbn [negb];split;try reflexivity;lia.
Qed.
Theorem suffix_cases rho digit :
 rearKind rho digit=(if Nat.eqb rho 0 then PlainB else if Nat.even digit then PlainB else DeathTrain) /\
 Z.of_nat (rearWidth rho digit)=(if Nat.eqb rho 0 then 1806025154 else if Nat.eqb rho 1 then 1806025152 else 1806025153)%Z.
Proof.
 destruct seven_scale as (E & _ & F).
 change (Z.of_nat (altitude 7 1)=514119005%Z) in E.
 change (Z.of_nat (S finalScale)=1028991657%Z) in F.
 pose proof start_width.
 destruct (widths finalQ (altitude 7 1) (S finalScale) rho digit ltac:(lia)) as [K W].
 split;[exact K|]. unfold rearWidth,firstWidth,firstKind. rewrite W.
 destruct (rho =? 0);destruct (rho =? 1);lia.
Qed.
