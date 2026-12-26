From L3 Require lin3e20_zone lin3e626_kind lin3e739_kinds lin3e739_last lin3e739_merge lin3e740_depth lin3e740_train lin3e741_ready lin3e741_train.
From Coq Require Import Arith Lia ZArith NArith List.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K lin3e584_plan.altitude lin3e597_height.contactHeight lin3e476_step.reserve_at.
Local Open Scope nat_scope.
Local Opaque lin3e681_scale.leafAt lin3e683_fold.countItems lin3e605_dispatch.inRange lin3e573_guard.nextHeight.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e136_foldv.vsweepV lin3e608_fold.mass lin3e683_rank.rank lin3e684_fund.longReserve lin3e502_close.reserve_fits.
From L3 Require Import lin3e626_kind.
Local Open Scope nat_scope.
Local Opaque lin3e606_gate.LevelInv lin3e618_gap.entryGap suffix.
Local Open Scope nat_scope.
Local Transparent lin3e684_fund.longReserve lin3e502_close.reserve_fits.
From L3 Require Import lin3e740_train.
Local Open Scope nat_scope.
Local Transparent lin3e136_foldv.vsweepV lin3e683_rank.rank.
From L3 Require Import lin3e739_kinds lin3e739_merge lin3e739_last.
Local Open Scope nat_scope.
Local Opaque lin3e739_loose.atRear atSuffix rearWidth rearKind rearDigit lin3e686_select.startDepth.
From L3 Require Import lin3e740_depth lin3e741_train lin3e741_ready.
Local Open Scope nat_scope.
Local Opaque finalScale suffix creditEight.
Definition asFrozen rho digit := (Nat.eqb rho 0 || Nat.even digit)%bool.
Definition eightSize rho digit :=
 let p:=rearWidth rho digit in
 if asFrozen rho digit then bareEnd atSuffix p else endSize atSuffix p.
Lemma eight_sizes rho digit :
 let p:=rearWidth rho digit in let t:=asFrozen rho digit in
 rearKind rho digit=(if t then PlainB else DeathTrain) /\
 trainRoom (PEof finalScale) atSuffix p /\ eightBand (eightSize rho digit).
Proof.
 intros p t. destruct (suffix_cases rho digit) as (K & W).
 pose proof last_size. unfold eightBand,eightSize,t,asFrozen,bareEnd,endSize.
 fold p in W|-*. split.
 - rewrite K. destruct (rho =? 0),(Nat.even digit);reflexivity.
 - split;[apply room_tail|];destruct (rho =? 0),(rho =? 1),(Nat.even digit);cbn [orb];lia.
Qed.
