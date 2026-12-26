From L3 Require lin3e233_train lin3e366_train lin3i14_f29_tail lin3i14_i13_tail.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e584_plan lin3e584_row lin3e626_kind lin3i14_e626_kind lin3b2_rle lin3e292_choose lin3e605_split.
Import ListNotations.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem ice_rear_any u r0 k z (R:list run) :
 1<=u -> k=z+7 -> lin3i14_f29_tail.stableTail true u r0 k z R ->
 let q:=S (Pnx (dP (lin3e584_row.profile k (S z)))) in let e:=lin3e584_plan.altitude k (S z) in
 exists p, u+e+q+2<=p<=u+e+q+3 /\
  (lin3e626_kind.suffix lin3e626_kind.PlainB p=den R 0inf \/
   lin3e626_kind.suffix lin3e626_kind.DeathTrain p=den R 0inf).
Proof.
 intros U K St q e.
 destruct (lin3i14_i13_tail.tail_pinned true u r0 k z R K St) as (rho & _ & _ & Eq).
 cbv zeta in Eq. fold q e in Eq. revert Eq. generalize q e. clear q e. intros q e.
 set (s:=lin3i14_e626_kind.nextKind (lin3e626_kind.Swept true) r0).
 set (p:=lin3i14_e626_kind.nextSize (lin3e626_kind.Swept true) u e r0).
 assert (S1:(s=lin3e626_kind.FrozenV /\ p=S (u-1+S e)) \/ (s=lin3e626_kind.DeathTrain /\ p=u-1+S e)).
 { unfold s,p,lin3i14_e626_kind.nextKind,lin3i14_e626_kind.nextSize,lin3e605_split.farSize. cbv zeta.
   destruct (Nat.eqb r0 1);[left|right];split;reflexivity. }
 clearbody s p. destruct S1 as [[-> ->]|[-> ->]];intro Eq.
 - cbn [lin3i14_e626_kind.nextKind lin3i14_e626_kind.nextSize] in Eq. cbv zeta in Eq.
   destruct (Nat.even rho);cbn [negb] in Eq.
   + eexists. split;[|left;exact Eq]. unfold lin3e292_choose.heightAt,lin3e292_choose.widthAt. lia.
   + eexists. split;[|right;exact Eq]. unfold lin3e292_choose.heightAt,lin3e292_choose.widthAt. lia.
 - cbn [lin3i14_e626_kind.nextKind lin3i14_e626_kind.nextSize] in Eq.
   eexists. split;[|left;exact Eq]. unfold lin3e366_train.sizeD,lin3e233_train.z3. lia.
Qed.
