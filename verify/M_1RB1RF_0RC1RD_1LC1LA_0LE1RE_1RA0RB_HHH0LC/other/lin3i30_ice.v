From BusyCoq Require BB62.
From L3 Require lin3f29_edge lin3f29_tail lin3i14_e626_kind lin3i14_e756_wide lin3i14_f29_tail lin3i14_i13_tail.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e584_plan lin3e584_row lin3e756_wide lin3e626_kind lin3b2_rle lin3e605_split.
Import ListNotations.
From Coq Require Import String.
From L3 Require Import lin3e690_price.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition iceDigit (r0:nat) : nat := if Nat.eqb r0 1 then 2 else 0.
Theorem ice_stable_orig u r0 k z (R:list run) :
 1<=u -> k=z+7 -> lin3i14_f29_tail.stableTail true u r0 k z R ->
 lin3f29_tail.stableTail true (S u) (iceDigit r0) k z R.
Proof.
 intros U K St.
 destruct (lin3i14_i13_tail.tail_pinned true u r0 k z R K St) as (rho & Lo & Sz & Eq).
 cbv zeta in Sz,Eq.
 unfold lin3f29_tail.stableTail. replace (k-7-z) with 0 by lia. replace (S z+0) with (S z) by lia. cbv zeta.
 cbn [lin3f29_edge.fromStart].
 revert Sz Eq.
 generalize (S (Pnx (dP (lin3e584_row.profile k (S z))))) (lin3e584_plan.altitude k (S z)). intros q e.
 set (s:=lin3i14_e626_kind.nextKind (lin3e626_kind.Swept true) r0).
 set (p:=lin3i14_e626_kind.nextSize (lin3e626_kind.Swept true) u e r0).
 assert (S1:(s=lin3e626_kind.FrozenV /\ p=S (u-1+S e) /\ iceDigit r0=2) \/
            (s=lin3e626_kind.DeathTrain /\ p=u-1+S e /\ iceDigit r0=0)).
 { unfold s,p,iceDigit,lin3i14_e626_kind.nextKind,lin3i14_e626_kind.nextSize,lin3e605_split.farSize. cbv zeta.
   destruct (Nat.eqb r0 1);[left|right];repeat split;reflexivity. }
 clearbody s p. intros Sz Eq. exists s,p,rho. split;[exact Lo|].
 destruct S1 as [(-> & -> & ->)|(-> & -> & ->)].
 - split.
   + split;[exact Sz|]. split;[reflexivity|].
     unfold lin3e626_kind.nextSize,lin3e605_split.farSize. cbn [Nat.eqb]. cbv zeta. clear - U. lia.
   + cbn [lin3i14_e626_kind.nextKind lin3i14_e626_kind.nextSize] in Eq.
     cbn [lin3e626_kind.nextKind lin3e626_kind.nextSize]. destruct (Nat.even rho);exact Eq.
 - split.
   + split;[exact Sz|]. split;[reflexivity|].
     unfold lin3e626_kind.nextSize,lin3e605_split.farSize. cbn [Nat.eqb]. cbv zeta. clear - U. lia.
   + cbn [lin3i14_e626_kind.nextKind lin3i14_e626_kind.nextSize] in Eq.
     cbn [lin3e626_kind.nextKind lin3e626_kind.nextSize]. exact Eq.
Qed.
Lemma ice_positive n u g r z (src:Q*tape) :
 lin3i14_e756_wide.Wide n true u g r z lin3e756_wide.Inner src -> 1<=u.
Proof.
 intros [_ (_ & _ & Af & _)].
 unfold lin3e690_price.affordable,lin3e690_price.lowAt in Af. clear - Af. lia.
Qed.
