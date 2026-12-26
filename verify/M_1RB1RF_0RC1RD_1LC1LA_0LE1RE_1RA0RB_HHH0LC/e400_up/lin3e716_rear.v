From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e34_tr lin3e41_tow lin3e108_end lin3e227_upper lin3e323_base lin3e525_tick lin3e530_ledger lin3e573_order lin3e594_prefix lin3e659_bound lin3e661_place lin3e664_solid lin3e672_lean lin3e678_scale.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker valueAt dropScale tollL.
Definition kept d r u m R w B :=
 intact d r u m /\ runsZ (dP d) w R=trailRuns (passGaps d r u m) B.
Definition remainderAt d r u m j B :=
 trailRuns (skipn j (passGaps d r u m)) B.
Lemma cut_kept d r u m R w B j :
 kept d r u m R w B -> j<=m ->
 runsZ (dP d) w R=runsZ (dP d) [(passGaps d r u j,None,None)]
   (remainderAt d r u m j B).
Proof.
 intros [I E] J. unfold remainderAt. rewrite E. cbn [runsZ runsA runsB].
 rewrite <-(proj2 (take_intact _ _ _ _ _ J I)),<-split_trail,firstn_skipn. reflexivity.
Qed.
Definition paidRear d r u h B :=
 let P:=dP d in
 trailRuns [sixGap P] (runsA P (Some (Z.to_N (valueAt d r u h-tollL P))) B).
Definition leanRear d r u h K B :=
 trailRuns [sixGap (dP d)] (behindLean d r u h K B).
Local Transparent valueAt.
Lemma keep_paid d r u h R :
 intact d r (S u) h ->
 kept d r (S u) h R [installed d r u h] (paidRear d r u h R).
Proof.
 intro I. split;[exact I|]. unfold installed,passGaps,saved,ledger,tagged,paidRear.
 replace (S u-1) with u by lia. cbn [lvOf runsZ]. rewrite split_trail. reflexivity.
Qed.
Lemma keep_lean d r u h K R :
 intact d r (S u) h ->
 kept d r (S u) h (behindLean d r u h K R) (afterLean d r u h)
   (leanRear d r u h K R).
Proof.
 intro I. split;[exact I|]. unfold afterLean. cbn [runsZ]. rewrite split_trail. reflexivity.
Qed.
Definition fall d x := dropScale (dcl d) (UKg (dP d)-x).
Definition putRear d r u m B :=
 let h:=wideMarker d r u in let x:=valueAt d r u h in
 if Z.leb (tollL (dP d)) x then paidRear d r u h (remainderAt d r u m h B)
 else leanRear d r u h (fall d x) (remainderAt d r u m (S h) B).
