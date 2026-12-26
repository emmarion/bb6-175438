From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e39_inst lin3e573_order lin3e9_unit lin3e653_find lin3e659_bound lin3e663_rate.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition forced d r u :=
 (AP (dP d)<valueAt d r u (wideMarker d r u))%Z.
Lemma reached_bar d r u j :
 j<=u/2 -> (AP (dP d)<valueAt d r u j)%Z ->
 forced d r u /\ wideMarker d r u<=j.
Proof.
 intros J X. destruct (boundary_spec (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2))
  as (L & E & Good). fold (wideMarker d r u) in L,E,Good.
 assert (M:wideMarker d r u<=j).
 { destruct (le_dec (wideMarker d r u) j);[assumption|].
   pose proof (Good j ltac:(lia)) as H. apply Z.leb_le in H. lia. }
 split;[|exact M]. unfold forced.
 destruct E as [E|E];[replace (wideMarker d r u) with j by lia;exact X|apply Z.leb_gt;exact E].
Qed.
Theorem next_bar d r u i :
 LvD d -> (0<=capital d r)%Z -> dlam d=lamT i -> forced d r u ->
 forced d r (S u) /\ wideMarker d r (S u)<=wideMarker d r u-retreat i.
Proof.
 intros D B L X.
 pose proof (proj1 (boundary_spec (fun j=>(valueAt d r u j<=?AP (dP d))%Z) (u/2))) as M.
 fold (wideMarker d r u) in M. pose proof (Nat.Div0.mul_div_le u 2).
 apply reached_bar;[pose proof (Nat.Div0.div_le_mono u (S u) 2 ltac:(lia));lia|].
 exact (Z.lt_le_trans _ _ _ X (advance_money d r u (wideMarker d r u) i D B L ltac:(lia))).
Qed.
Theorem drift d r u i t :
 LvD d -> (0<=capital d r)%Z -> dlam d=lamT i -> forced d r u ->
 forced d r (u+t) /\ wideMarker d r (u+t)<=wideMarker d r u-t*retreat i.
Proof.
 intros D B L X. induction t as [|t [F T]].
 - rewrite Nat.add_0_r,Nat.mul_0_l,Nat.sub_0_r. exact (conj X (le_n _)).
 - rewrite Nat.add_succ_r,Nat.mul_succ_l.
   destruct (next_bar _ _ _ _ D B L F) as [G V]. split;[exact G|lia].
Qed.
