From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e42_fast lin3e521_scale lin3e570_row lin3e566_core lin3e572_step lin3e582_route lin3e576_mixed lin3e572_depth lin3e583_depth lin3e577_depth lin3e573_scan lin3e579_compact lin3e581_tests lin3e573_land lin3e573_order.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma allows_route d x g : allows d x g -> route (dP d) x g.
Proof.
 intros (f & _ & E & _ & _ & _ & _ & _ & _ & H).
 rewrite <-E. exact (old_route _ _ _ H).
Qed.
Theorem prior_link i x y : wideLink i x y -> routeLink i x y.
Proof.
 intros (P & L & K & R & S0 & H & A & (B & D & Y) & F & J).
 split;[exact P|]. split;[exact L|]. split;[exact K|]. split;[exact R|].
 split;[exact S0|]. split;[exact H|]. split;[exact A|].
 split;[exact (conj B (conj (allows_route _ _ _ D) Y))|].
 split;[|exact J]. intros l U. destruct (F l U) as [W T].
 exact (conj W (allows_route _ _ _ T)).
Qed.
Definition numericLink I x y :=
 let d:=desc x in let p:=height x in let r:=base x in let m:=limit y in
 nextRow d (desc y) /\ base y=nextBase d r /\ height y=dvHeight (dP d) p /\
 LvD d /\ RegA (dP d) /\ (0<=capital d r)%Z /\
 roomFor d p I (limit x) m /\ fundedTests d r m.
Theorem numeric_link I x y : numericLink I x y -> routeLink I x y.
Proof.
 intros (P & E & V & D & R & B & (S0 & H & J & Cap) & Y & T & A).
 set (d:=desc x) in *. set (r:=base x) in *. set (m:=limit y) in *.
 assert (F:forall u,u<=maxAge m -> rowFund d r u).
 { intros u U. exact (fund_range d r m u D R B Y U (T u U)). }
 split;[exact P|]. split;[exact E|]. split;[exact V|]. split;[exact R|].
 split;[exact S0|]. split;[exact H|].
 split;[exact (proj1 (lone_funded d r) (F 0 (Nat.le_0_l _)))|]. split.
 - split;[intros u U;apply F;unfold maxAge;lia|].
   pose proof (row_hit d r 1 R B (fun h U=>F h ltac:(unfold maxAge;lia))) as Q.
   split;[|exact (proj2 Q)].
   exact (accepted_route (dP d) _ _ Q (A 0 ltac:(lia))).
 - split;[|exact (conj J Cap)].
   intros l L. split.
   + intros u U. apply F. unfold localDate,maxAge in *;lia.
   + pose proof (row_hit d r (localDate l) R B (fun h U=>F h ltac:(unfold maxAge,localDate in *;lia))) as Q.
     pose proof (A (S l) ltac:(lia)) as W.
     replace (1+4*S l) with (localDate l) in W by (unfold localDate;lia).
     exact (accepted_route (dP d) _ _ Q W).
Qed.
