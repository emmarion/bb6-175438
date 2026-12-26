From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e42_fast lin3e570_chain lin3e572_step lin3e570_ready lin3e566_stream lin3e566_weight lin3e565_seed lin3e566_core lin3e570_row lin3e572_depth lin3e582_flow lin3e583_pass lin3e583_lift lin3e583_block lin3e583_depth lin3e599_lift.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma drive_receipt d r h z p t e v :
 RegA (dP d) -> (forall l,l<=S h -> routePaid d r l) -> overRow d r h z t ->
 routeAt (Pnx (dP d)) (childClock d r h) false p t true e v ->
 exists s w,routeActions (dP d) (rowIn d r) (thirdDate h) 3 false p z false p s /\
   routeAt (dP d) (rowIn d r (thirdDate h+3)) false p s true e w /\ List.tl w=v.
Proof.
 intros R F T V. unfold overRow in T.
 replace (thirdDate h) with (localDate (S h)) in * by (unfold thirdDate,localDate;lia).
 rewrite <-(route_sent d r h R F) in V.
 destruct (route_four_detail d r (localDate (S h)) (rowGap d r h) z false p t true e v R
   ltac:(unfold localDate;symmetry;apply (Nat.mod_unique _ _ (2+h));lia)
   (route_gate d r h R (F h ltac:(lia)) (F (S h) ltac:(lia))) T V) as (w & s & A & B & E & _).
 exists s,w. auto.
Qed.
Definition pendingDrive x v q p e :=
 q<limit x /\ exists z w,routeDepth x v q false p z /\
   routeAt (dP (desc x)) (rowIn (desc x) (base x) q) false p z true e w.
Theorem drive_lift i x y v :
 routeLink i x y -> routeFrom x i v ->
 exists u,routeFrom y i u /\ forall q p e,
   pendingDrive y u q p e -> pendingDrive x v (parentDate q) p e.
Proof.
 intros (D & E & H & B) T.
 destruct (route_successor _ _ _ _ _ _ _ _ D B T) as (u & U & V).
 exists u. split;[unfold routeFrom;rewrite E,H;exact U|].
 intros q p e (Q & z & w & A & R).
 unfold routeDepth in A. rewrite E,H in A.
 destruct (V q false p z ltac:(lia) A) as (s & S0 & J).
 destruct B as (M & _ & _ & _ & _ & F & Y & _).
 split;[unfold parentDate,thirdDate in *;lia|].
 destruct D as (P & L & K).
 assert (C:rowIn (desc y) (nextBase (desc x) (base x))=childClock (desc x) (base x)).
 { unfold rowIn,childClock,childTerm,nextBase. rewrite L,K. reflexivity. }
 rewrite E,P,C in R.
 destruct (drive_receipt _ _ q _ p _ e _ M (fun l I0=>F l ltac:(lia)) J R)
    as (a & b & Z0 & W & _).
 exists a,b. split;[|exact W].
 apply (route_join _ _ 0 (thirdDate q) 3 _ _ _ _ _ _ _ _ _ S0). exact Z0.
Qed.
Theorem drive_projection I (rows:nat->rowData) depth v :
 (forall j,j<depth -> routeLink I (rows j) (rows (S j))) ->
 routeFrom (rows 0) I v ->
 exists u,routeFrom (rows depth) I u /\ forall q p e,
 pendingDrive (rows depth) u q p e ->
 pendingDrive (rows 0) v (Nat.iter depth parentDate q) p e.
Proof.
 intros L T. induction depth as [|d IH].
 - exists v. split;[exact T|]. intros q p e H. exact H.
 - destruct (IH (fun j J=>L j ltac:(lia))) as (u & U & P).
   destruct (drive_lift _ _ _ _ (L d ltac:(lia)) U) as (y & Y & B).
   exists y. split;[exact Y|]. intros q p e A.
   assert (E:Nat.iter (S d) parentDate q=Nat.iter d parentDate (parentDate q)).
   { clear. induction d as [|d IH];[reflexivity|]. exact (f_equal parentDate IH). }
   rewrite E. exact (P _ _ _ (B _ _ _ A)).
Qed.
