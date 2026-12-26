From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e42_fast lin3e537_cross lin3e521_scale lin3e565_seed lin3e566_weight lin3e570_row lin3e570_ready lin3e570_chain lin3e572_start lin3e572_step lin3e583_pass lin3e572_depth lin3e583_block lin3e583_chain lin3e583_four lin3e583_five lin3e583_nine.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition routeGuard d r i n m p :=
 RegA (dP d) /\ spacing (dP d) p /\ p+6<=PEof (dP d) /\
 loneAdmission d r /\ initialBill d r /\
 (forall l,l<=m -> routePaid d r l) /\ thirdDate m<=n /\ dvHeight (dP d) p+3<=i.
Definition routePrefix d r p v f s e u m :=
 forall q b g t,q<=m -> routeActions (dP f) (rowIn f s) 0 q false e (singleton (dP f) u) b g t ->
 exists w,routeActions (dP d) (rowIn d r) 0 (thirdDate q) false p (singleton (dP d) v) b g w /\
   overRow d r q w t.
Theorem route_successor d f r i n m p v :
 nextRow d f -> routeGuard d r i n m p -> routeStart d r i n p v ->
 exists u,routeStart f (nextBase d r) i m (dvHeight (dP d) p) u /\
    routePrefix d r p v f (nextBase d r) (dvHeight (dP d) p) u m.
Proof.
 intros (P & L & K) (R & S0 & H & A & F & B & J & Cap) T.
 destruct (route_nine d r i n p v R S0 H A F (B 0 ltac:(lia)) ltac:(unfold thirdDate in J;lia) Cap T)
   as (z & u & N & D & V).
 assert (E:rowIn f (nextBase d r)=childClock d r).
 { unfold rowIn,childClock,childTerm,nextBase. rewrite L,K. reflexivity. }
 exists u. split.
 - unfold routeStart. rewrite P,E. split;[exact N|].
   exact (route_child d r i n m 0 false (dvHeight (dP d) p) z _ R J B D
     (route_next _ _ _ _ _ _ _ _ _ _ _ _ (proj2 T) V)).
 - unfold routePrefix. rewrite P,E. intros q b g t U W.
   destruct (route_chain d r 0 q z _ _ _ _ _ _ R (fun l I0=>B l ltac:(lia)) D W) as (w & Y & Z0).
   exists w. split;[|exact Z0].
   exact (route_join _ _ 0 9 (4*q) _ _ _ _ _ _ _ _ _ V Y).
Qed.
Definition routeFrom x i := routeStart (desc x) (base x) i (limit x) (height x).
Definition routeDepth x v q b g t :=
 routeActions (dP (desc x)) (rowIn (desc x) (base x)) 0 q false (height x)
   (singleton (dP (desc x)) v) b g t.
Definition routeLink i x y :=
 let d:=desc x in
 nextRow d (desc y) /\ base y=nextBase d (base x) /\ height y=dvHeight (dP d) (height x) /\
 routeGuard d (base x) i (limit x) (limit y) (height x).
Definition routeProjects depth x v y u :=
 forall q b g t,q<=limit y -> routeDepth y u q b g t ->
 let h:=Nat.iter depth thirdDate q in
 h<=limit x /\ exists w,routeDepth x v h b g w /\ skipn depth w=t.
Lemma route_projection_one i x y v :
 routeLink i x y -> routeFrom x i v ->
 exists u,routeFrom y i u /\ routeProjects 1 x v y u.
Proof.
 intros (D & E & H & B) T.
 destruct (route_successor _ _ _ _ _ _ _ _ D B T) as (u & U & V).
 exists u. split.
 - unfold routeFrom. rewrite E,H. exact U.
 - intros q b g t L A h. unfold routeDepth in A. rewrite E,H in A.
   destruct (V q b g t L A) as (w & W & _ & _ & R).
   split;[|exists w;exact (conj W R)].
   pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 B))))))) as G.
   change (thirdDate q<=limit x). unfold thirdDate in *. lia.
Qed.
Theorem route_projection i (rows:nat->rowData) depth v :
 (forall j,j<depth -> routeLink i (rows j) (rows (S j))) ->
 routeFrom (rows 0) i v ->
 exists u,routeFrom (rows depth) i u /\ routeProjects depth (rows 0) v (rows depth) u.
Proof.
 intros L T. induction depth as [|depth IH].
 - exists v. split;[exact T|]. intros q b g t Q A h. exact (conj Q (ex_intro _ t (conj A eq_refl))).
 - destruct (IH (fun j J=>L j ltac:(lia))) as (u & U & P).
   destruct (route_projection_one _ _ _ _ (L depth ltac:(lia)) U) as (y & Y & B).
   exists y. split;[exact Y|]. intros q b g t Q A h.
   destruct (B q b g t Q A) as (J & w & W & E).
   destruct (P (thirdDate q) b g w J W) as (F & z & Z0 & K).
   assert (I0:h=Nat.iter depth thirdDate (thirdDate q)).
   { unfold h. clear. induction depth as [|depth IH];[reflexivity|]. exact (f_equal thirdDate IH). }
   rewrite I0. split;[exact F|]. exists z. split;[exact Z0|].
   rewrite <-E,<-K. clear. revert z. induction depth as [|depth IH];intros [|a z];try reflexivity. apply IH.
Qed.
