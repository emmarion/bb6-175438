From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e565_seed lin3e566_weight lin3e570_row lin3e570_ready lin3e572_step lin3e582_flow lin3e572_depth lin3e583_chain lin3e583_depth lin3e583_pass.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition pendingReturn x v q p e :=
 q<limit x /\ exists z w,routeDepth x v q true p z /\
   routeAt (dP (desc x)) (rowIn (desc x) (base x) q) true p z false e w.
Definition parentDate q := thirdDate q+3.
Theorem pending_lift i x y v :
 routeLink i x y -> routeFrom x i v ->
 exists u,routeFrom y i u /\ forall q p e,
   pendingReturn y u q p e -> pendingReturn x v (parentDate q) p e.
Proof.
 intros (D & E & H & B) T.
 destruct (route_successor _ _ _ _ _ _ _ _ D B T) as (u & U & V).
 exists u. split;[unfold routeFrom;rewrite E,H;exact U|].
 intros q p e (Q & z & w & A & R).
 unfold routeDepth in A. rewrite E,H in A.
 destruct (V q true p z ltac:(lia) A) as (s & S0 & J).
 destruct B as (M & _ & _ & _ & _ & F & Y & _).
 split;[unfold parentDate,thirdDate in *;lia|].
 destruct D as (P & L & K).
 assert (C:rowIn (desc y) (nextBase (desc x) (base x))=childClock (desc x) (base x)).
 { unfold rowIn,childClock,childTerm,nextBase. rewrite L,K. reflexivity. }
 rewrite E,P,C in R.
 destruct (upper_receipt _ _ q _ p _ e _ M (fun l I0=>F l ltac:(lia)) J R)
    as (a & b & Z0 & W & _).
 exists a,b. split;[|exact W].
 apply (route_join _ _ 0 (thirdDate q) 3 _ _ _ _ _ _ _ _ _ S0). exact Z0.
Qed.
