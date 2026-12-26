From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e565_seed lin3e566_weight lin3e570_row lin3e570_ready lin3e572_step lin3e582_flow lin3e572_depth lin3e583_depth lin3e583_pass lin3e614_save lin3e614_tower lin3e615_edit lin3e615_parent lin3e599_lift lin3e623_chain.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition callPlan C0 g send x v q p e dep P :=
 S q+2*duration dep<=limit x /\ exists z w,routeDepth x v q true p z /\
   routeAt (dP (desc x)) (rowIn (desc x) (base x) q) true p z false e w /\
   w<>[] /\ forall y,wideCredit P y ->
     plannedCalls dep C0 g (send y) (dP (desc x)) (rowIn (desc x) (base x)) (S q) (paidRows y w).
Theorem call_lift C0 g send i x y v :
 routeLink i x y -> routeFrom x i v ->
 exists u,routeFrom y i u /\ forall q p e dep P,
   callPlan C0 g send y u q p e dep P ->
   callPlan C0 g send x v (parentDate q) p e (S dep) P.
Proof.
 intros (D & E & H & B) T.
 destruct (route_successor _ _ _ _ _ _ _ _ D B T) as (u & U & V).
 exists u. split;[unfold routeFrom;rewrite E,H;exact U|].
 intros q p e dep P (Q & z & w & A & R & N & Grow).
 unfold routeDepth in A. rewrite E,H in A.
 destruct (V q true p z ltac:(lia) A) as (s & S0 & J).
 destruct B as (M & _ & _ & _ & _ & F & Y & _).
 split;[cbn [duration];unfold parentDate,thirdDate in *;lia|].
 destruct D as (I0 & L & K).
 assert (C:rowIn (desc y) (nextBase (desc x) (base x))=childClock (desc x) (base x)).
 { unfold rowIn,childClock,childTerm,nextBase. rewrite L,K. reflexivity. }
 rewrite E,I0,C in R,Grow.
 destruct (parent_receipt _ _ q _ p _ e _ M (fun l Z=>F l ltac:(lia)) J R)
    as (a & b & Z0 & W & O).
 exists a,b. split.
 - apply (route_join _ _ 0 (thirdDate q) 3 _ _ _ _ _ _ _ _ _ S0). exact Z0.
 - split;[exact W|]. split.
   + intro B. subst b. exact (N (eq_sym (proj2 (proj2 O)))).
   + intros t L0.
     replace (S (parentDate q)) with (thirdDate (S q)) by (unfold parentDate,thirdDate;lia).
     exact (add_caller dep C0 g (send t) (desc x) (base x) (S q) (paidRows t b) (paidRows t w) M (fun l Z=>F l ltac:(lia))
       (paid_parent _ _ _ _ _ t O N) (Grow t L0)).
Qed.
