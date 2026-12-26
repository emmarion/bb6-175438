From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e17_any.
Import ListNotations.
From L3 Require Import lin3e213_contact lin3e216_room lin3e218_return lin3e221_loop lin3e224_guard lin3e224_cross lin3e225_short lin3e225_born lin3e225_path lin3e226_train lin3e226_descent lin3e226_space lin3e226_exit lin3e231_size lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma stop_limit n d y A t c :
 let ka:=level n in let q:=qHigh ka in let p:=childP n in
 upperOK ka d -> (Z.of_nat y<=120*p4 (depth n))%Z ->
 collisionData q (upperDebt ka d y) (upperMass ka d y) p A t c ->
 (Z.of_nat (3+t)<=256*p4 q+3)%Z.
Proof.
 intros ka q p H Y C.
 pose proof (counter_stop _ _ _ _ _ _ _ C) as T.
 pose proof (exit_scale n) as (_ & E & _). fold ka q p in E.
 pose proof (compare_p4 (depth n) q ltac:(unfold p,childP in E;lia)).
 pose proof (incoming_limit ka d y ltac:(unfold ka,level;lia) H ltac:(fold q;lia)) as Z0.
 fold q in Z0. lia.
Qed.
Theorem bounded_exit n D W g :
 let q:=qHigh (level n) in let p:=childP n in let e:=exitSize n in
 let E:=trainResult q p (value q D) in
 (p4 q<=2*D /\ 2*D<3*p4 q)%Z ->
 length W=S q -> (Ew W=4*value q D+4)%Z ->
 (32*p4 e<=Z.of_nat g)%Z ->
 forall l m r, (Z.of_nat m<=256*p4 q+3)%Z -> exists y b,
 highReturn p l m W g r -[tm]->+ stackExit n l y b r /\
 (p4 e<=Z.of_nat y<=16*p4 e)%Z /\ Z.of_nat b=(Z.of_nat g-exitCost e E)%Z /\
 (16*p4 e<=Z.of_nat b)%Z.
Proof.
 intros q p e E R L V G l m r M.
 pose proof (parent_range n D R) as H.
 destruct (parent_train _ _ _ _ H L V) as (X & k & LX & EX & T).
 pose proof (train_floor _ _ _ H) as F.
 assert (Q:5<=e) by (unfold e,exitSize,trainExit;pose proof (proj1 (exit_scale n));lia).
 destruct (train_descent e E X g Q LX EX F G l (3*k+m) r) as (y & b & A & Y & U & B).
 assert (J:10<=p<=q) by (destruct H as (I & J & _);fold q p in I,J;lia).
 pose proof (token_bound q p W m X (3*k+m) J L LX M (fun l r=>T l m r)) as Z0.
 rewrite EX in Z0. fold e E in Z0.
 exists y,b. split. 2:{ split;[split;[exact U|rewrite Y;exact Z0]|exact B]. }
 exact (evstep_progress_trans _ _ _ _ (T l m ([S0]^^g *> r)) A).
Qed.
