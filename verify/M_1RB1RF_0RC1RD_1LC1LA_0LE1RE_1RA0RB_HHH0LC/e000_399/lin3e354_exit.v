From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e17_any.
Import ListNotations.
From L3 Require Import lin3e213_contact lin3e213_train lin3e221_loop lin3e224_cross lin3d0_closure lin3e225_path lin3e226_train lin3e226_descent lin3e226_space lin3e107_cfold lin3e231_size lin3e351_mass lin3e233_pass lin3e226_exit lin3e354_absorb lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma flat_fee p : 10<=p ->
 (Z.of_nat (6*Lp p+trainMass p+14) mod 4=0)%Z.
Proof.
 destruct p as [|[|p]];intro H;try lia.
 pose proof (object_mod p 0) as O. unfold lastObj in O. cbn [olen1] in O.
 rewrite Nat2N.id in O. unfold trainMass. cbn [Lp]. lia.
Qed.
Theorem exit_width n D W g :
 let q:=qHigh (level n) in let p:=childP n in let e:=exitSize n in
 let E:=trainResult q p (value q D) in
 (p4 q<=2*D /\ 2*D<3*p4 q)%Z ->
 length W=S q -> (Ew W=4*value q D+4)%Z ->
 (32*p4 e<=Z.of_nat g)%Z ->
 forall l m r, (Z.of_nat m<=256*p4 q+3)%Z -> exists y b,
 highReturn p l m W g r -[tm]->+ stackExit n l y b r /\
 (p4 e<=Z.of_nat y<=16*p4 e)%Z /\ Z.of_nat b=(Z.of_nat g-exitCost e E)%Z /\
 (16*p4 e<=Z.of_nat b)%Z /\
 ((Z.of_nat y+Z.of_nat b) mod 4=(Z.of_nat (m+rl (enc (2%nat::dg W)))+Z.of_nat g) mod 4)%Z.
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
 pose proof (absorb_exact q p W m X (3*k+m) L (fun l r=>T l m r)) as A0.
 exists y,b. split. 2:{
   split;[split;[exact U|rewrite Y;exact Z0]|].
   destruct B as (B & C). split;[exact B|]. split;[exact C|].
   pose proof (flat_fee p (proj1 J)) as Fee.
   rewrite Y,B. unfold exitCost,exitToken. rewrite A0. lia. }
 exact (evstep_progress_trans _ _ _ _ (T l m ([S0]^^g *> r)) A).
Qed.
