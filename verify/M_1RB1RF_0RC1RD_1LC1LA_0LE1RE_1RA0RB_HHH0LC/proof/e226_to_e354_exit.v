(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret e12_to_e17_bval e184_to_e227_upper
 e197_to_e213_contact e208_to_e371_end e224_to_e483_uniform e227_to_e610_mature e232_to_e493_land e246_to_h10_exit e93_to_e612_life.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e226_exit.
Import lin3r_round lin3e226_space.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition stackExit n l y b r :=
 lin3w_wipe.CHr l [2;y] [Tp] (lin3e197_span.behind (exitSize n) b r).
End lin3e226_exit.

Module lin3e354_absorb.
Import lin3e17_val lin3e51_wake lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3e213_train lin3d31_death lin3d0_closure lin3e107_cons
 lin3e107_cfold lin3e82_word lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma absorb_exact q p W m X k :
 length W=S q ->
 (forall l r,
 cfgR l m (enc (2::dg W)) ([S0]^^(6*Lp p) *> trainR (dts p) (DdE *> r)) -[tm]->*
 cfgR l k (lin3e82_word.regP [0] X) (tc t1 *> r)) ->
 k + cl K1 [0] X = m + rl (enc (2::dg W)) + (6*Lp p + trainMass p + 14).
Proof.
 intros L H.
 pose proof (conserve_R m (enc (2::dg W)) ([S0]^^(6*Lp p)++trainL (dts p)++DdE)
   k (lin3e82_word.regP [0] X) (tc t1)) as A.
 specialize (A ltac:(intros l r;rewrite !Str_app_assoc,<-trainR_L;exact (H l r))).
 rewrite !length_app,lpow_length,<-dts_dtsN,trainL_len in A.
 change (length DdE) with 14 in A.
 change (k+(rl (lin3e82_word.regP [0] X)+length (tc t1))=m+rl (enc (2::dg W))+(6*Lp p+tlenN (dtsN p)+14)).
 cbn [length] in A |- *. lia.
Qed.
End lin3e354_absorb.

Module lin3e354_exit.
Import lin3r_rules lin3k_phi lin3b1_jump lin3e17_any lin3e213_contact lin3e213_train lin3e221_loop lin3e224_cross lin3d0_closure lin3e225_path
 lin3e226_train lin3e226_descent lin3e226_space lin3e107_cfold lin3e231_size lin3e351_mass lin3e233_pass lin3e226_exit lin3e354_absorb lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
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
End lin3e354_exit.
