From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3e35_kap lin3e36_res lin3b1_jump.
Import ListNotations.
From L3 Require Import lin3e38_lvk lin3e213_train lin3e214_end lin3e20_zone lin3r13_psi lin3e222_guard lin3e222_child lin3e222_values lin3e213_pair lin3e232_high lin3e233_middle lin3e223_place lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem child_middle ka i j w s n G : (3<=ka)%nat ->
 childNumbers ka i j w s n ->
 0<childTest ka i j w -> 4*childTest ka i j w<=p4 (sizeM ka) ->
 Z.of_N G<=p4 (sizeM ka)*p4 (sizeM ka) ->
 let q:=above ka in
 Z.of_N G<psi (FO q tE) s /\ middle q (atOdd q s G).
Proof.
 intros K (_ & E & _) A B D q. set (p:=PK ka) in *.
 assert (R:(5<=p)%nat) by (unfold p,PK;pose proof (PZ ka K);pose proof (lZ ka K);lia).
 unfold childTest in A,B. unfold sizeM in B.
 replace (PEof (PK ka)) with (2*S p+2)%nat in B by (unfold PEof,p;lia).
 pose proof (high_region p (psiIn ka i j-(Z.of_nat w-4)) R B) as T.
 pose proof (high_ceiling p (psiIn ka i j-(Z.of_nat w-4)) (Z.lt_le_incl _ _ A)) as U.
 unfold childPsi15,childWidth in E. fold p q in E. rewrite <-E in T,U.
 assert (Q:S (Pnx p)=q) by (unfold q,p;rewrite upperSize;reflexivity).
 rewrite Q in T,U.
 assert (M:p4 q=4*(p4 (sizeM ka)*p4 (sizeM ka))).
 { replace q with (S (sizeM ka+sizeM ka)) by (unfold q,above,childWidth,sizeM,PEof;lia).
   rewrite fourS,p4plus. reflexivity. }
 assert (L:(5<=q)%nat) by (unfold q,above,childWidth;lia).
 pose proof (lin3e38_lvk.p4_lin q L) as V. rewrite <-p4_eq in V.
 unfold middle,atOdd. rewrite fourS. clear - T U D M L V. lia.
Qed.
