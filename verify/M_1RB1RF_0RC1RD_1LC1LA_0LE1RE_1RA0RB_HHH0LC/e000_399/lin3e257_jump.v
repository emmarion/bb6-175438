From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e27_geo lin3e257_exit lin3e39_link lin3e257_forget.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition affineAt d r j :=
 let l:=dlam d in let k:=dkap d in
 ((l^Z.of_nat j*vL l k r-k)/(l-1))%Z.
Lemma balance_index d r v j : (2<=dlam d)%Z ->
 fst (atR d j (r,v))=affineAt d r j.
Proof.
 intro L. unfold affineAt. symmetry. apply exact_quotient;[lia|].
 assert (E:vL (dlam d) (dkap d) (fst (atR d j (r,v)))=
           (dlam d^Z.of_nat j*vL (dlam d) (dkap d) r)%Z).
 { induction j as [|j IH].
   - rewrite Nat2Z.inj_0,Z.pow_0_r,Z.mul_1_l. reflexivity.
   - change (fst (atR d (S j) (r,v))) with
       (scG (dlam d) (dkap d) (fst (atR d j (r,v)))).
     rewrite vL_scG,IH,Nat2Z.inj_succ,Z.pow_succ_r by lia. ring. }
 rewrite <-E. unfold vL. ring.
Qed.
Definition startAt d r v j : input :=
 (affineAt d r j,stub (markers v+added (phaseR v) j) ((phaseR v+j) mod 4)).
Definition jumpR d r v j :=
 if j <? 6 then atR d j (r,v) else atR d 6 (startAt d r v (j-6)).
Lemma shape_exact z :
 shapeR z=(fst z,stub (markers (snd z)) (phaseR (snd z))).
Proof. destruct z as [r [[[n G] [a|]] [b|]]];reflexivity. Qed.
Theorem jump_exact d r v j : (2<=dlam d)%Z ->
 jumpR d r v j=atR d j (r,v).
Proof.
 intro L. unfold jumpR. destruct (j <? 6) eqn:J;[reflexivity|].
 apply Nat.ltb_ge in J. unfold startAt.
 rewrite <-(balance_index d r v _ L),<-(markers_at d r v _),<-(phase_at d r v _).
 rewrite <-shape_exact,forget_six.
 replace j with (6+(j-6)) at 2 by lia. reflexivity.
Qed.
