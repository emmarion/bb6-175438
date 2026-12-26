(* lin3ya8_z_xu0_kind: lin3xu0_kind over the base of lin3ya0: NO LEVEL CAP, THE NUMBER WIDTH AN ARGUMENT (class lin3ya0_width.Width).  Written by work/lin3ya8/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From L3 Require lin3ya8_z_xt0_num lin3ya8_z_xu0_arr lin3w48_c_w12_level.
From Coq Require Import Arith Lia List ZArith Bool.
From L3 Require Import lin3w48_fast lin3xs6_z_w48_fast lin3ya0_z_w48_fast lin3xe2_num lin3xs6_z_xe2_num lin3ya0_z_xe2_num lin3ya3_z_xe2_num lin3xu0_state lin3ya8_z_xu0_state.
Import ListNotations.
From L3 Require lin3ya0_width.
From L3 Require Import lin3xu0_kind.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope Z_scope.
Local Notation bigT := lin3w48_c_w12_level.bigT.
Definition rowK k (e:ent) (X:Z) (b:bool) (U M:Z) (kd:rkind) : bool := match kd with
 | Norm => if U<?M then (9<=?U) &&& bigT k U &&& safeE e (U-1) X &&& zeroE e (M-1) X &&& (if highE e U (U/2) X &&& highE e U (U/2-2) X then true else tollE e U (U/2) X &&& (if b then zeroE e M X else true))
           else rowS k e X b U M Tie
 | _ => rowS k e X b U M (kind0 U M kd) end.
Fixpoint rowsK k (X:Z) (tb:nat->ent) (j:nat) (b:bool) (M:Z) (us:list (Z*rkind)) : bool := match us with
 | nil => true | (U,kd)::us' => rowK k (tb j) X b U M kd &&& rowsK k X tb (S j) (isCarry (kind0 U M kd)) ((U-9)/4) us' end.
Lemma row_state k e X b U M kd : rowK k e X b U M kd=true -> exists st,rowS k e X b U M st=true /\ flat st=kind0 U M kd.
Proof.
 destruct kd;cbn [rowK kind0].
 - destruct (U<?M) eqn:J;intro H;[|exists Tie;split;[exact H|reflexivity]].
   apply both in H. destruct H as (H & T). apply both in H. destruct H as (H & Z0). apply both in H. destruct H as (H & S0). apply both in H. destruct H as (N9 & B).
   destruct (highE e U (U/2) X &&& highE e U (U/2-2) X) eqn:Hi.
   + exists Paid. split;[|reflexivity]. apply both in Hi. destruct Hi as (H1 & H2). unfold rowS. replace (raiseT b e M X Paid) with true by (destruct b;reflexivity). cbn [testS]. unfold cutE. rewrite N9,B,J,S0,H1,H2,Z0. reflexivity.
   + exists Tall. split;[|reflexivity]. apply both in T. destruct T as (T & R). unfold rowS,raiseT. cbn [testS]. unfold lin3ya8_z_xt0_num.tallT,lin3ya8_z_xt0_num.tallE. rewrite R,N9,B,J,S0,T,Z0. reflexivity.
 - intro H. exists Odd. split;[exact H|reflexivity].
 - intro H. eexists. split;[exact H|]. destruct (U mod 4=?0);reflexivity.
Qed.
Theorem rowsK_states k X tb us : forall j b M,rowsK k X tb j b M us=true -> exists vs,rowsS k X tb j b M vs=true /\ flats vs=statesK M us.
Proof.
 induction us as [|[U kd] us IH];intros j b M H;[exists nil;split;reflexivity|]. cbn [rowsK] in H. apply both in H. destruct H as (A & B).
 destruct (row_state _ _ _ _ _ _ _ A) as (st & S0 & E). destruct (IH _ _ _ B) as (vs & S1 & E1). exists ((U,st)::vs). split.
 - cbn [rowsS]. rewrite <-E,flat_carry in S1. rewrite S0. exact S1.
 - unfold flats in *. cbn [List.map fst snd statesK]. rewrite E,E1. reflexivity.
Qed.
Lemma flats_arr X e vs : lin3ya8_z_xu0_arr.arrT X e (flats vs)=lin3ya8_z_xu0_arr.arrT X e vs.
Proof.
 destruct vs as [|[U2 s2] [|[U3 s3] vs]];[reflexivity|destruct s2;reflexivity|]. unfold lin3ya8_z_xu0_arr.arrT.
 change (flats ((U2,s2)::(U3,s3)::vs)) with ((U2,flat s2)::(U3,flat s3)::flats vs). cbv beta iota. rewrite flats_quiet.
 destruct vs as [|[U4 s4] vs];[destruct s2,s3;reflexivity|]. unfold flats. cbn [List.map fst snd]. destruct s2,s3;try reflexivity;destruct s4;reflexivity.
Qed.
End WidthS.
