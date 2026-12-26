(* lin3xu0_kind (stage lin3xu0, ROWGEN): THE ROWS TEST OVER THE EXISTING TABLE KINDS (lin3xe2_num.rkind: Norm, OddU, EvenU), any row index.  No new table type: the state is READ OFF the numbers.
   Norm: Tie when the date is the deadline, else Paid, or Tall when only the half marker pays; OddU: Odd; EvenU: Carry at 0 mod 4, Spent at 2 mod 4.
   rowsK is the test of a list from row j; rowsK_states: it gives a list of states accepted by lin3xu0_state.rowsS, equal to statesK up to Tall = Paid (same row on the tape, same front, same facts). *)
From L3 Require lin3xe2_num lin3xt0_num lin3xu0_state lin3xu0_arrive lin3xu0_arr lin3w48_c_w12_level.
From Coq Require Import Arith Lia List ZArith Bool.
From L3 Require Import lin3w48_fast lin3xe2_num lin3xu0_state.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation bigT := lin3w48_c_w12_level.bigT.
Definition kind0 (U M:Z) (kd:rkind) : rstate := match kd with Norm => if U<?M then Paid else Tie | OddU => Odd | EvenU => if U mod 4=?0 then Carry else Spent end.
Definition rowK k (e:ent) (X:Z) (b:bool) (U M:Z) (kd:rkind) : bool := match kd with
 | Norm => if U<?M then (9<=?U) &&& bigT k U &&& safeE e (U-1) X &&& zeroE e (M-1) X &&& (if highE e U (U/2) X &&& highE e U (U/2-2) X then true else tollE e U (U/2) X &&& (if b then zeroE e M X else true))
           else rowS k e X b U M Tie
 | _ => rowS k e X b U M (kind0 U M kd) end.
Fixpoint rowsK k (X:Z) (tb:nat->ent) (j:nat) (b:bool) (M:Z) (us:list (Z*rkind)) : bool := match us with
 | nil => true | (U,kd)::us' => rowK k (tb j) X b U M kd &&& rowsK k X tb (S j) (isCarry (kind0 U M kd)) ((U-9)/4) us' end.
Fixpoint statesK (M:Z) (us:list (Z*rkind)) : list (Z*rstate) := match us with nil => nil | (U,kd)::us' => (U,kind0 U M kd)::statesK ((U-9)/4) us' end.
Definition flat (st:rstate) : rstate := match st with Tall => Paid | _ => st end.
Definition flats (us:list (Z*rstate)) : list (Z*rstate) := List.map (fun p=>(fst p,flat (snd p))) us.
Lemma flat_carry st : isCarry (flat st)=isCarry st. Proof. destruct st;reflexivity. Qed.
Lemma row_state k e X b U M kd : rowK k e X b U M kd=true -> exists st,rowS k e X b U M st=true /\ flat st=kind0 U M kd.
Proof.
 destruct kd;cbn [rowK kind0].
 - destruct (U<?M) eqn:J;intro H;[|exists Tie;split;[exact H|reflexivity]].
   apply both in H. destruct H as (H & T). apply both in H. destruct H as (H & Z0). apply both in H. destruct H as (H & S0). apply both in H. destruct H as (N9 & B).
   destruct (highE e U (U/2) X &&& highE e U (U/2-2) X) eqn:Hi.
   + exists Paid. split;[|reflexivity]. apply both in Hi. destruct Hi as (H1 & H2). unfold rowS. replace (raiseT b e M X Paid) with true by (destruct b;reflexivity). cbn [testS]. unfold cutE. rewrite N9,B,J,S0,H1,H2,Z0. reflexivity.
   + exists Tall. split;[|reflexivity]. apply both in T. destruct T as (T & R). unfold rowS,raiseT. cbn [testS]. unfold lin3xt0_num.tallT,lin3xt0_num.tallE. rewrite R,N9,B,J,S0,T,Z0. reflexivity.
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
(* Tall = Paid for everything but the test *)
Lemma flats_len vs : length (flats vs)=length vs. Proof. apply List.length_map. Qed.
Lemma states_len us : forall M,length (statesK M us)=length us. Proof. induction us as [|[U kd] us IH];intro M;[reflexivity|]. cbn [statesK length]. rewrite IH. reflexivity. Qed.
Lemma flats_front vs : forall f,rowsFr f (flats vs)=rowsFr f vs.
Proof. induction vs as [|[U st] vs IH];intro f;[reflexivity|]. unfold flats in *. cbn [List.map fst snd rowsFr]. cbv zeta. rewrite IH. destruct st;reflexivity. Qed.
Lemma flats_quiet vs : List.forallb (fun p=>lin3xu0_arrive.quiet (snd p)) (flats vs)=List.forallb (fun p=>lin3xu0_arrive.quiet (snd p)) vs.
Proof. induction vs as [|[U st] vs IH];[reflexivity|]. unfold flats in *. cbn [List.map fst snd List.forallb]. rewrite IH. destruct st;reflexivity. Qed.
Lemma flats_arr X e vs : lin3xu0_arr.arrT X e (flats vs)=lin3xu0_arr.arrT X e vs.
Proof.
 destruct vs as [|[U2 s2] [|[U3 s3] vs]];[reflexivity|destruct s2;reflexivity|]. unfold lin3xu0_arr.arrT.
 change (flats ((U2,s2)::(U3,s3)::vs)) with ((U2,flat s2)::(U3,flat s3)::flats vs). cbv beta iota. rewrite flats_quiet.
 destruct vs as [|[U4 s4] vs];[destruct s2,s3;reflexivity|]. unfold flats. cbn [List.map fst snd]. destruct s2,s3;try reflexivity;destruct s4;reflexivity.
Qed.
