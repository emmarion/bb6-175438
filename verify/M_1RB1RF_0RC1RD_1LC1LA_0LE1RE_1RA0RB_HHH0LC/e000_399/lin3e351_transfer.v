From BusyCoq Require BB62 Helper TM.
From L3 Require Import lin3e233_mark lin3e233_train lin3e233_end lin3e233_pass lin3e232_odd lin3e233_middle lin3e233_word lin3e243_rear lin3e197_span.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e107_cfold lin3e194_cut lin3e190_merge.
Import ListNotations.
From L3 Require Import lin3e247_train lin3e82_tok lin3e247_paid lin3e351_odd lin3e351_mass lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma transfer n q s G m b l r :
 let p:=span4 n in let I:=atOdd q s G in let F:=FO q t1 in
 let U:=offset F s (N.to_nat G) in let j:=stopAt F U in let h:=remGap F U in
 let B:=mass F s m (N.to_nat G) in let st:=lin3e233_end.after3 q p I (paid4 p) in
 scales3 q p -> lin3e233_middle.middle q I -> oddHit q j h (shortOdd q s G) ->
 (s<=maxSN F)%N -> (2*p4 p<=Z.of_nat b<=p4 (z3 q p))%Z ->
 exists W Z u X,
 Rep (firstOdd q I) X (N.of_nat h) /\ Rep st W Z /\
 u+clS st W+N.to_nat Z=B-(cellsFN F j+h)+clS (firstOdd q I) X+h+olen1 (lastObj p (paid4 p)) /\
 full KE [] W u (N.to_nat Z+(b-paid4 p))=B+olen1 (lastObj p b) /\
 scene F j l (B-(cellsFN F j+h)) h (lin3e243_rear.far3 n b r) -[tm]->*
 cfgS st W l u ([S0]^^(N.to_nat Z) *> rest5 p b r).
Proof.
 intros p I F U j h B st A M H S0a T.
 pose proof (paid4_eq p) as E.
 assert (L:lin3e243_rear.far3 n b r=lin3e243_rear.far3 n (paid4 p) (rest5 p b r)).
 { unfold lin3e243_rear.far3,lin3e197_span.behind,rest5. rewrite <-zsplit.
   replace (paid4 p+(b-paid4 p)) with b by lia. reflexivity. }
 destruct (odd_exact q j h s G ltac:(destruct A;lia) H M) as (X & R & Cells & C).
 destruct (vobjXC_ok _ _ _ (end3 q p I (paid4 p) A M (Z.eq_le_incl _ _ (eq_sym E)))
    X _ R l (B-(cellsFN F j+h)) (rest5 p b r)) as (W & Z & u & Y & Run & D).
 rewrite Nat2N.id in Run,D.
 exists W,Z,u,X. split;[exact R|]. split;[exact Y|]. split;[exact D|]. split.
 - pose proof (fits_stop F s m (N.to_nat G) (or_intror eq_refl) S0a) as Fit.
   change (cellsFN F j+h<=B) in Fit.
   change (clS (firstOdd q I) X=cellsFN F j) in Cells.
   change (u+cl KE [] W+N.to_nat Z=B-(cellsFN F j+h)+clS (firstOdd q I) X+h+olen1 (lastObj p (paid4 p))) in D.
   unfold full,lastObj in *. cbn [olen1] in *. rewrite !Nat2N.id in D |- *. lia.
 - unfold F. rewrite L,C,tail4. exact Run.
Qed.
