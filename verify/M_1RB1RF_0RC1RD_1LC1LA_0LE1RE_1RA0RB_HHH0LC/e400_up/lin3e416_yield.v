From L3 Require lin3e229_hit lin3e237_value lin3e257_div lin3e257_forget lin3e257_gate lin3e257_jump lin3e259_origin lin3e261_pay lin3e271_full lin3e273_local lin3e27_geo lin3e39_link lin3e412_range lin3e415_equation lin3e416_markers lin3e41_tow.
From Coq Require Import Znumtheory Zpow_facts.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e27_geo lin3e39_link lin3e41_tow lin3e259_origin lin3e257_gate.
Import ListNotations.
From L3 Require Import lin3e237_value lin3e415_equation lin3e257_div lin3e257_forget lin3e257_jump lin3e271_full lin3e261_pay lin3e273_local lin3e412_range lin3e416_markers lin3e229_hit.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma exact_train d u :
 let l:=dlam d in let k:=dkap d in let P:=dP d in
 let g:=train_cost P (rbG l k u) (rcG l k u) in
 LvD d -> 0<=rbG l k u -> 0<=rcG l k u ->
 issued d u (token P (rdG l k u) g).
Proof.
 intros l k P g H B C.
 pose proof (train_price d _ _ H B C) as T.
 fold P g in T. unfold issued. rewrite (proj1 (exact_fees _ _ _)).
 unfold yield3,price3. rewrite T. unfold hitCost,income,EXG,Psi15G,g3G. fold P l k. ring.
Qed.
Lemma train_positive l k u :
 2<=l -> 0<=k -> 1<=u -> 0<=rbG l k u /\ 0<=rcG l k u.
Proof.
 intros L K U. assert (R:forall a, 0<=a -> 0<=reG l k a) by (unfold reG,muL;intros;nia).
 assert (B:0<=reG l k u) by (apply R;lia).
 split;apply R;[exact B|unfold scG;nia].
Qed.
Local Opaque outR lin3e9_unit.KR token train_cost scaleR.
Theorem jump_yield d r n y u :
 let l:=dlam d in let k:=dkap d in let P:=dP d in
 let z:=jumpR d r (cleared (S n) y) 3 in
 LvD d -> 0<=k -> 1<=u -> aligned_end l k r n u ->
 payable d (fst z) (snd z) ->
 2<=payment d (fst z) (snd z) /\
 issued d u (payment d (fst z) (snd z)) /\
 outR d (fst z) (markers (snd z)-1)=head_after d u.
Proof.
 intros l k P z D K U A Pay.
 pose proof (proj1 (proj2 D)) as L. fold l in L.
 destruct (marked_exits d r n u L A) as (B & C & T & H).
 destruct (train_positive l k u L K U) as [Y W].
 set (g:=train_cost P (rbG l k u) (rcG l k u)).
 assert (E:payment d (fst z) (snd z)=token P (rdG l k u) g).
 { set (f:=scaleR d).
   change (token P (outR d (f (f (f r))) (S (S (S n))))
      (train_cost P (outR d (f r) (S (S n))) (outR d (f (f r)) (S (S n))))=
      token P (rdG l k u) g).
   unfold f. rewrite B,C,T. reflexivity. }
 split.
 - unfold z,jumpR in Pay |- *. change (3 <? 6)%nat with true in Pay |- *.
   exact (proj1 (proj2 (proj2 (proj2 Pay)))).
 - split;[rewrite E;exact (exact_train d u D Y W)|].
 change (outR d (scaleR d (scaleR d (scaleR d r))) (S (S (S n))-1)=head_after d u).
 replace (S (S (S n))-1)%nat with (S (S n)) by lia. exact H.
Qed.
