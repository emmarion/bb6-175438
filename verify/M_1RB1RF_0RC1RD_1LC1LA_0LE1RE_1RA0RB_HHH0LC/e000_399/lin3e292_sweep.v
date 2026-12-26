From BusyCoq Require BB62 Helper.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e51_wakef lin3e98_frz0 lin3e107_cfold lin3e233_word lin3e233_middle.
Import ListNotations.
From L3 Require Import lin3e292_room lin3e292_space lin3e292_odd lin3e292_even lin3e292_train lin3e292_end lin3e292_choose lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition initial_pad (o:bool) p := if o then Nfz (S p) else pad p.
Definition trailing o q p := initial_pad o p+waitDb (heightAt o q p).
Definition totalLen o q p := 8*Lp (widthAt o p)+4*p+22+waitDb (heightAt o q p).
Lemma exact_length o q p : 20<=p ->
 length (fzBL (S p) (trailing o q p))=totalLen o q p.
Proof.
 intro P. unfold trailing,totalLen,fzBL. rewrite !length_app,flat_len,!lpow_length.
 destruct o;cbn [initial_pad widthAt].
 - pose proof (frz_room0 (S p)) as H. cbn [rl rtl length] in H |- *. lia.
 - destruct (even_space p P) as (Y & _ & E & H).
   rewrite E. cbn [rl rtl length] in H |- *. lia.
Qed.
Definition frozenTape o q p (r:side) := fzB (S p) ([S0]^^(trailing o q p) *> r).
Theorem sweep_direct q p I :
 let o:=parity I in
 separation q p -> lin3e233_middle.middle q I ->
 StepOKC (firstOdd q I) (frozenTape o q p) (totalLen o q p) (resultDb o q p I) /\
 (12*Z.of_nat (sizeAt o q p)<=score o q p I)%Z.
Proof.
 intros o A M. destruct (after_contact o q p I A M) as (T & B).
 split;[|exact B].
 intros W G R l n r.
 rewrite <-(exact_length o q p (proj1 A)).
 unfold frozenTape,trailing. subst o;unfold parity in *.
 destruct (Nat.even (bres I)) eqn:C.
 - destruct (even_contact q p I (waitDb (heightAt false q p)) A M C W G R l n r)
     as (X & U & m & H & P & E).
   destruct (T X U H l m r) as (Y & V & j & J & Run & F).
   exists Y,V,j. split;[exact J|]. split;[exact (evstep_trans _ _ _ _ P Run)|].
   cbn [negb widthAt initial_pad] in *. change (lane false (S q) (creditAt false q p I)) with
     (even_wake q p I) in F. lia.
 - destruct (odd_contact q p I (waitDb (heightAt true q p)) A M C W G R l n r)
     as (X & U & m & H & P & E).
   destruct (T X U H l m r) as (Y & V & j & J & Run & F).
   exists Y,V,j. split;[exact J|]. split;[exact (evstep_trans _ _ _ _ P Run)|].
   cbn [negb widthAt initial_pad] in *. change (lane true (S q) (creditAt true q p I)) with
     (odd_wake q p I) in F. lia.
Qed.
