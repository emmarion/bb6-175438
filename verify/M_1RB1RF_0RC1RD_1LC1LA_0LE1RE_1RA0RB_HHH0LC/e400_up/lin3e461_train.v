From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e9_unit lin3e15_cross lin3e27_inv lin3e257_gate.
Import ListNotations.
From L3 Require Import lin3e316_cross lin3e257_measured lin3e323_land lin3e323_place lin3e9_inv lin3e336_train.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Lemma train_bound ka v xs r M :
 let d:=lowD ka v in let P:=dP d in
 (3<=ka)%nat -> valid_writes d xs -> Firstd d r xs ->
 fits_before d r (length xs) (AP P) ->
 fits_before d r (length xs) M ->
 let ys:=fresh_prefix d r xs in
 length ys=length xs /\
 Forall (fun y=> y mod mZ (dh d)=dc d /\ dlo d<=y<=M) ys /\
 outR d r (length xs) mod mZ (dh d)=dc d.
Proof.
 intros d P K U F Fit H ys.
 destruct (bottom_ledger ka v K) as (D & C & A & Land & Gap).
 destruct (e27_trail_next P (dh d) (dc d) (dlam d) (dkap d) (dlo d)
   (AP P) (proj1 (proj2 D)) (CrossG [dcl d] P) (fun _=>I)
   (wide_step d D Land) Gap xs r U (proj1 F) (proj2 (proj2 F)) (proj1 (proj2 F)) Fit)
   as (_ & Valid & Len & _ & Exit & _).
 pose proof (cap_fresh d r xs _ (proj1 (proj2 D)) Valid Len H) as T.
 split; [exact Len|]. split.
 - destruct Valid as (Res & Bounds & _). rewrite Forall_forall in Res,Bounds,T |- *.
   intros z Hz. exact (conj (Res z Hz) (conj (proj1 (Bounds z Hz)) (T z Hz))).
 - rewrite <- (fresh_exit d xs r D U F Gap). exact Exit.
Qed.
