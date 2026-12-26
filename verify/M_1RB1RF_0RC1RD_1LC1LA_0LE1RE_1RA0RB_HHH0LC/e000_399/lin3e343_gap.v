From L3 Require lin3e20_zone lin3e221_loop lin3e257_gate lin3e257_measured lin3e259_block lin3e263_rule lin3e283_age lin3e283_live lin3e283_scheme lin3e283_test lin3e313_five lin3e313_peel lin3e319_cut lin3e336_rows lin3e340_class lin3e343_double lin3e343_read lin3e38_k2 lin3e41_tow lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e20_zone lin3e257_gate.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e259_block lin3e283_scheme lin3e283_live lin3e257_measured lin3e263_rule lin3e283_age lin3e313_peel lin3e283_test lin3e38_k2 lin3e313_five.
From Coq Require Import String.
From L3 Require Import lin3e319_cut lin3e340_class lin3e336_rows lin3e42_fast lin3e343_read lin3e343_double.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque mark stored report next_cash.
Lemma carry_at n N l Rt v f h ds A z Q top c e :
 let ka:=level n in let d:=lowD ka v in let r:=currentR ka A Q in
 let rows:=d::f::h::ds in
 RegA (dP f) -> residues f -> TowD rows ->
 DatedInv n N l Rt rows A z Q top c ->
 fullAt Q=true -> fullAt (age z Q)=true -> canPay rows e z Q r top ->
 mark (Pnx (dP f))
   (stored (report f (over z) (age z Q+1) (next_cash d z (Q+1) (scaleR d r)))).
Proof.
 intros ka d r rows R B L [X [T [F _]]] W U P.
 pose proof (schedule_length _ _ _ _ _ X) as Len.
 fold ka r in X,T,F,Len. destruct (rows_at rows z Q r top) as [|s [|st [|hi ts]]];try discriminate Len.
 exact (double_reset d f h ds e z Q r top s st hi ts R B L
    (hres2_K ka ltac:(clear;unfold ka,level;lia)) T (proj2 F) X W U P).
Qed.
Definition high_gap := stored (report row5 (over stamp5) 48 middle_cash).
Local Opaque DatedInv canPay currentR scaleR lin3e137_cnt.cntA.
