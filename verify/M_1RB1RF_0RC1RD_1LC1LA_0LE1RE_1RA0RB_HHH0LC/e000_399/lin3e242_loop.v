From L3 Require lin3e137_cnt lin3e210_six lin3e221_start lin3e228_loop lin3e228_two lin3e237_five.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e228_loop.
Import ListNotations.
From L3 Require Import lin3e237_five lin3e221_start.
Local Open Scope Z_scope.
From Coq Require Import String.
From L3 Require Import lin3e228_two lin3e137_cnt lin3e210_six.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma room128 : 128<=count5.
Proof.
 unfold count5. destruct cntF_vals as (_ & F & _).
 rewrite (lin3e210_six.count 2 eq_refl). revert F. generalize (cntF 2). lia.
Qed.
Lemma window120 : window 5 105 24 2.
Proof.
 pose proof (window_next _ _ _ _ window96 ltac:(lia)) as A.
 pose proof (window_next _ _ _ _ A ltac:(lia)) as C.
 exact (window_next _ _ _ _ C ltac:(lia)).
Qed.
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK Loop lin3e228_free.Aligned lin3e227_relay.balanceAt count5.
