From L3 Require lin3e137_cnt lin3e210_six lin3e221_next lin3e221_start lin3e224_class lin3e224_margin lin3e228_loop lin3e35_kap lin3e83_law.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e228_loop.
Import ListNotations.
From L3 Require Import lin3e221_start lin3e221_next lin3e83_law lin3e137_cnt lin3e210_six lin3e224_class lin3e224_margin.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma room120 : 120<=count5.
Proof.
 unfold count5. destruct cntF_vals as (_ & F & _).
 rewrite (lin3e210_six.count 2 eq_refl). revert F. generalize (cntF 2). lia.
Qed.
Lemma window96 : window 5 81 18 5.
Proof.
 split;[unfold largeExp;lia|]. split;[lia|].
 unfold margin,smallIndex,pK. rewrite P0K_5. apply Z.leb_le. vm_compute. reflexivity.
Qed.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque P0K PK count5 Loop lin3e228_free.Aligned lin3e227_relay.balanceAt.
