From L3 Require lin3e137_cnt lin3e210_six lin3e221_start lin3e224_class lin3e227_five lin3e228_loop.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e210_six lin3e137_cnt lin3e221_start lin3e224_class lin3e228_loop lin3e227_five.
Local Open Scope Z_scope.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K lin3e213_pair.sizeM lin3e35_kap.PK count5 lin3e218_return.depth lin3e222_child.above lin3e222_guard.childWidth cntA lin3e78_old.chk.
Local Opaque lin3e227_upper.UpInv lin3e227_upper.zone lin3e20_zone.denZ lin3e227_relay.Relay lin3e221_loop.PairInv.
Local Opaque lin3e228_free.advance lin3e228_free.Aligned lin3e224_guard.upperOK balanced lin3e92_inv.remT.
Lemma window56 : window 5 41 8 2.
Proof. split;[unfold largeExp;lia|]. split;[lia|apply early_margin;lia]. Qed.
Local Transparent count5 cntA.
Lemma room64 : 64<=count5.
Proof.
 unfold count5. destruct cntF_vals as (_ & F & _).
 rewrite (lin3e210_six.count 2 eq_refl). revert F. generalize (cntF 2). lia.
Qed.
Local Opaque count5 cntA.
