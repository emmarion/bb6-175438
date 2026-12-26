From L3 Require lin3e213_train lin3e216_room lin3e226_space lin3e231_known lin3e233_pass lin3e93_sweep.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e213_train lin3e216_room lin3e226_space lin3e231_known lin3e233_pass lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma reserve_tail n y b Rt :
 reserve n y b Rt -> (p4 (span3 n)<=Z.of_nat b)%Z.
Proof.
 intros (_ & H & _).
 pose proof (compare_p4 (span3 n) (exitSize n) ltac:(unfold span3;lia)).
 pose proof (four_pos (exitSize n)). lia.
Qed.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque lin3e35_kap.P0K lin3e213_pair.sizeM lin3e35_kap.PK lin3e218_return.depth lin3e222_child.above lin3e222_guard.childWidth lin3e137_cnt.cntA lin3e78_old.chk.
Local Opaque lin3e227_upper.UpInv lin3e227_start.zStart lin3e227_upper.zone lin3e20_zone.denZ lin3e227_relay.Relay lin3e221_loop.PairInv lin3e225_contact.highLeft exitSize.
Local Opaque lin3e228_free.advance lin3e228_two.twoTurns lin3e228_free.Aligned lin3e224_guard.upperOK lin3e224_class.balanced lin3e92_inv.remT.
Local Opaque lin3e229_facts.highLast lin3e229_test.passesU lin3e229_facts.fits.
Local Opaque lin3e230_tight.funded.
Local Opaque lin3e232_high.smallWindow.
Local Opaque span3.
