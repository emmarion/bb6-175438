From BusyCoq Require Individual62 TM.
From L3 Require lin3e202_blank lin3e202_five lin3e221_blocks lin3e221_loop lin3e221_start lin3e222_five lin3e223_place lin3e223_return lin3e224_rear lin3e225_contact lin3e226_exit lin3e226_space lin3e241_size lin3e93_sweep.
From Coq Require Import List Arith NArith ZArith Lia String.
From L3 Require Import lin3e202_five lin3e202_blank lin3e221_blocks lin3e221_loop lin3e221_start lin3e226_space lin3e241_size lin3e222_five lin3e223_return lin3e225_contact lin3e224_rear lin3e226_exit.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e93_sweep.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Local Opaque lin3e35_kap.P0K lin3e213_pair.sizeM lin3e209_supply.tsize lin3e35_kap.PK lin3e213_pair.firstT count5 lin3e137_cnt.cntA lin3e78_old.chk.
Local Opaque lin3e221_place.gapAfter lin3e220_choice.countM lin3e220_choice.residueM lin3e221_moves.realGap lin3e220_choice.signedM lin3e222_child.afterChild lin3e35_kap.P0K lin3e213_pair.sizeM lin3e35_kap.PK count5 lin3e218_return.depth lin3e222_child.above lin3e222_guard.childWidth lin3e137_cnt.cntA lin3e78_old.chk.
Local Opaque upperRemainder upperReturn lin3e223_eight.newGap lin3e223_lower.nextRear lin3e224_merge.highState lin3e92_inv.remT lin3e224_cross.qHigh.
Local Opaque lin3e224_guard.upperOK lin3e224_cross.highPaid highLeft lin3e225_path.highReturn lin3e225_born.childAt lin3e225_short.upperDebt lin3e225_short.upperMass.
Local Opaque lin3e222_child.ascent pending blocks lin3e222_values.childNumbers lin3e219_path.suffix8 bigToken.
Local Opaque exitSize stackExit lin3e226_train.trainResult.
Local Opaque lin3e35_kap.P0K lin3e213_pair.sizeM lin3e35_kap.PK count5 lin3e218_return.depth lin3e222_child.above lin3e222_guard.childWidth lin3e137_cnt.cntA lin3e78_old.chk.
Local Opaque lin3e227_upper.UpInv lin3e227_start.zStart lin3e227_upper.zone lin3e20_zone.denZ lin3e227_relay.Relay PairInv highLeft stackExit exitSize.
Local Opaque lin3e228_free.advance lin3e228_two.twoTurns lin3e228_free.Aligned lin3e227_relay.balanceAt.
Local Opaque lin3e229_facts.highLast lin3e229_test.passesU lin3e229_facts.fits.
Local Opaque lin3e230_loop.ThirdAt lin3e230_tight.funded.
From L3 Require Import lin3e241_size lin3e93_sweep.
Local Open Scope nat_scope.
Definition first_sum v g h s :=
 ((Z.of_nat (upperRemainder 5 s (lin3e222_five.behind v g))+Z.of_nat h) mod 4)%Z.
Definition At24 L src u x y b :=
 let left:=highLeft (pending 5 count5 12 L) (blocks 5 23 4) (bigToken u x) in
 carryData 5 17 2 u x /\ (p4 (exitSize 1)<=Z.of_nat y<=16*p4 (exitSize 1))%Z /\
 ((16*p4 (S (odd4 1))<=Z.of_nat b)%Z /\ b<=N.to_nat rear) /\
 src -[L3]->+ stackExit 1 left y b lin3e202_blank.beyond.
