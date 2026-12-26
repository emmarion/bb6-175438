From L3 Require lin3e17_any lin3e213_contact lin3e216_room lin3e221_loop lin3e224_cross lin3e225_path lin3e226_descent lin3e226_space lin3e226_train lin3e234_scale lin3e93_sweep.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e17_any.
Import ListNotations.
From L3 Require Import lin3e213_contact lin3e216_room lin3e221_loop lin3e224_cross lin3e225_path lin3e226_train lin3e226_descent lin3e226_space lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e221_place.gapAfter lin3e220_choice.countM lin3e220_choice.residueM lin3e221_moves.realGap lin3e220_choice.signedM lin3e222_child.afterChild lin3e35_kap.P0K lin3e213_pair.sizeM lin3e35_kap.PK lin3e218_return.depth lin3e222_child.above lin3e222_guard.childWidth lin3e137_cnt.cntA lin3e78_old.chk.
Local Opaque lin3e223_return.upperRemainder lin3e223_return.upperReturn lin3e223_eight.newGap lin3e223_lower.nextRear lin3e224_merge.highState lin3e92_inv.remT qHigh.
Local Opaque lin3e224_guard.upperOK highPaid lin3e225_contact.highLeft highReturn lin3e225_born.childAt lin3e225_short.upperDebt lin3e225_short.upperMass.
Local Opaque lin3e222_child.ascent pending lin3e221_blocks.blocks lin3e222_values.childNumbers lin3e219_path.suffix8 lin3e223_place.bigToken.
From L3 Require Import lin3e234_scale lin3e93_sweep.
Local Open Scope nat_scope.
Lemma supply_exit z n D W gap b : even3 n<=z ->
 let q:=qHigh (level n) in let p:=childP n in let E:=trainResult q p (value q D) in
 (p4 q<=2*D /\ 2*D<3*p4 q)%Z ->
 length W=S q -> (Ew W=4*value q D+4)%Z ->
 (32*p4 z<=Z.of_nat gap)%Z ->
 Z.of_nat b=(Z.of_nat gap-exitCost (exitSize n) E)%Z ->
 (32*p4 (exitSize n)<=Z.of_nat gap /\ 16*p4 z<=Z.of_nat b)%Z.
Proof.
 intros Zlo q p E R L V H B.
 pose proof (cheap_exit n D W R L V) as C.
 change (exitCost (exitSize n) E<=16*p4 (exitSize n))%Z in C.
 pose proof (compare_p4 _ _ (Nat.le_trans _ _ _ (proj1 (later_scale n)) Zlo)). lia.
Qed.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque exitSize trainResult.
