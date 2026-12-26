From L3 Require lin3e20_zone lin3e213_train lin3e214_end lin3e216_room lin3e227_upper lin3e288_reserve lin3e299_loose lin3e42_fast lin3e514_deficit lin3e560_gap lin3e93_sweep.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e216_room lin3e93_sweep lin3e560_gap lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e299_loose lin3e213_train lin3e288_reserve lin3e42_fast.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Lemma price_room ka z tok : 9<=ka<=166 -> 4*lin3e514_deficit.upstairs ka+12<=S z -> lin3e560_gap.strongPrice z tok ->
 lin3e288_reserve.rich (lin3e514_deficit.upstairs ka) (N.of_nat tok-2) /\
 (lin3e227_upper.tollL (Pnx (lin3e514_deficit.upstairs ka))+9*p4 (S (Pnx (lin3e514_deficit.upstairs ka)))<=Z.of_N (N.of_nat tok-2))%Z.
Proof.
 intros K Hz [Lo Hi]. set (C:=lin3e514_deficit.upstairs ka) in *.
 assert (R:lin3e42_fast.RegA C) by exact (lin3e42_fast.regA_PL ka 2 ltac:(lia)).
 pose proof (lin3e299_loose.toll_room (Pnx C) (proj2 (proj2 R))) as T1.
 pose proof (lin3e216_room.compare_p4 (S (Pnx C)+3) (S z) ltac:(unfold Pnx;lia)) as D1.
 rewrite lin3e214_end.p4plus in D1. change (p4 3) with 64%Z in D1.
 pose proof (lin3e216_room.compare_p4 (C+C+7) (S z) ltac:(lia)) as D2.
 rewrite !lin3e214_end.p4plus in D2. change (p4 7) with 16384%Z in D2.
 pose proof (lin3e213_train.four_pos C) as PC. pose proof (lin3e213_train.four_pos (S (Pnx C))) as PD.
 assert (X:(1<=p4 C*p4 C)%Z) by nia.
 unfold lin3e288_reserve.rich.
 revert T1 D1 D2 X PD Lo. generalize (p4 C*p4 C)%Z,(p4 (S z)),(p4 (S (Pnx C))),(lin3e227_upper.tollL (Pnx C)). clear. intros. lia.
Qed.
