From L3 Require lin3e20_zone lin3e227_upper lin3e41_tow lin3e42_fast lin3e536_flow lin3e570_slots lin3e572_short lin3e626_kind lin3e630_seed lin3e739_bound lin3e739_pay lin3e93_sweep.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e570_slots lin3e41_tow lin3e20_zone lin3e42_fast.
Import ListNotations.
From L3 Require Import lin3e626_kind lin3e572_short lin3e536_flow lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e570_row.rowIn lin3e570_row.rowPrice feeAt sentAt keptAt.
From L3 Require Import lin3e630_seed lin3e739_bound lin3e739_pay lin3e227_upper lin3e93_sweep.
Local Open Scope nat_scope.
Lemma paid_loose d r h v p :
 let P:=dP d in let C:=Pnx P in let q:=S C in
 let u:=sentAt d r h (N.of_nat v) in
 RegA P -> 20<=p -> payBand p q v -> fourFund d r h -> narrowSeed C u ->
 looseBand C (Z.to_N (u-tollL C)).
Proof.
 intros P C q u R L B [F T] N.
 destruct (price_cap d r h (F h ltac:(lia))) as [A J].
 destruct (price_cap d r (S h) (F (S h) ltac:(lia))) as [D E].
 pose proof (loose_lower P p v _ _ _ _ R L B A J D E (proj1 T) (proj1 (proj2 T))) as Z0.
 change (p4 C<=u-tollL C)%Z in Z0.
 unfold narrowSeed in N. unfold looseBand. rewrite Z2N.id by lia. lia.
Qed.
