From L3 Require lin3e20_zone lin3e35_kap lin3e38_lvl lin3e472_room lin3e681_scale.
From Coq Require Import Arith Lia ZArith NArith List.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e35_kap lin3e38_lvl.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque P0K lin3e584_plan.altitude lin3e597_height.contactHeight lin3e476_step.reserve_at.
From L3 Require Import lin3e681_scale.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 ceilingAt leafAt lin3e197_guard.minGap lin3e91_chain.thrD.
Local Open Scope nat_scope.
Local Transparent ceilingAt lin3e476_step.reserve_at.
From L3 Require Import lin3e472_room.
Local Open Scope nat_scope.
Local Opaque ceilingAt leafAt finalQ.
Lemma seven_scale :
 (Z.of_nat (ceilingAt 7)=514119005 /\ Z.of_nat (ceilingAt 8)=2056492381 /\
 Z.of_nat (leafAt 7)=1028991657)%Z.
Proof.
 pose proof (proj2 (gate_lines 7)) as E. rewrite seven_level in E.
 pose proof (growth_cap 7 ltac:(lia)) as F. change (S 7) with 8 in F.
 split;[exact E|]. split;[lia|].
 change (Z.of_nat (S (PL 7 6))=1028991657)%Z.
 cbn [PL]. unfold Pnx,PK. pose proof seven_level. lia.
Qed.
Local Transparent finalQ.
