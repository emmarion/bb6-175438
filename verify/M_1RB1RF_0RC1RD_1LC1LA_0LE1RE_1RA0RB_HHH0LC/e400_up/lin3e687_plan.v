From L3 Require lin3e20_zone lin3e371_end lin3e41_tow lin3e521_scale lin3e584_plan lin3e584_row lin3e596_reserve lin3e601_depth lin3e687_row.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e521_scale lin3e584_row lin3e584_plan.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K altitude amount lin3e642_pay.visits_left.
From L3 Require Import lin3e371_end lin3e596_reserve lin3e601_depth lin3e687_row.
Local Open Scope nat_scope.
Local Opaque lin3e546_gate.rootLimit lin3e606_gate.LevelInv.
Definition touchDate z := returnDate (S (S z)) 4.
Lemma touch_prices k z :
 dbAt k z=altitude k z+2*dP (profile k z)+5 /\
 altitude k (S z)=dbAt k z+4*dP (profile k z)+12.
Proof.
 pose proof (successive_height (dP (profile k z)) (altitude k z)) as E.
 change (altitude k (S z)=altitude k z+6*dP (profile k z)+17) in E.
 unfold dbAt,dbHeight,endHeight,PEof. lia.
Qed.
