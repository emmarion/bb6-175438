From L3 Require lin3e221_loop lin3e38_lvl lin3e39_inst lin3e41_tow lin3e627_cost lin3e632_row lin3e91_chain lin3i14_e655_edge.
From Coq Require Import Arith Lia ZArith NArith.
From L3 Require Import lin3e38_lvl lin3e39_inst.
Local Open Scope nat_scope.
Local Opaque PL lin3e35_kap.PK lin3e35_kap.P0K lin3e83_law.Yq lin3e83_law.Bq lin3e224_class.magnify lin3e27_geo.muL lamT kapT lin3e530_ledger.passAt lin3e302_pure.factor lin3e555_order.gainAt.
From L3 Require Import lin3e41_tow.
Local Open Scope nat_scope.
Local Opaque lin3e554_source.initialUpper lin3e566_law.thirdValue lin3e584_plan.amount lin3e584_row.profile lin3e437_six.secondD.
From Coq Require Import String.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e91_chain lin3e221_loop lin3e627_cost lin3e632_row lin3i14_e655_edge.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque exactRow lin3e605_dispatch.inRange firstLoss failsPrice lastTail.
Definition atCutoff n (y:nat*nat*nat*nat) dst :=
 let '(i,u,j,Q):=y in let k:=level n in
 exists d r R G a b t, dP d=PL k (S i) /\ dlam d=lamT i /\
 failsPrice d r u /\ firstLoss d r u j /\ lastTail k (k-7) R /\
 exactRow n (Fb1R (S n)) Q i d r u j G a b t R dst.
