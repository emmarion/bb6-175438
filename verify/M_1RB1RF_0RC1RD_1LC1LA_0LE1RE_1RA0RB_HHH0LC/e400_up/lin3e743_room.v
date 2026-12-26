From L3 Require lin3e20_zone lin3e371_end lin3e521_scale lin3e584_plan lin3e681_scale lin3e684_depth lin3e687_row lin3e711_scale lin3e742_level.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e521_scale lin3e584_plan lin3e681_scale lin3e684_depth.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K altitude amount lin3e642_pay.visits_left.
From L3 Require Import lin3e371_end lin3e687_row.
Local Open Scope nat_scope.
Local Opaque dbAt lin3e546_gate.rootLimit lin3e602_seed.measuredSeed lin3e606_gate.LevelInv.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 dbAt lin3e686_select.startDepth.
Local Open Scope nat_scope.
Local Opaque lin3e197_guard.minGap lin3e91_chain.thrD.
Local Open Scope nat_scope.
Local Opaque lin3e472_room.finalQ.
From L3 Require Import lin3e684_depth lin3e681_scale lin3e711_scale lin3e742_level lin3e521_scale.
Local Open Scope nat_scope.
Local Transparent dbAt.
Lemma next_prices :
 (Z.of_nat (dbAt 8 1)=4114492082 /\ Z.of_nat (altitude 8 2)=8230491486)%Z.
Proof.
 pose proof (proj1 (proj2 seven_scale)) as E.
 change (Z.of_nat (altitude 8 1)=2056492381%Z) in E.
 pose proof eighth_scale.
 pose proof (altitude_line 8 1) as Y. pose proof (altitude_line 8 2) as X.
 change (4+2) with (S (4+1)) in X. rewrite show_PL in X. unfold Pnx in X.
 unfold dbAt,dbHeight,endHeight. rewrite price_at. unfold PEof. lia.
Qed.
