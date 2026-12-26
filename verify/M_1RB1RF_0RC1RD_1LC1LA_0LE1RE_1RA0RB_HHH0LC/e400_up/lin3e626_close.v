From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e366_train lin3e525_bridge lin3e615_edit lin3e626_kind lin3e626_leaf lin3e91_chain lin3e93_sweep lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e366_train lin3e91_chain.
Import ListNotations.
From L3 Require Import lin3e525_bridge lin3b2_rle lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.bigToken lin3e224_rear.carryData lin3e281_clear.cleared lin3e41_tow.zoneT freeAt.
From L3 Require Import lin3e615_edit.
Local Open Scope nat_scope.
Local Opaque lin3e612_all.exitRear lin3e540_touch.atDate lin3e221_loop.level lin3e584_plan.altitude lin3e597_height.contactHeight.
From L3 Require Import lin3e626_kind lin3e626_leaf lin3e93_sweep.
Local Open Scope nat_scope.
Definition contactScale s q e :=
 match s with Swept _ => sizeD q (e-2) | _ => q end.
Definition contactDigit s b ds ss r :=
 match s with Swept _ => b mod 4 | _ => bres (leafReading ds ss r) end.
Definition farReturn n Q s p q rho z c :=
 exists R v dst,suffix (nextKind s rho) (nextSize s p q rho)=den R 0inf /\
 payBand p q v /\ c -[tm]->+ dst /\ freeAt n (Fb1R (S n)) R (S Q) (paidRows v z) dst.
