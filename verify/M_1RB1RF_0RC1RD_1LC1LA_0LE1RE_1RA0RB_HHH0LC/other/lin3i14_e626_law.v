From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e221_loop lin3e514_deficit lin3e525_bridge lin3e555_age lin3e614_lift lin3e615_edit lin3e617_path lin3e626_clock lin3e626_kind lin3e91_chain lin3i14_e626_kind lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e91_chain.
Import ListNotations.
From L3 Require Import lin3e525_bridge lin3b2_rle.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.bigToken lin3e224_rear.carryData lin3e281_clear.cleared lin3e41_tow.zoneT freeAt.
From L3 Require Import lin3e615_edit.
Local Open Scope nat_scope.
Local Opaque lin3i14_e612_all.exitRear lin3e540_touch.atDate level lin3e584_plan.altitude lin3e597_height.contactHeight.
From L3 Require Import lin3e626_kind lin3i14_e626_kind lin3e626_clock lin3e617_path lin3e614_lift lin3e555_age lin3e514_deficit.
Local Open Scope nat_scope.
Definition restoredAt n D C g j w s p q rho z c :=
 let k:=level n in let h:=clockAt D (S j) in let Q:=afterDate D j in
 Q+4=4^(S (length D))*(j+4) /\
 exists R v dst, let a:=paidRows v z in
 suffix (nextKind s rho) (nextSize s p q rho)=den R 0inf /\
 payBand p q v /\ c -[tm]->+ dst /\ freeAt n (Fb1R (S n)) R Q a dst /\
 resumeAt k h a /\ callers D (upstairs k) (ageBase k) (List.tl a) C g (S j) (paidRows v w).
Local Opaque lin3e578_head.rootCall resumeAt paidRows clockAt.
