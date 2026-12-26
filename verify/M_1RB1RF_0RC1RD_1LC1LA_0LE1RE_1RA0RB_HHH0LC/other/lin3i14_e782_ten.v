From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e41_tow lin3e584_row lin3e626_kind lin3e637_depth lin3e640_stop lin3e781_clock lin3e781_fields lin3i14_e626_kind.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e221_loop lin3e584_row lin3e626_kind lin3i14_e626_kind lin3b2_rle lin3e781_clock lin3e781_fields lin3e637_depth lin3e640_stop.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque lin3e584_plan.amount profile dP lin3e617_path.clockAt lin3e570_slots.keptAt.
Definition earlyTen n z a dst :=
 let k:=level n in let f:=profile k in let i:=S z in
 let X:=prior k z in let d:=f (i+a) in let r:=finalPrice f i X a in
 let B:=deepState f i X a (earlyClock n z) in
 let q:=S (Pnx (dP d)) in
 exists s p rho v R w,rho<4 /\ payBand p q v /\
 suffix (nextKind s rho) (nextSize s p q rho)=den R 0inf /\
 B R 10 w dst /\ atTen d r 5 v w.
