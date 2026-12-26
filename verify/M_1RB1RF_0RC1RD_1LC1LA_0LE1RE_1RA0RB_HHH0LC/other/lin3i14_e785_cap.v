From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e20_zone lin3e257_forget lin3e41_tow lin3e551_read lin3e570_lift lin3e570_row lin3e584_plan lin3e584_row lin3e626_kind lin3e637_credit lin3e687_row lin3e780_size lin3e781_fields lin3e781_handoff lin3i14_e626_kind.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e570_row lin3e570_lift lin3e584_plan lin3e584_row lin3e780_size lin3e687_row lin3e626_kind lin3i14_e626_kind lin3e637_credit lin3b2_rle lin3e781_fields lin3e781_handoff.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque amount profile dP lin3e617_path.clockAt lin3e570_slots.keptAt.
From L3 Require Import lin3e257_forget lin3e551_read.
Local Open Scope nat_scope.
Local Opaque lin3e636_base.clockState runsZ.
Definition capSaved k t u j R s :=
 let z:=S j in let d:=profile k z in
 exists y w, suffix (markerKind t) (markerWidth k z t u)=den R 0inf /\
 payBand (earlyWidth t u (dbAt k z)) (PEof (Pnx (dP d))) y /\
 emptySlots (profile k (S z)) (prior k z) 1 (N.of_nat y) w [] /\
 readyChild (profile k (S z)) (prior k z) (markerKind t) (markerWidth k z t u) k w /\
 present d (amount k z) 10 s /\ phaseR (visible s)=1 /\ List.tl s=w.
