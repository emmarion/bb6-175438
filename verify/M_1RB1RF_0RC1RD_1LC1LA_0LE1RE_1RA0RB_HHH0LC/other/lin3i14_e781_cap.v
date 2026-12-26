From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e257_forget lin3e41_tow lin3e551_read lin3e570_lift lin3e570_row lin3e584_plan lin3e584_row lin3e626_kind lin3e636_base lin3e637_credit lin3e640_stop lin3e687_row lin3e763_chain lin3e780_size lin3e781_fields lin3e781_handoff lin3i14_e626_kind.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e221_loop lin3e570_row lin3e570_lift lin3e584_plan lin3e584_row lin3e636_base lin3e763_chain lin3e780_size lin3e687_row lin3e626_kind lin3i14_e626_kind lin3e637_credit lin3b2_rle lin3e781_fields lin3e781_handoff lin3e640_stop lin3e257_forget lin3e551_read.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque amount profile dP lin3e617_path.clockAt lin3e570_slots.keptAt.
Definition capTen n t u z dst :=
 let k:=level n in let d:=profile k z in let r:=amount k z in
 exists R y w s,
 suffix (markerKind t) (markerWidth k z t u)=den R 0inf /\
 payBand (earlyWidth t u (dbAt k z)) (PEof (Pnx (dP d))) y /\
 emptySlots (profile k (S z)) (prior k z) 1 (N.of_nat y) w [] /\
 readyChild (profile k (S z)) (prior k z) (markerKind t) (markerWidth k z t u) k w /\
 clockState n (leaders k z) (dP d) (rowIn d r) R 10 s dst /\
 present d r 10 s /\ phaseR (visible s)=1 /\ List.tl s=w /\
 (forall d' r' h v,~atTen d' r' h v s).
