From L3 Require lin3e221_loop lin3i14_e781_cap lin3i14_e782_ten.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e221_loop lin3i14_e782_ten lin3i14_e781_cap.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque lin3e584_plan.amount lin3e584_row.profile lin3e41_tow.dP lin3e617_path.clockAt lin3e570_slots.keptAt.
Definition earlyTarget n t u z dst :=
 let k:=level n in
 if Nat.eq_dec k (z+6) then capTen n t u z dst else earlyTen n z (k-7-z) dst.
