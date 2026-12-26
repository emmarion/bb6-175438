From L3 Require lin3e221_loop lin3e41_tow lin3e550_first lin3e570_row lin3e584_plan lin3e584_row lin3e617_path lin3e636_base lin3e636_ports lin3e642_pay lin3e763_chain lin3e763_prices.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e41_tow lin3e221_loop lin3e570_row lin3e584_row lin3e584_plan lin3e642_pay.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K altitude amount visits_left.
From L3 Require Import lin3e550_first.
Local Open Scope nat_scope.
Local Opaque lin3e546_gate.rootLimit lin3e602_seed.measuredSeed lin3e606_gate.LevelInv.
Local Open Scope nat_scope.
Local Opaque lin3e687_row.dbAt.
From L3 Require Import lin3e763_chain lin3e617_path.
Local Open Scope nat_scope.
Local Transparent lin3e606_gate.LevelInv.
From L3 Require Import lin3e636_base lin3e636_ports lin3e763_prices.
Local Open Scope nat_scope.
Theorem leaders_paid k z x :
 let a:=k-6-z in let D:=leaders k z in
 7<=k -> z+6<=k -> firstPrice k x ->
 clockAt D (visits_left a)<=x /\ due D (visits_left a).
Proof.
 intros a D K L X. unfold D,a. destruct z as [|z].
 - replace (k-6-0) with (S (k-7)) by lia. rewrite last_age.
   pose proof (window_time k 0 (k-7) x ltac:(lia) X) as Time.
   pose proof (proj2 (window_ready k 0 (k-7) ltac:(lia))) as Pay.
   split;[exact Time|].
   exact (conj (proj1 Pay) (conj (proj1 (proj2 Pay)) I)).
 - exact (conj (window_time k z (k-6-S z) x ltac:(lia) X)
     (proj2 (window_ready k z (k-6-S z) ltac:(lia)))).
Qed.
Theorem early_visits n z :
 let k:=level n in let D:=leaders k z in let d:=profile k z in let r:=amount k z in
 7<=k -> z+6<=k ->
 visits n (S (length D)) (visitDate D) (dP d) (rowIn d r)
    (visits_left (k-6-z)) (clockState n D (dP d) (rowIn d r)).
Proof.
 intros k D d r K L.
 destruct (first_price k ltac:(lia)) as (x & X & _).
 destruct (leaders_paid k z x K L X) as [B Due].
 exact (clock_visits n D _ _ _ x K X B Due).
Qed.
