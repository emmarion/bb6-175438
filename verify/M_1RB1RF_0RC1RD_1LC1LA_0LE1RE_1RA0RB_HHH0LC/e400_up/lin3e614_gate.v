From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e536_flow lin3e41_tow lin3e42_fast lin3e570_row lin3e570_slots lin3e570_lift lin3e570_block lin3e570_chain lin3e572_start lin3e572_short lin3e566_core lin3e583_pass lin3e583_lift lin3e583_block lin3e261_birth lin3e413_seed lin3e614_save lin3e614_seed.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem wide_row_gate d r h v f :
 let P:=dP d in let u:=sentAt d r (localDate h) (N.of_nat v) in
 RegA P -> dP f=Pnx P -> RegA (dP f) -> LvD f ->
 routePaid d r h -> wideCredit P v ->
 routeGate d r (localDate h) (N.of_nat v) /\ seedRoom f u /\ ~narrowSeed (Pnx P) u.
Proof.
 intros P u R E RF D (F & L) Y. set (t:=localDate h) in *.
 destruct (price_cap d r t (F t ltac:(lia))) as [A _].
 destruct (price_cap d r (S t) (F (S t) ltac:(lia))) as [B U].
 destruct (save_room P v (rowPrice d r t) (rowPrice d r (S t))
    (rowPrice d r (t+3)) (feeAt d r t) R Y A B U (proj1 L) (proj1 (proj2 L)))
    as (G & N & M).
 split;[exact (conj F (conj L G))|]. split;[|exact N].
 apply (seed_upper f u RF D). rewrite E. exact M.
Qed.
Theorem wide_child d r v f z a p :
 let P:=dP d in let u:=sentAt d r 5 (N.of_nat v) in
 RegA P -> dP f=Pnx P -> RegA (dP f) -> LvD f ->
 routePaid d r 0 -> wideCredit P v -> emptySlots d r 5 (N.of_nat v) z [] ->
 seedRoom f u /\ ~narrowSeed (Pnx P) u /\
 exists w,routeActions P (rowIn d r) 5 4 a p z a p w /\
 overRow d r 0 w (singleton (Pnx P) u).
Proof.
 intros P u R E RF D L Y T.
 destruct (wide_row_gate d r 0 v f R E RF D L Y) as (G & M & N).
 pose proof (birth f u a p RF M) as C. rewrite E in C.
 destruct (route_four d r 5 _ z a p [] a p _ R eq_refl G T C) as (w & A & B).
 split;[exact M|]. split;[exact N|]. exists w. split;[exact A|].
 unfold overRow. rewrite <-kept_gap by exact (proj1 (proj2 (route_lv d r 0 L))). exact B.
Qed.
