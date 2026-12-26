From L3 Require lin3e0_fastphi.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e227_upper lin3e40_cross lin3e41_tow lin3e570_row lin3e573_order lin3e577_tick lin3e594_pass lin3e594_prefix lin3e664_solid lin3e9_inv lin3e20_zone lin3e34_tr.
Import ListNotations.
From L3 Require Import lin3e445_end lin3e9_unit lin3e11_inv lin3e558_quiet lin3e323_base.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR.
From L3 Require Import lin3e670_gap lin3e716_rear lin3e525_tick.
Local Open Scope nat_scope.
Definition extraPay d r u m G :=
 let P:=dP d in Z.to_N (gz G+4*valueAt d r u m-KR P-tollL P).
Definition extraRear d r u m G b R :=
 let P:=dP d in
 trailRuns [sixGap P] (runsA P (Some (extraPay d r u m G)) (runsB P b R)).
Theorem extra_kept d r u m G b R :
 let P:=dP d in let row:=lvOf P (saved d r u m,G,None,b) in
 LvD d -> intact d r u m -> m<=u -> paidSteps d r u (S m) ->
 stocked P (dM d) ([row]) -> intact d r (S u) (S m) ->
 exists w, goesUp P (rowIn d r u) ([row]) w /\ kept d r (S u) (S m) R w (extraRear d r u m G b R).
Proof.
 intros P row D I H Pay Stock Next.
 destruct (empty_stock d G b _ _ D Stock) as [L A].
 destruct (cross_extra d r u m G D I H Pay L) as (Run & V & W).
 destruct (Pay m (le_n _)) as [X _].
 destruct D as (Bound & _ & (Ok & Step & Small) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Pos & _).
 assert (H0:1<=P) by (unfold P;lia).
 fold P in A,Pos,V,W,Run. destruct (gap_paid P G _ Pos A X) as [N B].
 exists ((gapsOf P (saved d r (S u) (S m))++[(6*lin3e0_fastphi.LpF P)%N],
    Some (Z.to_N (gz G+4*valueAt d r u m-KR P-tollL P)),b)::[]).
 split.
 - intro Y. pose proof (ascV_placeG _ _ Y _ _ b [] Ok Step ltac:(lia) H0 Run) as Act.
   cbv zeta in Act. rewrite V,W,<-(KR_KU _ H0) in Act. exact (Act N B).
 - split;[exact Next|]. cbn [runsZ]. rewrite split_trail. reflexivity.
Qed.
