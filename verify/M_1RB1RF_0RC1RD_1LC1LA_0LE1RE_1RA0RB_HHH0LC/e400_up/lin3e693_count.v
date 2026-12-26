From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi lin3e107_cfold lin3e51_wakef lin3e98_frz0 lin3e138_frz1c lin3e138_life1.
Import ListNotations.
From L3 Require Import lin3e693_case0 lin3e693_case1 lin3e693_case2 lin3e693_case3 lin3e93_frz lin3e692_band lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 Lp bres.
From L3 Require Import lin3e693_space.
Theorem counted_drive e p J g :
 frozenScale e p -> driveBand e J ->
 forall W G, Rep (KE,[0],e,J) W G -> forall l n r,
 exists W' G' n', Rep (awakeDrive e p J) W' G' /\
 cfgS (KE,[0],e,J) W l n ([S0]^^(N.to_nat G) *> fzB p ([S1] *> [S0]^^(Nfz p+g) *> r)) -[tm]->*
 cfgS (awakeDrive e p J) W' l n' ([S0]^^(N.to_nat G') *> fbehind1 p g r) /\
 n'+clS (awakeDrive e p J) W'+N.to_nat G'+length (fb1L p g)=
 n+clS (KE,[0],e,J) W+N.to_nat G+length (fz1L p (Nfz p+g)).
Proof.
 intros A B W G R.
 destruct (wake_fits e p J A B) as (C & Low & High).
 destruct (landingC KE [0] e J W G R ltac:(lia)) as (X & NE & L & E & D & Run).
 eapply (fin_stepC KE [0] J W G KE [] (S e) (released e J) (6*Lp p) (wakeDebit e)
    X (fun r=>fzB p ([S1] *> [S0]^^(Nfz p+g) *> r)) (fbehind1 p g)
    (fz1L p (Nfz p+g)) (fb1L p g) (fz1_L p _) (fb1_L p g) Run C).
 unfold wakeDebit in High,C |- *. rewrite p4_eq in High.
 assert (P:1<=p) by (destruct A;lia).
 assert (F:mf0 e<=mf e) by (unfold mf0,mf;nia).
 destruct (bres_spec J) as (_ & _ & H).
 destruct (bres J) as [|[|[|[|b]]]];[ | | | |lia].
 - destruct (wake0 p P _ g (frz_room0 p) 0 X ltac:(lia) ltac:(lia)
     ltac:(rewrite L;lia) ltac:(rewrite L;lia)) as (Y & k & c & _ & _ & M & Z0 & T & Path).
   rewrite L in M,Z0,T. exists Y,k,c.
   split;[intro I;rewrite I in M;cbn [length] in M;lia|].
   split;[lia|]. split;[reflexivity|]. split;[unfold released;rewrite p4_eq;lia|].
   split;[lia|]. intros l n r. apply progress_evstep. exact (Path l n r).
 - destruct (wake1 p P _ g (frz_room0 p) 0 X ltac:(lia) ltac:(lia)
     ltac:(rewrite L;lia) ltac:(rewrite L;lia)) as (Y & k & c & _ & _ & M & Z0 & T & Path).
   rewrite L in M,Z0,T. exists Y,k,c.
   split;[intro I;rewrite I in M;cbn [length] in M;lia|].
   split;[lia|]. split;[reflexivity|]. split;[unfold released;rewrite p4_eq;lia|].
   split;[lia|]. exact Path.
 - destruct (wake2 p P _ g (frz_room0 p) 0 X ltac:(lia) ltac:(lia)
     ltac:(rewrite L;lia) ltac:(rewrite L;lia)) as (Y & k & c & _ & _ & M & Z0 & T & Path).
   rewrite L in M,Z0,T. exists Y,k,c.
   split;[intro I;rewrite I in M;cbn [length] in M;lia|].
   split;[lia|]. split;[reflexivity|]. split;[unfold released;rewrite p4_eq;lia|].
   split;[lia|]. exact Path.
 - destruct (wake3 p P _ g (frz_room0 p) 0 X ltac:(lia) ltac:(lia)
     ltac:(rewrite L;lia) ltac:(rewrite L;lia)) as (Y & k & c & _ & _ & M & Z0 & T & Path).
   rewrite L in M,Z0,T. exists Y,k,c.
   split;[intro I;rewrite I in M;cbn [length] in M;lia|].
   split;[lia|]. split;[reflexivity|]. split;[unfold released;rewrite p4_eq;lia|].
   split;[lia|]. exact Path.
Qed.
