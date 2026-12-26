From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump.
From Coq Require Import Bool Znumtheory List Arith ZArith NArith Lia.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e15_cross lin3e41_tow lin3e570_row lin3e573_order lin3e594_prefix lin3e594_pass.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition across d r u j :=
 let P:=dP d in let Gs:=passGaps d r u j in
 forall s n G l0 rr, s<=2*LpN (S P) ->
 (Z.of_N G-Z.of_N (bOf (S P) s)=rowIn d r u)%Z ->
 exists Bs s' n' Ge,
  s'<=2*LpN (S P) /\
  (Z.of_N Ge-Z.of_N (bOf (S P) s')=valueAt d r u j)%Z /\
  (map Z.of_N (rev Bs) ++ [Z.of_N (6+3*s'+n')] =
     Z.of_N (6+3*s+n) ::
       map (fun i=>KU P+6-3*valueAt d r u i)%Z (seq 0 j)) /\
  cfgR l0 (N.to_nat n) (enc (phiO (S P) (N.to_nat s)))
     (tc t1 *> [S0]^^(N.to_nat G) *> trailR Gs rr) -[tm]->*
  cfgR (ls l0 (btoks Bs)) (N.to_nat n') (enc (phiO (S P) (N.to_nat s')))
     (tc t1 *> [S0]^^(N.to_nat Ge) *> rr).
Theorem cross_paid d r u j :
 LvD d -> records d r u j -> (j<=u)%nat -> paidSteps d r u j -> across d r u j.
Proof.
 intros D R H W. intros s n G l0 rr S0b E. set (P:=dP d) in *. set (Gs:=passGaps d r u j) in *.
 pose proof (pass_to _ _ _ _ D R H W) as F. fold P Gs in F. rewrite <-E in F.
 destruct (scan_record _ _ _ _ D R H) as [V T]. fold P Gs in V,T.
 destruct D as (A & _ & (OK & Run & Small) & _). fold P in A.
 assert (C:clsOK [dcl d]).
 { intros c [<-|[]]. split;[exact OK|]. split;[lia|exact Run]. }
 destruct (eG_cross _ P C ltac:(lia) Gs s n G l0 rr S0b F)
    as (Bs & b & t & g & U & B & M & L).
 exists Bs,b,t,g. rewrite E,V in B. rewrite E,T,map_map in M. exact (conj U (conj B (conj M L))).
Qed.
