From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump.
From Coq Require Import Bool Znumtheory List Arith ZArith NArith Lia.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e11_inv lin3e41_tow lin3e530_ledger lin3e570_row lin3e573_order lin3e594_prefix.
Import ListNotations.
From L3 Require Import lin3e594_walk lin3e20_zone lin3e94_trunc.
Local Open Scope nat_scope.
Local Open Scope N_scope.
Definition throughRow d r u j :=
 let P:=dP d in let Gs:=gapsOf P (rowList d r u) in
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
     (tc t1 *> [S0]^^(N.to_nat Ge) *> trailR (skipn j Gs) rr).
Lemma front_row d r u j :
 (j<=u/2)%nat ->
 firstn j (gapsOf (dP d) (rowList d r u))=passGaps d r u j.
Proof.
 intro J. unfold passGaps,saved,gapsOf,rowList,ledger.
 rewrite !firstn_map,firstn_seq94 by exact J. reflexivity.
Qed.
Theorem keep_suffix d r u j :
 (j<=u/2)%nat -> across d r u j -> throughRow d r u j.
Proof.
 intros J F s n G l0 rr B E.
 set (gs:=gapsOf (dP d) (rowList d r u)).
 assert (R:trailR gs rr=trailR (passGaps d r u j) (trailR (skipn j gs) rr)).
 { rewrite <-trailR_app,<-(front_row d r u j J). fold gs. rewrite firstn_skipn. reflexivity. }
 fold gs. rewrite R. exact (F s n G l0 _ B E).
Qed.
