From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e51_sweepv.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e130_ind lin3e56_memo lin3e111_item lin3e130_cy lin3e72_ind lin3e105_skel lin3e111_conv lin3e123_tg lin3e123_chk lin3e123_ea lin3e395_class lin3e395_pad lin3e395_five lin3e395_range lin3e406_items lin3e405_last lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition range_mod (r d:Z) m b rr P :=
 exists its hh If, rr=itemsV its 0inf /\ vsweepY (sEA m b) its=Some (KV,[hh],P,If) /\
 (hh<=1)%nat /\ (2<=P)%nat /\
 12*Z.of_nat P+3<=If+Z.of_nat hh*p4 (S P) /\
 d<=If+p4 (S P) /\ Z.of_nat (ilen its)<=65536*p4 P /\
 (Z.of_nat (ilen its)+If) mod 4=r.
Theorem marked_fold m Fb0 (xs : list itb) (ss : list sgb) (P : N) (its : list item) (gs : list N) (g : N) :
  forallb can_count xs=true -> Nat.even m = true ->
  cfull4 K1 0 (N.of_nat (S (4 * lp (seqL m) + 11))) 1000000000 xs ss (KV,1%nat,P,900000000)=true ->
  forallb (item_check P) xs=true -> forallb (segment_check P) ss=true -> limit xs ss<=65536 -> Forall fzI xs ->
  Forall2 inItB its (map toIt xs) -> segsOK gs (map toSeg ss) -> (64 <= N.to_nat P)%nat ->
  range_mod (mark xs ss) (p4 (N.to_nat P-15)) m Fb0 (itemsV (its ++ [XO (OA gs g)]) 0inf) (N.to_nat P).
Proof.
  intros Count Em HF T U C Hfz HO HG HP. unfold range_mod.
  pose proof (ea_start m Fb0 Em) as HS. cbv zeta in HS. fold (sEA m Fb0) in HS.
  match type of HS with fitsT _ ((_, _, _, ?bx), _) => set (bp0 := bx) in * end.
  assert (Hb : (bp0 < 4)%nat) by (unfold bp0; apply bres_lt).
  rewrite <- (Nat2N.id (S (4 * lp (seqL m) + 11))) in HS.
  destruct (small_fold _ _ _ _ _ _ _ _ _ _ HF Hfz bp0 its gs (sEA m Fb0) Hb HO HG HS) as (g' & s' & rho & c' & Hc & Bound & E & HS' & EI).
  destruct (fitsT_endO s' (N.to_nat P) rho c' HS' ltac:(lia) HP) as (hh & If & -> & Hh & B1 & B2 & B3).
  exists (its ++ [XO (OA gs g')]), hh, If.
  split; [apply EI|]. split; [exact E|].
  split; [exact Hh|]. split; [lia|]. split; [exact B1|]. split.
  2: { split;[exact (combined P xs ss its gs _ HP T U C HO HG Bound)|].
       rewrite (sweep_cancel _ _ _ _ _ _ _ E). exact (span_mod _ _ _ _ Count HO HG). }
   pose proof (p4_pos (S (N.to_nat P))) as PP. destruct hh as [|[|hh]]; [| |lia]; lia.
Qed.
