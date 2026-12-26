From L3 Require lin3e221_loop lin3e41_tow lin3e437_six lin3e476_step lin3e550_first lin3e550_scale lin3e554_source lin3e559_bill lin3e560_gap lin3e565_seed lin3e570_row lin3e572_depth lin3e572_frame lin3e572_real lin3e572_start lin3e583_chain lin3e583_depth lin3e583_frame lin3e595_depth lin3i14_e532_entry lin3i14_e559_entry lin3i14_e578_start lin3i14_e595_handoff lin3i14_e595_route.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e550_scale.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e550_first.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e551_call.onCall.
From L3 Require Import lin3e437_six.
Local Open Scope Z_scope.
Local Opaque lin3e553_scan.upperAmount lin3e553_scan.nearEnd lin3e549_normal.regularPrice.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt.
From L3 Require Import lin3e554_source.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3i14_e532_entry lin3e476_step.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e554_guard.upperValue lin3e555_age.ageValue.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e221_loop lin3e559_bill lin3i14_e559_entry lin3e560_gap lin3e565_seed lin3e570_row lin3e572_start lin3e572_depth lin3e572_real lin3e572_frame lin3i14_e578_start lin3e583_chain lin3e583_depth lin3i14_e595_route lin3i14_e595_handoff lin3e583_frame lin3e595_depth.
Local Open Scope nat_scope.
Lemma regular_origin n i src j x :
 let k:=level n in 7<=k -> firstPrice k x -> strongPrice (jump_at k) (firstToken k j) -> atHandoff n i src j ->
 routeFrom (secondData k x) i (firstSeed k j).
Proof.
 intros k K X B C. split;[exact (regular_narrow k 2 _ K (safe_small k 7 ltac:(lia) ltac:(lia)) B)|].
 change (routeCovered (dP (secondD k)) (rowIn (secondD k) (initialUpper k)) i x 0 false (jump_at k)
   (singleton (dP (secondD k)) (firstSeed k j))).
 rewrite input_second,size_second,seed_second. exact (regular_cover n i src j x K X C).
Qed.
Lemma regular_real n i src j x depth y u :
 let k:=level n in 7<=k -> firstPrice k x -> atHandoff n i src j ->
 routeProjects depth (secondData k x) (firstSeed k j) y u ->
 forall q b e t,q<=limit y -> routeDepth y u q b e t -> e+3<=i ->
 wideStage n i src (Nat.iter depth thirdDate q) b e depth t.
Proof.
 intros k K X C P q b e t L A Cap.
 destruct (P q b e t L A) as (H & w & W & V).
 destruct (regular_route n i src j x _ b e w K X C H Cap (route_second_path k x _ j b e w W))
    as (z & c & D & E & Y).
 change (List.tl z=w) in E. exists z,c. split;[exact D|]. rewrite E. exact (conj V Y).
Qed.
Theorem regular_depth n i src :
 let k:=level n in 7<=k -> entryAt n i src ->
 exists j x,atHandoff n i src j /\ firstPrice k x /\
   routeFrom (secondData k x) i (firstSeed k j) /\
   (forall rows depth,rows 0=secondData k x ->
     (forall l,l<depth -> routeLink i (rows l) (rows (S l))) ->
     exists u,routeFrom (rows depth) i u /\
       forall q b e t,q<=limit (rows depth) -> routeDepth (rows depth) u q b e t -> e+3<=i ->
         wideStage n i src (Nat.iter depth thirdDate q) b e depth t).
Proof.
 intros k K A. destruct (regular_handoff n i src K A) as (j & B & C & _).
 destruct (first_price k ltac:(lia)) as (x & X & _).
 exists j,x. split;[exact C|]. split;[exact X|].
 pose proof (regular_origin n i src j x K X B C) as H.
 split;[exact H|]. intros rows depth E L.
 fold k in H. rewrite <-E in H.
 destruct (route_projection i rows depth _ L H) as (u & U & P).
 rewrite E in P. exists u. split;[exact U|].
 exact (regular_real n i src j x depth (rows depth) u K X C P).
Qed.
