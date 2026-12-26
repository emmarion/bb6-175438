From L3 Require lin3e221_loop lin3e223_place lin3e230_fire lin3e233_train lin3e255_tick lin3e259_index lin3e288_class lin3e366_train lin3e373_return lin3e38_fin lin3e41_tow lin3e42_fast lin3e437_six lin3e476_step lin3e505_pay lin3e507_seq lin3e512_range lin3e513_gap lin3e514_deficit lin3e521_scale lin3e532_entry lin3e536_flow lin3e546_gate lin3e550_first lin3e550_scale lin3e554_source lin3e557_band lin3e559_bill lin3e559_entry lin3e560_gap lin3e565_seed lin3e570_row lin3e572_depth lin3e572_frame lin3e572_real lin3e572_start lin3e578_start lin3e583_chain lin3e583_depth lin3e583_frame lin3e595_handoff lin3e595_range lin3e595_route.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e42_fast lin3e288_class.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e230_fire lin3e255_tick lin3e259_index lin3e505_pay lin3e546_gate lin3e38_fin lin3e223_place lin3e550_scale.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token exitPay lin3e257_gate.outR.
From L3 Require Import lin3e550_first lin3e514_deficit.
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
From L3 Require Import lin3e532_entry lin3e476_step.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e554_guard.upperValue lin3e555_age.ageValue.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e221_loop lin3e559_bill lin3e559_entry lin3e560_gap lin3e366_train lin3e230_fire lin3e521_scale lin3e565_seed lin3e42_fast lin3e570_row lin3e572_start lin3e572_depth lin3e513_gap lin3e572_real lin3e572_frame lin3e578_start lin3e583_chain lin3e583_depth lin3e507_seq lin3e557_band lin3e595_range lin3e512_range lin3e233_train lin3e373_return lin3e536_flow lin3e595_route lin3e595_handoff lin3e583_frame.
Local Open Scope nat_scope.
Lemma regular_narrow k d v :
 7<=k -> rootLimit k (2*d+3) -> strongPrice (jump_at k) v ->
 narrowSeed (upstairs k) (lin3e513_gap.rest k d v).
Proof.
 intros K U P.
 assert (H:S (upstairs k)+2<=jump_at k) by
    (unfold jump_at,jumpSize,sizeD,z3,upstairs,third;lia).
 assert (L:6<=k) by lia.
 destruct (actual_range k (2*d) d (2*d+3) L ltac:(lia) U
   ltac:(unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 1);lia)) as [A B].
 pose proof (at_four k d L U) as R.
 destruct (proj1 (regular_lands k d K R)) as [M [N _]].
 destruct R as (_ & [F _] & T & _).
 pose proof (max_width _ (root_ok k 0 0 0 ltac:(lia))) as W.
 change (4*M2K k<=4^Z.of_nat (upperP k))%Z in W.
 unfold lin3e513_gap.rest,lin3e513_gap.saved. rewrite lock_value.
 exact (proj2 (narrow_return (upperP k) (jump_at k) v
    (exitPay k (2*d) d) (exitPay k (2*d+1) (S d)) (payout k d) (fee k d)
    (regA_PL k 1 ltac:(lia)) (start_spacing k) H P A ltac:(lia) F ltac:(lia) M N)).
Qed.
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
