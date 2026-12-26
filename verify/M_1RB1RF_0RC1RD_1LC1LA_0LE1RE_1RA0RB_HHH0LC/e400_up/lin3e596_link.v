From L3 Require lin3e20_zone lin3e229_hit lin3e257_gate lin3e35_kap lin3e40_l3 lin3e41_fin lin3e41_tow lin3e42_fast lin3e437_six lin3e476_step lin3e503_direct lin3e514_deficit lin3e521_scale lin3e525_tick lin3e537_cross lin3e550_first lin3e552_start lin3e554_actual lin3e554_guard lin3e554_source lin3e555_age lin3e562_exit lin3e562_history lin3e563_hit lin3e564_request lin3e565_seed lin3e565_tail lin3e566_core lin3e566_law lin3e570_block lin3e570_row lin3e570_slots lin3e570_tune lin3e572_depth lin3e572_real lin3e572_short lin3e596_hit lin3e596_marker lin3e596_price lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e229_hit lin3e42_fast lin3e525_tick lin3e257_gate.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e20_zone lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lastPaid lin3e257_div.token lin3e505_pay.exitPay outR.
From L3 Require Import lin3e550_first lin3e537_cross lin3e40_l3 lin3e41_fin lin3e514_deficit lin3e552_start lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e318_probe.choice lin3e313_index.first_bad outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e551_call.onCall.
From L3 Require Import lin3e437_six lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e553_scan.upperAmount lin3e553_scan.nearEnd lin3e549_normal.regularPrice.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt.
From L3 Require Import lin3e554_source lin3e503_direct lin3e554_guard lin3e554_actual lin3e93_sweep.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
From L3 Require Import lin3e555_age lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e476_step lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque upperValue ageValue.
From L3 Require Import lin3e20_zone.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e521_scale lin3e562_history lin3e563_hit lin3e564_request lin3e565_seed lin3e565_tail lin3e566_law lin3e41_fin lin3e42_fast lin3e552_start lin3e570_row lin3e570_tune lin3e570_block lin3e570_slots lin3e566_core lin3e572_short lin3e572_depth lin3e562_exit lin3e572_real lin3e596_price lin3e596_marker lin3e596_hit lin3e93_sweep.
Local Open Scope nat_scope.
Lemma regular_admission k :
 6<=k -> loneAdmission (d3K k 0 0 0) (ageBase k 0).
Proof.
 intro K. destruct (first_price k ltac:(lia)) as (x & X & _).
 pose proof (proj1 (proj2 (second_before_root k x ltac:(lia) X))) as L.
 assert (S:secondTests k 0) by (apply (proj2 (regular_second k 0 K)),(proj2 (X 0));lia).
 destruct (proj2 (bill_equiv k 0 (Some 0%N) ltac:(lia) eq_refl) S) as [B F].
 exact (conj (B 0 0 0) F).
Qed.
Lemma regular_paid3 k x u :
 6<=k -> firstPrice k x -> u<x -> rowFund (secondD k) (initialUpper k) u.
Proof.
 intros K X U.
 pose proof (proj2 (regular_second k u K) (proj2 (X u) U)) as B.
 pose proof (proj1 (proj2 (proj1 B) (u/2) (le_n _))) as T.
 pose proof (proj2 (proj2 (proj2 (marker_iff k u (u/2) K (le_n _)) T))) as M.
 unfold rowFund,rowIn,rowList. rewrite scale3_here,offset3_here.
 split.
 - assert (H:exists a, spare a=u mod 2).
   { pose proof (Nat.mod_upper_bound u 2 ltac:(lia)).
     destruct (Nat.eq_dec (u mod 2) 0);[exists (Some 0%N)|exists (@None N)];cbn [spare];lia. }
   destruct H as [a H].
   exact (proj1 (proj2 (bill_equiv k u a ltac:(lia) H) B) (k+7) (k+8) 3).
 - change (merge_test (upstairs k) (D03K k) (lastPaid (upstairs k) (ageBase k u) (upperList k u))).
   rewrite (proj1 (upper_paid k u 0 0 0)). exact M.
Qed.
Local Transparent upperValue.
Lemma regular_permit3 k h x g : 6<=k -> lands (d3K k h h 0) x g -> permits (secondD k) x g.
Proof.
 intros K A. exists (d3K k h h 0). split;[exact (lvg3_T k ltac:(lia))|].
 cbv beta iota zeta delta [secondD d3K dP dlam dkap dcl dlo dM dD0].
 do 7 (split;[reflexivity|]). exact A.
Qed.
Local Transparent upperValue.
Lemma regular_hit3 k x u :
 6<=k -> firstPrice k x -> u+3<x -> u mod 4=1 ->
 let d:=secondD k in let r:=initialUpper k in
 permits d (rowPrice d r (u+3)) (feeAt d r u) /\
 (4*hitValue (dP d) (rowPrice d r (u+3)) (Z.of_N (feeAt d r u))<=p4 (2*S (dP d)+2))%Z.
Proof.
 intros K X H M d r. unfold d,r.
 destruct (regular_lands3 k x u K X H M) as [w W].
 pose proof (proj2 (regular_bounds k x u K X H)) as U.
 unfold askingHit,askingFee,lastAt,upperValue in U.
 unfold feeAt,rowPrice. rewrite scale3_here,offset3_here. split;[|exact U].
 unfold askingFee,lastAt,upperValue in W. exact (regular_permit3 k w _ _ K W).
Qed.
Lemma regular_block3 k x h :
 6<=k -> firstPrice k x -> localDate h+3<x ->
 blockPaid (secondD k) (initialUpper k) h.
Proof.
 intros K X H. split.
 - intros u U. exact (regular_paid3 k x u K X ltac:(lia)).
 - exact (proj1 (regular_hit3 k x (localDate h) K X H
     ltac:(unfold localDate;symmetry;apply (Nat.mod_unique _ _ (1+h));lia))).
Qed.
Lemma regular_short3 k x :
 6<=k -> firstPrice k x -> shortGate (secondD k) (initialUpper k).
Proof.
 intros K X. pose proof (proj1 (proj2 (second_before_root k x ltac:(lia) X))) as L.
 split;[intros h H;exact (regular_paid3 k x h K X ltac:(lia))|].
 exact (regular_hit3 k x 1 K X ltac:(lia) eq_refl).
Qed.
Theorem regular_link k x i :
 6<=k -> firstPrice k x -> riseHeight k+3<=i ->
 rowLink i (secondData k x) (thirdData k x).
Proof.
 intros K X Cap. pose proof (proj1 (proj2 (second_before_root k x ltac:(lia) X))) as L.
 pose proof (proj1 (third_tail x ltac:(lia))) as H.
 split;[exact (conj eq_refl (conj (eq_sym (next_scale3 k)) (eq_sym (next_offset3 k))))|].
 split;[reflexivity|]. split;[reflexivity|].
 split;[exact (regA_PL k 2 ltac:(lia))|]. split;[exact (start_spacing k)|].
 split.
 - change (jump_at k+6<=PEof (upstairs k)). rewrite exponent_distance. unfold P0K. lia.
 - split;[exact (regular_admission k K)|]. split;[exact (regular_short3 k x K X)|].
   split;[|exact (conj H Cap)].
   change (forall l,l<=thirdLength x -> blockPaid (secondD k) (initialUpper k) l).
   intros l B. exact (regular_block3 k x l K X ltac:(unfold thirdDate,localDate in *;lia)).
Qed.
