From L3 Require lin3e20_zone lin3e229_hit lin3e257_gate lin3e35_kap lin3e41_fin lin3e41_tow lin3e42_fast lin3e437_six lin3e476_step lin3e513_gap lin3e514_deficit lin3e521_scale lin3e550_first lin3e554_guard lin3e554_source lin3e559_bill lin3e560_offer lin3e562_history lin3e563_hit lin3e563_land lin3e564_request lin3e565_seed lin3e565_tail lin3e566_core lin3e566_law lin3e570_block lin3e570_row lin3e570_second lin3e570_slots lin3e570_tune lin3e572_depth lin3e572_short lin3e572_step lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e229_hit lin3e42_fast lin3e257_gate.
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
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay outR.
From L3 Require Import lin3e550_first lin3e41_fin lin3e514_deficit lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e318_probe.choice lin3e313_index.first_bad outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e437_six lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e553_scan.upperAmount lin3e553_scan.nearEnd lin3e549_normal.regularPrice.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt.
From L3 Require Import lin3e554_source lin3e554_guard lin3e93_sweep.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e476_step lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque upperValue lin3e555_age.ageValue.
From L3 Require Import lin3e20_zone.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e559_bill lin3e560_offer lin3e521_scale lin3e562_history lin3e563_hit lin3e563_land lin3e564_request lin3e565_seed lin3e565_tail lin3e566_law lin3e41_fin lin3e42_fast lin3e570_row lin3e570_tune lin3e570_block lin3e570_slots lin3e566_core lin3e570_second lin3e572_short lin3e572_step lin3e572_depth lin3e513_gap lin3e93_sweep.
Local Open Scope nat_scope.
Definition secondData k x := rowDataOf (secondD k) (initialUpper k) x (jump_at k).
Definition thirdData k x := rowDataOf (d4K k 0 0 0)
  (nextBase (secondD k) (initialUpper k)) (thirdLength x) (riseHeight k).
Definition firstSeed k j := rest k 2 (firstToken k j).
Lemma permit3 k h x g : 60<=k -> lands (d3K k h h 0) x g -> permits (secondD k) x g.
Proof.
 intros K A. exists (d3K k h h 0). split;[exact (lvg3_T k ltac:(lia))|].
 cbv beta iota zeta delta [secondD d3K dP dlam dkap dcl dlo dM dD0].
 do 7 (split;[reflexivity|]). exact A.
Qed.
Local Transparent upperValue.
Lemma second_hit k x u :
 60<=k -> firstPrice k x -> u+3<x -> u mod 4=1 ->
 let d:=secondD k in let r:=initialUpper k in
 permits d (rowPrice d r (u+3)) (feeAt d r u) /\
 (4*hitValue (dP d) (rowPrice d r (u+3)) (Z.of_N (feeAt d r u))<=p4 (2*S (dP d)+2))%Z.
Proof.
 intros K X H M d r. unfold d,r.
 destruct (asking_lands k x u K X H M) as [w W].
 pose proof (proj2 (asking_bounds k x u K X H)) as U.
 unfold askingHit,askingFee,lastAt,upperValue in U.
 unfold feeAt,rowPrice. rewrite scale3_here,offset3_here. split;[|exact U].
 unfold askingFee,lastAt,upperValue in W. exact (permit3 k w _ _ K W).
Qed.
Lemma second_short k x :
 60<=k -> firstPrice k x -> shortGate (secondD k) (initialUpper k).
Proof.
 intros K X. pose proof (proj1 (proj2 (second_before_root k x ltac:(lia) X))) as L.
 split;[intros h H;exact (second_paid k x h K X ltac:(lia))|].
 exact (second_hit k x 1 K X ltac:(lia) eq_refl).
Qed.
Theorem second_link k x i :
 60<=k -> firstPrice k x -> riseHeight k+3<=i ->
 rowLink i (secondData k x) (thirdData k x).
Proof.
 intros K X Cap. pose proof (proj1 (proj2 (second_before_root k x ltac:(lia) X))) as L.
 pose proof (proj1 (third_tail x ltac:(lia))) as H.
 split;[exact (conj eq_refl (conj (eq_sym (next_scale3 k)) (eq_sym (next_offset3 k))))|].
 split;[reflexivity|]. split;[reflexivity|].
 split;[exact (regA_PL k 2 ltac:(lia))|]. split;[exact (start_spacing k)|].
 split.
 - change (jump_at k+6<=PEof (upstairs k)). rewrite exponent_distance. unfold P0K. lia.
 - split;[exact (first_admission k K)|]. split;[exact (second_short k x K X)|].
   split;[|exact (conj H Cap)].
   change (forall l,l<=thirdLength x -> blockPaid (secondD k) (initialUpper k) l).
   intros l B. exact (second_block k x l K X ltac:(unfold thirdDate,localDate in *;lia)).
Qed.
