From L3 Require lin3e105_skel lin3e123_tg lin3e20_zone lin3e227_upper lin3e251_size lin3e306_gap lin3e347_word lin3e38_lvl.
From Coq Require Import List Arith NArith ZArith Lia String.
From L3 Require Import lin3e38_lvl.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e283_live.DatedInv lin3e259_block.currentR lin3e137_cnt.cntA lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR lin3e318_path.at_choice lin3e316_turn.changed lin3e316_place.place_guard.
Local Opaque lin3e323_base.RootInv lin3e327_plan.five_plan lin3e108_l1s.trlN lin3e137_cnt.cntA.
Local Open Scope nat_scope.
Local Opaque lin3e259_block.indexAt lin3e259_block.waitingAt lin3e96_ind.Lres lin3e326_suffix.last_left.
Local Opaque lin3e334_record.emitted lin3e324_schedule.prefix5.
Local Opaque lin3e96_ind.nnL lin3e330_generate.start_gap lin3e330_generate.generated lin3e108_l1s.trlG lin3e94_trunc.TrS.
From L3 Require Import lin3e123_tg lin3e347_word lin3e251_size lin3e20_zone lin3e306_gap.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Definition price121 u :=
 let x:=(u-tollL outer5)%Z in
 (x mod 4=1 /\ 2^14014896<=x<=2^14014897)%Z.
Lemma exact_class x a b :
 (4100<=x)%Z -> (x mod 4=1 /\ a<=x<=b)%Z ->
 inGZ (Z.to_N x) (1%nat,a,b).
Proof. unfold inGZ,lin3e105_skel.rN. intros. split;lia. Qed.
Local Opaque Z.pow.
Lemma exact121 u :
 short_gap outer5 u -> price121 u ->
 last_gap width5 (Z.to_N (u-tollL outer5)).
Proof.
 assert (P3:Z.of_nat (PL 5 3)=1004712%Z) by (vm_compute;reflexivity).
 assert (X:N.of_nat outer5=4018856%N) by (unfold outer5,Pnx;lia).
 pose proof size256 as S256.
 assert (T:Z.of_nat width5=7007446%Z) by (unfold width5,last_size;lia).
 intros [B _] H. unfold last_gap. rewrite T.
 exact (exact_class _ _ _ B H).
Qed.
Local Opaque lin3e206_single.single lin3e336_front.rest_classes last_gap price121 short_gap.
