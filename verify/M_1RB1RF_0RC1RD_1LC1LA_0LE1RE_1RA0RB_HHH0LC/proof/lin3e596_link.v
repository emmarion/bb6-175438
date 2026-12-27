From L3 Require Import d31_to_e16_pi e17_to_f74_low e184_to_e227_upper e221_to_e613_wide e229_to_e549_four e232_to_e493_land e239_to_e506_start
 e246_to_i25_sizes e27_to_e28_merge e313_to_e593_input e343_to_e695_law e38_to_e579_speed e39_to_w08_pow e437_to_e566_core e491_to_e706_join
 e499_to_e512_hit e503_to_e538_tests e522_to_e566_weight e544_to_h24_row e547_to_h17_limit e549_to_i12_two e554_to_e596_marker e554_to_e698_cut
 e565_to_exv_law e83_to_e89_tokj m1_to_m2_reent.
From L3 Require lin3e41_tow lin3e229_hit.
Import lin3e41_tow lin3e229_hit lin3e525_tick lin3e257_gate.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e35_kap lin3e476_step.
Import lin3e35_kap lin3e550_first lin3e537_cross lin3e40_l3 lin3e514_deficit lin3e437_six lin3e554_source lin3e503_direct lin3e554_guard
 lin3e554_actual lin3e555_age lin3e476_step lin3e20_zone.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e572_depth lin3e93_sweep.
Import lin3e521_scale lin3e562_history lin3e563_hit lin3e564_request lin3e565_seed lin3e565_tail lin3e566_law lin3e41_fin lin3e42_fast lin3e552_start
 lin3e570_row lin3e570_tune lin3e570_block lin3e570_slots lin3e566_core lin3e572_short lin3e572_depth lin3e562_exit lin3e572_real lin3e596_price
 lin3e596_marker lin3e596_hit lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad outR lin3e551_call.onCall
 lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e39_inst.lam3 lin3e39_inst.kap3K upperValue ageValue.
Local Transparent lin3e257_exit.exitR.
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
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_exit.exitR lin3e570_row.rowIn lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP.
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
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_exit.exitR lin3e570_row.rowIn lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP.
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
