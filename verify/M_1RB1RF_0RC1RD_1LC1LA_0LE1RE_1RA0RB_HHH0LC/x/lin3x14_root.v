From L3 Require lin3e137_cnt lin3e221_loop lin3e223_place lin3e257_measured lin3e27_geo lin3e305_room lin3e309_factors lin3e38_k2 lin3e38_lvk lin3e38_lvl lin3e38_sz lin3e39_inst lin3e547_product lin3e555_order lin3e573_order lin3e697_power lin3e83_law lin3e9_unit lin3h05_origin lin3h15_e504_hist lin3h18_room lin3h68_root lin3h78_wide lin3h92_meter lin3h98_mass lin3i04_start lin3i43_mass lin3v20_room lin3w08_pow lin3w08_root lin3w11_tests lin3x07_site lin3x14_turn.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e9_unit lin3e27_geo lin3e38_sz lin3e38_lvl lin3e38_k2 lin3e39_inst lin3e83_law lin3e223_place lin3e257_measured lin3e305_room lin3e309_factors lin3e547_product lin3e555_order lin3e573_order lin3e697_power lin3h15_e504_hist lin3h68_root.
Local Open Scope Z_scope.
Local Opaque lin3e671_law.rootDate Z.pow.
Local Opaque startMass limitMass.
Local Notation dueL := (@lin3h15_e504_hist.due true).
Local Notation APz := lin3e9_unit.AP.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation level := lin3e221_loop.level.
Lemma ap_arith vA kap X t v : 10*vA>=79*X -> 0<=kap -> X=1048576*t -> v<=((lam2-1)*8283750)*t -> 0<=t -> v<=(lam2-1)*vA+kap.
Proof.
 intros A Kp EX H T. assert (L:0<=lam2-1) by (unfold lam2;lia).
 assert (B:(lam2-1)*(8283750*t)<=(lam2-1)*vA) by (apply Z.mul_le_mono_nonneg_l;[exact L|lia]).
 rewrite Z.mul_assoc in B. lia.
Qed.
Lemma close_sharp k v : (6<=k)%nat -> v<=((lam2-1)*8283750)*(lin3h98_mass.unit0 k*base_power k) -> v<=vL lam2 (kap2K k) (APz (upperP k)).
Proof.
 intros K6 H.
 pose proof (lin3e38_lvl.regPL k 1 ltac:(clear - K6;lia)) as Reg. change (lin3e38_sz.RegSz (upperP k)) in Reg.
 pose proof (lin3h78_wide.ap_form _ Reg) as Af. pose proof (proj1 Reg) as T5.
 pose proof (lin3e38_lvk.p4_lin (upperP k) ltac:(clear - T5;lia)) as Pl.
 pose proof (kap_all k 0 ltac:(clear - K6;lia)) as Kp. change (0<=kap2K k) in Kp.
 pose proof (lin3h98_mass.root_unit k) as EX. change (root_power k) with (4^Z.of_nat (upperP k)) in EX.
 assert (T0:0<=lin3h98_mass.unit0 k*base_power k).
 { apply Z.mul_nonneg_nonneg;[exact (lin3h98_mass.unit0_nonneg k)|unfold base_power;apply Z.pow_nonneg;clear;lia]. }
 unfold vL. refine (ap_arith _ _ (4^Z.of_nat (upperP k)) _ v _ Kp EX H T0).
 clear - Af Pl T5. revert Af Pl. generalize (APz (upperP k)) (4^Z.of_nat (upperP k)). intros. lia.
Qed.
Theorem zero_sharp k (u:nat) : (7<=k)%nat -> 2^9<=base_power k ->
 lam2^Z.of_nat u*lin3h98_mass.seedHi k<=((lam2-1)*8283750)*16336*base_power k ->
 valueAt (lowD k 3) (dueL k 0%nat) u 0<=APz (upperP k).
Proof.
 intros K B9 Bk. assert (K6:(6<=k)%nat) by (clear - K;lia).
 apply (lin3h98_mass.vl_le (kap2K k)). rewrite (lin3h98_mass.root_mass true k u 0 K (Nat.le_0_l _)).
 assert (G:gainAt lam2 u 0=lam2^Z.of_nat u).
 { unfold gainAt. rewrite Nat.sub_0_r. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r. apply Z.mul_1_l. }
 rewrite G. clear G. apply (close_sharp k _ K6).
 pose proof (mass_scale true k K6) as ES. unfold seedFactor in ES.
 pose proof (proj2 (lin3h98_mass.start_bracket k K6 B9)) as S1.
 pose proof (lin3h98_mass.unit0_nonneg k) as PU.
 assert (PG:0<=lam2^Z.of_nat u) by (apply Z.pow_nonneg;exact lin3i43_mass.lam_pos).
 revert ES S1 Bk PU PG.
 generalize (lin3h98_mass.unit0 k) (base_power k) (startMass k) (startMassL true k) (lin3h98_mass.seedHi k) (lam2^Z.of_nat u).
 intros U w s sL khi G1 ES S1 Bk PU PG.
 exact (lin3h98_mass.below_arith G1 sL s U w khi ((lam2-1)*8283750) PG PU ES S1 Bk).
Qed.
Definition m25 : nat := Z.to_nat 58336991481487.
Lemma m25_val : Z.of_nat m25=58336991481487.
Proof. unfold m25. apply Z2Nat.id. discriminate. Qed.
Lemma half25 : Z.of_nat (2*m25+6)=116673982962980.
Proof. pose proof m25_val. lia. Qed.
Lemma y25s_val : Yq 25 20 5=59864067426867168699995314814710193735073792.
Proof. vm_compute. reflexivity. Qed.
Lemma limit_odd25 : paired^116673982962980*muL lam2*3664548691654454499265139251635051036672*lin3i04_start.N1<=lin3i04_start.N2*2^8631899285793447.
Proof.
 rewrite <-!Z.mul_assoc.
 apply (lin3w08_pow.le_bounds _ _
   (lin3w08_pow.mulU (lin3w08_pow.powU (lin3w08_pow.upN (paired,0)) 116673982962980) (lin3w08_pow.upN (muL lam2*(3664548691654454499265139251635051036672*lin3i04_start.N1),0)))
   (lin3w08_pow.mulD (lin3w08_pow.dnN (lin3i04_start.N2,0)) (1,8631899285793447))).
 - apply lin3w08_pow.mulU_ok;[apply Z.pow_nonneg;exact lin3w08_root.paired_pos|vm_compute;discriminate| |].
   + apply lin3w08_pow.powU_ok;[exact lin3w08_root.paired_pos|exact lin3w08_root.paired_up].
   + apply lin3w08_pow.UB_const. vm_compute. discriminate.
 - apply lin3w08_pow.mulD_ok;[apply lin3w08_pow.LB_const|apply lin3w08_pow.LB_two];vm_compute;discriminate.
 - vm_compute. reflexivity.
Qed.
Lemma toll_number25 : (32*lam2-29)*16336*2^8631899285793447<=paired^116673982962981*(3*(2^105*59864067426867168699995314814710193735073792)).
Proof.
 apply (lin3w08_pow.le_bounds _ _
   (lin3w08_pow.mulU (lin3w08_pow.upN ((32*lam2-29)*16336,0)) (1,8631899285793447))
   (lin3w08_pow.mulD (lin3w08_pow.powD (lin3w08_pow.dnN (paired,0)) 116673982962981)
     (lin3w08_pow.dnN (3*(2^105*59864067426867168699995314814710193735073792),0)))).
 - apply lin3w08_pow.mulU_ok;[vm_compute;discriminate|apply Z.pow_nonneg;lia| |].
   + apply lin3w08_pow.UB_const. vm_compute. discriminate.
   + apply lin3w08_pow.UB_two. vm_compute. discriminate.
 - apply lin3w08_pow.mulD_ok;[apply lin3w08_pow.powD_ok;exact lin3w08_root.paired_dn|apply lin3w08_pow.LB_const;vm_compute;discriminate].
 - vm_compute. reflexivity.
Qed.
Lemma k25 : (7<=25)%nat. Proof. apply Nat.leb_le. reflexivity. Qed.
Lemma p64 : 64<=pK 25. Proof. rewrite lin3x14_turn.scale25. discriminate. Qed.
Lemma cut_form m : (4*m+14=S (S (2*(2*m+6))))%nat. Proof. lia. Qed.
Lemma base25 : base_power 25=2^8631899285793447.
Proof. unfold base_power. rewrite lin3x14_turn.scale25. reflexivity. Qed.
Theorem root25 : firstOverL true 25 (4*m25+14) /\ rootFirstL true 25 (4*m25+14).
Proof.
 rewrite (cut_form m25).
 destruct (lin3w08_root.line_root 25 (2*m25+6) k25 p64 lin3x14_turn.y25_pos) as (A & B & _);[| |exact (conj A B)].
 - rewrite (proj2 (paid_pair (2*m25+6))),half25,lin3x14_turn.y25_val,base25. exact limit_odd25.
 - assert (E1:Z.of_nat (S (2*m25+6))=116673982962981) by (rewrite Nat2Z.inj_succ,half25;reflexivity).
   rewrite E1,y25s_val,base25. exact toll_number25.
Qed.
Lemma late25 : (4*m25+14<lin3h92_meter.lastTurnL 25)%nat.
Proof. rewrite lin3x14_turn.last25. pose proof m25_val. pose proof lin3x14_turn.q25_val. lia. Qed.
Theorem dates25 : lin3x07_site.rootDatesV 21 (4*m25+14).
Proof.
 split;[intros Q H;apply (proj1 (proj1 root25));exact H|]. split;[exact (proj2 (proj1 root25))|].
 split;[exact (proj2 root25)|exact late25].
Qed.
Theorem room25 : forall Q, (Q<4*m25+14)%nat -> lin3h05_origin.roomAtO true 21 Q.
Proof.
 intros Q H. pose proof (lin3v20_room.line_room 21 eq_refl ltac:(apply Nat.leb_le;reflexivity)) as (R1 & R2). change (level 21) with 25%nat in R1,R2.
 pose proof late25 as E.
 apply lin3h18_room.exact_roomO;[apply Nat.leb_le;reflexivity| |].
 - change (level 21) with 25%nat. rewrite lin3x14_turn.scale25. pose proof m25_val as V.
   revert V H. generalize m25. clear. intros. lia.
 - revert R1 E H. generalize m25 (lin3h92_meter.lastTurnL 25) (lin3e137_cnt.kL 22). clear. intros. lia.
Qed.
Lemma seed_nn25 : 0<=lin3h98_mass.seedHi 25. Proof. vm_compute. discriminate. Qed.
Lemma lam2_T : lam2=lin3e39_inst.lamT 0. Proof. reflexivity. Qed.
Lemma zero_number25 : lam2^239831378496476*lin3h98_mass.seedHi 25<=((lam2-1)*8283750)*16336*2^8631899285793447.
Proof.
 assert (P:0<=(lam2-1)*8283750*16336) by (vm_compute;discriminate).
 rewrite lam2_T.
 apply (lin3w08_pow.le_bounds _ _ (lin3w08_pow.mulU (lin3w11_tests.zpU (lin3w11_tests.lxU 0) 239831378496476) (lin3w08_pow.upN (lin3h98_mass.seedHi 25,0)))
   (lin3w08_pow.mulD (lin3w08_pow.dnN ((lam2-1)*8283750*16336,0)) (1,8631899285793447))).
 - assert (L:0<=lin3e39_inst.lamT 0) by (vm_compute;discriminate).
   exact (lin3w08_pow.mulU_ok _ _ _ _ (Z.pow_nonneg _ _ L) seed_nn25 (lin3w11_tests.zpU_ok _ _ 239831378496476 L ltac:(discriminate) (lin3w11_tests.lxU_ok 0)) (lin3w08_pow.UB_const _ seed_nn25)).
 - exact (lin3w08_pow.mulD_ok _ _ _ _ (lin3w08_pow.LB_const _ P) (lin3w08_pow.LB_two 8631899285793447 ltac:(discriminate))).
 - vm_compute. reflexivity.
Qed.
Theorem zero25 : valueAt (lowD 25 3) (dueL 25 0%nat) (S (lin3h92_meter.lastTurnL 25)) 0<=APz (upperP 25).
Proof.
 apply (zero_sharp 25 _ k25).
 - rewrite base25. apply Z.pow_le_mono_r;[reflexivity|discriminate].
 - assert (E:Z.of_nat (S (lin3h92_meter.lastTurnL 25))=239831378496476) by (rewrite lin3x14_turn.last25,Nat2Z.inj_succ,lin3x14_turn.q25_val;reflexivity).
   rewrite E,base25. exact zero_number25.
Qed.
