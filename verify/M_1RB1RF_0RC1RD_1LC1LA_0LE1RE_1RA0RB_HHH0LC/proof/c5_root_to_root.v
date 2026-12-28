(* 2 former files, each a module of its old name. *)
From Coq Require Import List ZArith Lia.
From L3 Require Import c5_to_c5_start c5_to_xv5_slot d0_to_e18_cycle e137_to_e293_walk e206_to_e618_low e20_to_xh4_ser e210_to_e221_start
 e221_to_e308_gate e227_to_e373_lift e235_to_x75_room e237_to_xx0_contact e242_to_f44_endv e270_to_e615_leaf e311_to_e525_entry e318_to_i23_rows
 e37_to_e127_toti e38_to_e239_charge e39_to_w48_pow e445_to_i49_final e478_to_e478_gen e494_to_h10_route e495_to_e498_short e556_to_i44_tape
 e573_to_e601_four e623_to_w03_size e726_to_xu2_inst e83_to_e105_model e9_to_e16_pi h17_to_x17_mark h90_to_h90_root h95_to_xx3_read x32_to_yb1_grow5
 xe2_to_xy4_adic.
From L3 Require lin3zh4_num.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3c5_size.
(* The numbers of level 5: widths of the row fronts, sizes of the train at the rear, room for every date up to 210, and the last turn 213 of the root.
   The contact row, here and in the files that follow, is the last row of the line, next to the rear: it is the row whose visits meet the rear. On level 5 it is the third row, with front size T5. *)
Import lin3e221_loop lin3e223_place lin3e20_zone lin3e35_kap lin3e626_kind.
Notation Fb5 := lin3e329_single.actualFb.
Lemma p0_5 : Z.of_nat (P0K 5)=7847%Z. Proof. vm_compute. reflexivity. Qed.
Lemma n5 : lin3e137_cnt.cntA 2 true=1957.
Proof. rewrite (lin3e210_six.count 2 eq_refl). pose proof lin3e137_cnt.cntF_vals as (_ & H & _). lia. Qed.
Definition T5 := lin3e38_lvl.PL 5 3.
Definition rearW := N.to_nat 2988587.
Definition trainR := N.to_nat 7007445.
Definition slot2 : lin3e257_budget.fields := lin3e729_caller.returnFields (lin3xu0_row.rD 5 0) (@lin3h22_values.amountAt true 5 0) 49.
Definition row2 := lin3c5_visit.lastSecond (lin3xu0_row.rD 5 0) (@lin3h22_values.amountAt true 5 0).
Local Notation ok := (lin3h92_meter.turnsOKL 5).
Lemma at212 : ok 212=true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma at213 : ok 213=false. Proof. vm_cast_no_check (eq_refl false). Qed.
Lemma yq_pos : (0<lin3e83_law.Yq 5 17 4)%Z. Proof. vm_compute. reflexivity. Qed.
Lemma turns_mono a b : a<=b -> ok b=true -> ok a=true.
Proof.
 intros H B. unfold lin3h92_meter.turnsOKL,lin3h92_meter.chargeL,lin3h92_meter.measuredL in *. apply Z.ltb_lt in B. apply Z.ltb_lt. eapply Z.le_lt_trans;[|exact B].
 apply Z.mul_le_mono_nonneg_l;[clear;lia|]. apply Z.mul_le_mono_nonneg_l;[exact (Z.lt_le_incl _ _ yq_pos)|]. apply Z.pow_le_mono_r;[reflexivity|clear - H;lia].
Qed.
Local Opaque lin3h92_meter.turnsOKL P0K lin3e137_cnt.cntA N.to_nat.
Lemma pick (f:nat->bool) b : (forall i,i<b -> f i=true) -> (213<=b \/ f b=false) -> (forall i j,i<=j -> f j=true -> f i=true) -> f 212=true -> f 213=false -> b=213.
Proof.
 intros C B M T F. destruct (Nat.lt_trichotomy b 213) as [L|[L|L]];[|exact L|].
 - exfalso. destruct B as [B|B];[lia|]. pose proof (M b 212 ltac:(lia) T). congruence.
 - exfalso. pose proof (C 213 L). congruence.
Qed.
Theorem turn5 : lin3h92_meter.lastTurnL (level 1)=213.
Proof.
 pose proof p0_5 as P. destruct (lin3e653_find.boundary_spec (lin3h92_meter.turnsOKL 5) (P0K 5)) as (A & B & C).
 refine (pick (lin3h92_meter.turnsOKL 5) _ C _ turns_mono at212 at213). destruct B as [B|B];[left;rewrite B;lia|right;exact B].
Qed.
Lemma room5 Q : Q<=210 -> lin3h05_origin.roomAtO true 1 Q.
Proof.
 intro H. split;[rewrite n5;unfold lin3h05_origin.pairsO;change (lin3e368_origin.origin true) with 1;lia|].
 change (level 1) with 5. unfold lin3e224_margin.margin,lin3e221_next.smallIndex,lin3e83_law.pK,lin3h05_origin.indexO,lin3h05_origin.countO. change (lin3e368_origin.origin true) with 1. pose proof p0_5. lia.
Qed.
Lemma sizes5 : exists p,P0K 5=p /\ Z.of_nat p=7847%Z /\ PK 5=2*p+2 /\ upperP 5=8*p+16 /\ lin3e38_lvl.PL 5 2=32*p+72 /\ T5=128*p+296.
Proof. exists (P0K 5). split;[reflexivity|]. split;[exact p0_5|]. unfold T5,upperP. cbn [lin3e38_lvl.PL]. unfold Pnx,PK.
 generalize (P0K 5). clear. intro p. repeat split;lia. Qed.
Lemma trainZ : Z.of_nat trainR=7007445%Z. Proof. unfold trainR. rewrite N_nat_Z. reflexivity. Qed.
Lemma T5_is : Z.of_nat T5=1004712%Z.
Proof. destruct sizes5 as (p & _ & V & _ & _ & _ & E). lia. Qed.
Lemma contact_width : S (Pnx T5)=N.to_nat 4018857.
Proof. unfold Pnx. pose proof T5_is. lia. Qed.
Lemma size_after rho : nextKind PlainB rho=DeathTrain /\ nextSize PlainB rearW (S (Pnx T5)) rho=trainR \/
 nextKind PlainB rho=FrozenV /\ nextSize PlainB rearW (S (Pnx T5)) rho=trainR+2.
Proof.
 rewrite contact_width. unfold nextKind,nextSize. destruct (Nat.even rho);[left|right];(split;[reflexivity|]);
 cbn [negb];unfold lin3e292_choose.sizeAt,lin3e292_choose.heightAt,lin3e292_choose.widthAt,lin3e292_end.extent,trainR,rearW;lia.
Qed.
Lemma rear_bounds : T5+T5+7<=rearW /\ rearW+7<=Pnx T5.
Proof. pose proof T5_is. unfold Pnx,rearW. lia. Qed.
Lemma limit5 : exists p,P0K 5=p /\ Z.of_nat p=7847%Z /\ 1000*(8*p+16)<=lin3e714_train.limit (upperP 5).
Proof. destruct sizes5 as (p & E & V & _ & P & _). exists p. split;[exact E|]. split;[exact V|]. rewrite P. pose proof (lin3v05_end.limit_lin (8*p+16) 1000 ltac:(lia)). lia. Qed.
Lemma turns_left h u : 2*h+2*u+1=1957 -> lin3h94_tail.turnsLeftO true 2 h=u.
Proof.
 intro H. unfold lin3h94_tail.turnsLeftO,lin3h94_tail.leftCountO. rewrite n5. replace (Nat.even 1957) with false by reflexivity.
 replace (1957-2*h-1) with (u*2) by lia. apply Nat.div_mul. lia.
Qed.
Local Opaque lin3h94_tail.turnsLeftO PK lin3h92_meter.lastTurnL.
Lemma pairs5 : lin3h05_origin.pairsO true 213=868 /\ lin3h05_origin.countO true 213=428.
Proof. unfold lin3h05_origin.pairsO,lin3h05_origin.countO. change (lin3e368_origin.origin true) with 1. split;lia. Qed.
Lemma short5 : lin3x07_short.qeShort 1=3*PK 5+10+108*(PK 5+3)+432.
Proof. unfold lin3x07_short.qeShort,lin3e227_relay.twoExtra. rewrite turn5,(proj1 pairs5),(proj2 pairs5).
 rewrite (turns_left (S (S 868)) 108 ltac:(clear;lia)). change (level 1) with 5. lia. Qed.
End lin3c5_size.

Module lin3c5_root.
(* The root of level 5. At date 208 it is over its limit for the first time and pays at once; at its last turn 213 the zero slot is still affordable; the root law, the guard of its row and the last pass follow from the general laws. *)
Section Limits.
Import lin3e27_geo lin3e38_k2 lin3e83_law lin3e223_place lin3e257_measured lin3e309_factors lin3e547_product lin3e555_order lin3e570_row
 lin3e573_order lin3e9_unit lin3e227_upper lin3h68_root lin3i04_start lin3i20_start lin3zh4_num.
Local Open Scope Z_scope.
Local Notation SL k := (startMassL true k).
Definition lowOK k I : bool := (I*Yq k 20 5*N1<=?N2*base_power k).
Definition highOK k I : bool := (lam2*2^30*base_power k<?I*(cL20*4096*Yq k 20 5)).
Lemma price_value d r x m : (x/2)%nat=m -> rowPrice d r x=valueAt d r x m.
Proof. intros <-. reflexivity. Qed.
Lemma SL_form k : SL k=68317413375*(@lin3h15_e504_hist.due true k 0%nat)+kap2K k. Proof. unfold startMassL. exact (lin3w13_rootg.cap_form k _). Qed.
Lemma scaleL k : (4<=k)%nat -> startMass k=16336*SL k /\ 0<SL k.
Proof. intro K. split;[exact (mass_scale true k K)|exact (start_positive true k K)]. Qed.
Theorem under_line k G I b : (4<=k)%nat -> 64<=pK k -> 0<=I -> 0<=b -> G<=16336*b*I -> lowOK k I=true -> G*SL k<=b*limitMass k.
Proof.
 intros K P I0 B0 GI T. apply Z.leb_le in T. pose proof (sharp_limit k I K P I0 T) as S. destruct (scaleL k K) as [E Q]. rewrite E in S.
 pose proof (Z.mul_le_mono_nonneg_r _ _ (SL k) (Z.lt_le_incl _ _ Q) GI) as A. pose proof (Z.mul_le_mono_nonneg_l _ _ b B0 S) as C.
 replace (b*(I*(16336*SL k))) with (16336*b*I*SL k) in C by ring. exact (Z.le_trans _ _ _ A C).
Qed.
Theorem over_line k G I b : (4<=k)%nat -> 64<=pK k -> 0<=I -> 0<=b -> 16336*b*I<=G -> highOK k I=true -> b*limitMass k<=G*SL k.
Proof.
 intros K P I0 B0 GI T. apply Z.ltb_lt in T. destruct (sharp_start k K P) as [S E]. pose proof (limit_high k K) as U. rewrite E in U.
 assert (B:0<base_power k) by (rewrite lin3w13_rootg.bp_form;apply Z.pow_pos_nonneg;lia).
 assert (L:limitMass k<=I*startMass k).
 { apply Z.lt_le_incl. apply Z.nle_gt. intro L. exact (over_arith _ _ _ _ _ _ B I0 L S U T). }
 destruct (scaleL k K) as [Es Q]. rewrite Es in L.
 pose proof (Z.mul_le_mono_nonneg_r _ _ (SL k) (Z.lt_le_incl _ _ Q) GI) as A. pose proof (Z.mul_le_mono_nonneg_l _ _ b B0 L) as C.
 replace (b*(I*(16336*SL k))) with (16336*b*I*SL k) in C by ring. exact (Z.le_trans _ _ _ C A).
Qed.
Lemma toll_mass k : (4<=k)%nat -> vL lam2 (kap2K k) (tollL (upperP k))<=44*limitMass k.
Proof.
 intro K. pose proof (lin3w13_rootg.kap_tiny k K) as A. rewrite lin3w13_rootg.limit_form in A |- *.
 pose proof (lin3w13_rootg.kap_nn k K) as B. pose proof (lin3w13_rootg.reg_row k K) as R. rewrite lin3w13_rootg.cap_form.
 pose proof (lin3h78_wide.toll_form _ R) as Tf. pose proof (lin3w11_rows.size_pow _ (proj1 R)) as Big. pose proof (Nat2Z.is_nonneg (upperP k)) as Na. rewrite lin3w13_rootg.m2_form in *.
 pose proof (Z.div_mod (4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16)) 4 ltac:(lia)) as D. pose proof (Z.mod_pos_bound (4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16)) 4 ltac:(lia)) as D2.
 revert A B D D2 Tf Big Na. generalize ((4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16)) mod 4) ((4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16))/4) (4^Z.of_nat (upperP k)) (kap2K k) (Z.of_nat (upperP k)) (tollL (upperP k)). clear. intros. lia.
Qed.
Lemma inc_mono a b : (a<=b)%nat -> increase a<=increase b.
Proof.
 intro H. induction H as [|b H IH];[lia|]. destruct (lin3h68_root.increase_step b) as [A B]. unfold lam2 in B. lia.
Qed.
Lemma valid2 k : (4<=k)%nat -> lin3e41_tow.LvD (lowD k 3). Proof. intro K. destruct (lin3e669_origin.bottom_ready k K) as [V _]. exact (proj1 V). Qed.
Lemma value_mass k C m : (4<=k)%nat -> (m<=C)%nat -> vL lam2 (kap2K k) (valueAt (lowD k 3) (@lin3h15_e504_hist.due true k 0%nat) C m)=gainAt lam2 C m*SL k.
Proof.
 intros K J. pose proof (mass_mark (lowD k 3) (@lin3h15_e504_hist.due true k 0%nat) C m (valid2 k K) J) as E.
 rewrite !lin3w13_rootg.cap_row,lin3w13_rootg.lam_row in E. rewrite lin3w13_rootg.cap_form,SL_form. exact E.
Qed.
Lemma vL_le k x y : vL lam2 (kap2K k) x<=vL lam2 (kap2K k) y -> x<=y.
Proof. rewrite !lin3w13_rootg.cap_form. lia. Qed.
Lemma pays_of k C m : (C/2)%nat=m -> tollL (upperP k)<=valueAt (lowD k 3) (@lin3h15_e504_hist.due true k 0%nat) C m -> rootFirstL true k C.
Proof. intros E H. left. cbv zeta. rewrite lin3w13_rootg.dp_row,(price_value _ _ C m E). exact H. Qed.
Lemma scale5 : 64<=pK 5. Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
Definition low207 := increase 207/16336+1.
Definition high208 := gainAt lam2 208 104/(16336*44).
Definition low213 := gainAt lam2 213 0/(16336*30)+1.
Lemma num207 : lowOK 5 low207=true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma num208 : highOK 5 high208=true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma num213 : lowOK 5 low213=true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma low207_ok : 0<=low207 /\ increase 207<=16336*1*low207. Proof. split;apply Z.leb_le;vm_cast_no_check (eq_refl true). Qed.
Lemma high208_ok : 0<=high208 /\ 16336*44*high208<=gainAt lam2 208 104. Proof. split;apply Z.leb_le;vm_cast_no_check (eq_refl true). Qed.
Lemma low213_ok : 0<=low213 /\ gainAt lam2 213 0<=16336*30*low213. Proof. split;apply Z.leb_le;vm_cast_no_check (eq_refl true). Qed.
Lemma inc208 : increase 208=gainAt lam2 208 104. Proof. reflexivity. Qed.
Lemma five : (4<=5)%nat. Proof. lia. Qed.
Lemma limit_nn : 0<limitMass 5.
Proof. destruct low207_ok as [J0 _]. pose proof (under_line 5 (16336*1*1) low207 1 five scale5 J0 ltac:(lia)) as X.
 assert (Y:16336*1*1<=16336*1*low207). { apply Z.leb_le. vm_compute. reflexivity. } specialize (X Y num207). destruct (scaleL 5 five) as [_ Q]. lia.
Qed.
Theorem root5 : firstOverL true 5 208.
Proof.
 split.
 - intros q H. apply (proj2 (full_limitL true 5 q)). destruct (scaleL 5 five) as [_ Q]. refine (Z.le_trans _ _ _ (Z.mul_le_mono_nonneg_r _ _ _ (Z.lt_le_incl _ _ Q) (inc_mono q 207 ltac:(lia))) _).
   pose proof (under_line 5 (increase 207) low207 1 five scale5 (proj1 low207_ok) ltac:(lia) (proj2 low207_ok) num207) as X. lia.
 - intro L0. pose proof (proj1 (full_limitL true 5 208) L0) as L. clear L0. rewrite inc208 in L. pose proof (over_line 5 _ high208 44 five scale5 (proj1 high208_ok) ltac:(lia) (proj2 high208_ok) num208) as X. pose proof limit_nn. lia.
Qed.
Theorem pays5 : rootFirstL true 5 208.
Proof.
 apply (pays_of 5 208 104 eq_refl). apply (vL_le 5). rewrite (value_mass 5 208 104 five ltac:(lia)).
 refine (Z.le_trans _ _ _ (toll_mass 5 five) _). exact (over_line 5 _ high208 44 five scale5 (proj1 high208_ok) ltac:(lia) (proj2 high208_ok) num208).
Qed.
Theorem zero5 : valueAt (lowD 5 3) (@lin3h15_e504_hist.due true 5 0%nat) 213 0<=AP (upperP 5).
Proof.
 apply (vL_le 5). rewrite (value_mass 5 213 0 five ltac:(lia)). refine (Z.le_trans _ _ _ _ (lin3w13_rootg.limit_low 5 five)). exact (under_line 5 _ low213 30 five scale5 (proj1 low213_ok) ltac:(lia) (proj2 low213_ok) num213).
Qed.
End Limits.

Section Laws.
Import lin3e221_loop lin3e223_place lin3c5_size.
Local Notation QL := (lin3h92_meter.lastTurnL (level 1)).
Local Notation FV := lin3f27_link.FV.
Theorem root_cover5 : exists h Br f,lin3ya7_step.rootLaw 1 49 208 h Br (f,3).
Proof.
 change 208 with (lin3x03_mid.cutDate 49 0).
 do 3 eexists. refine (lin3ya7_roots.law_ordinary 1 49 0 ltac:(lia) (le_n 5) _ _).
 - split;[exact (proj1 root5)|]. split;[exact (proj2 root5)|]. split;[exact pays5|]. rewrite turn5. change (lin3x03_mid.cutDate 49 0) with 208. lia.
 - intros Q H. apply room5. change (lin3x03_mid.cutDate 49 0) with 208 in H. lia.
Qed.
Local Open Scope Z_scope.
Local Notation y5 := (lin3h92_meter.measuredL 5 213).
Definition band5 : bool := (0<?y5) && (160*1021*y5<?2^lin3e83_law.pK 5) && (2^lin3e83_law.pK 5<=?5*256*1021*y5).
Lemma band5_true : band5=true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma band5_facts : 0<y5 /\ 160*1021*y5<2^lin3e83_law.pK 5 /\ 2^lin3e83_law.pK 5<=5*256*1021*y5.
Proof.
 pose proof band5_true as T. unfold band5 in T. apply Bool.andb_true_iff in T. destruct T as [T C]. apply Bool.andb_true_iff in T. destruct T as [A B].
 split;[exact (proj1 (Z.ltb_lt _ _) A)|]. split;[exact (proj1 (Z.ltb_lt _ _) B)|exact (proj1 (Z.leb_le _ _) C)].
Qed.
Local Open Scope nat_scope.
Lemma date5 : lin3h05_origin.first_dateO true (level 1)<=QL.
Proof. rewrite turn5. apply Nat.leb_le. reflexivity. Qed.
Lemma spec5 : lin3e787_stop.stopSpec 5 (lin3e227_relay.nextEight (lin3h05_origin.indexO true QL+8)) (lin3e227_relay.twoExtra(S (S (lin3h05_origin.countO true QL)))) lin3e787_stop.CrossThree.
Proof.
 pose proof band5_facts as (A & B & C). rewrite <-turn5 in A,B,C.
 exact (lin3xt6_lnum.line_three_spec 1 (le_n 5) date5 A B C).
Qed.
Theorem pass5 : exists fr qe,fr<>FV /\ lin3x07_short.qeShort 1<=qe<=lin3x07_short.qeShort 1+8 /\ lin3ya7_exit.lineExit 1 213 fr qe.
Proof.
 pose proof (lin3x31_line.qe_near 1) as Nr. pose proof zero5 as Zero. rewrite <-turn5 in Zero.
 destruct (lin3xt6_line.pass_three_any 1 eq_refl (le_n 5) date5 spec5) as [Pa|Pa];apply (lin3ya7_exit.exit_pass 1 (le_n 5) _ _ Zero) in Pa;rewrite turn5 in Pa;do 2 eexists;(split;[|split;[|exact Pa]]).
 - discriminate.
 - revert Nr. unfold lin3x28_full.qeFull,lin3x28_full.frontFull,lin3x07_short.qeShort. destruct (Nat.even _);cbn [lin3x03_tape.slack];clear;lia.
 - unfold lin3x28_full.frontFull. destruct (Nat.even _);discriminate.
 - exact Nr.
Qed.
End Laws.
End lin3c5_root.
