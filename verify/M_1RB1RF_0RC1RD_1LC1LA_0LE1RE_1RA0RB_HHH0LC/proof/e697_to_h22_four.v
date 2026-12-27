(* 20 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require TM.
From L3 Require Import d0_to_e12_ret d31_to_e16_pi e105_to_e707_train e110_to_h08_path e111_to_e612_bound e17_to_f74_low e184_to_e227_upper
 e20_to_ex5_tie e224_to_e483_uniform e227_to_e335_child e229_to_e302_slope e229_to_e549_four e232_to_e493_land e235_to_e538_residue e239_to_e506_start
 e246_to_h10_exit e246_to_i25_sizes e259_to_i38_budget e267_to_e581_range e26_to_e485_digits e272_to_h69_last e27_to_e28_merge e27_to_e38_up
 e27_to_xv8_fall e290_to_e549_weight e305_to_e311_small e309_factors_to_numbers e30_to_e40_chk e313_to_e593_input e318_to_e675_turn e343_to_e695_law
 e38_to_e579_speed e39_to_w08_pow e409_to_h50_bridge e424_to_e581_prices e445_to_i49_final e448_to_f23_slots e491_to_e706_join e499_to_e512_hit
 e503_to_e538_tests e505_to_e537_single e516_to_e715_compare e534_to_e575_words e547_to_h17_limit e554_to_e596_variation e565_to_exv_law
 e648_to_x93_return e652_to_i37_row e674_to_i47_put e678_to_e716_rear e679_to_e695_base e697_to_e698_second e714_to_x04_gap e725_space_to_space
 e74_to_e196_spill e83_to_e89_tokj e89_to_e701_range e92_to_e509_factor ex6_to_h24_blank f17_to_h93_rows h17_to_h17_e595_range h20_to_h30_restart
 h32_to_x21_row m1_to_m2_reent.
From L3 Require lin3ex6_far.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e697_seven.
Import lin3e547_product lin3e671_law lin3e697_bridge lin3e697_power lin3e697_pair lin3e696_law.
Local Open Scope Z_scope.
Local Opaque increase startMass limitMass lin3e309_factors.base_power lin3e309_factors.root_power lin3h17_e546_gate.rootLimit lin3e83_law.pK
 lin3e35_kap.P0K rootDate Z.pow.
Theorem root_seven : rootDate 7=3391%nat /\ rootCase 7 (rootDate 7).
Proof.
 destruct (paid_pair 1695) as [A B].
 assert (P:0<=paired) by (vm_compute;discriminate).
 assert (U:increase (2*1695)<=2^125402) by (rewrite A;exact paired_upper).
 assert (L:2^125438<=increase (S (2*1695))) by (rewrite B;exact paired_lower).
 destruct (exponent_window 7 (2*1695) 125402 125438
   ltac:(rewrite scale_seven;vm_compute;discriminate) ltac:(vm_compute;discriminate) ltac:(vm_compute;discriminate)
   ltac:(rewrite scale_seven;vm_compute;discriminate) ltac:(rewrite scale_seven;vm_compute;discriminate) U L) as [X Y].
 refine (root_squeeze 7 (2*1695) (le_S _ _ (le_n 6)) _ _ X Y).
 - rewrite A. exact (Z.pow_nonneg _ _ P).
 - exact (Z.le_trans _ _ _ (Z.pow_nonneg 2 _ ltac:(vm_compute;discriminate)) L).
Qed.
End lin3e697_seven.

Module lin3e718_paid.
Import Individual62 lin3r_rules lin3e38_lvl lin3e223_place lin3e227_upper lin3e257_measured lin3e504_hist lin3e525_tick lin3e573_order lin3e659_bound
 lin3e671_law lin3e714_train lin3e715_saved lin3e716_rear lin3e717_paid lin3e718_object lin3e594_prefix.
Local Open Scope nat_scope.
Local Opaque rootDate valueAt wideMarker.
Definition validMarks k u m :=
 let gs:=passGaps (lowD k 3) (due k 0) u m in
 length gs=m /\ Forall (taggedGap (upperP k)) gs.
Lemma remaining_marks k u m j :
 let gs:=skipn j (passGaps (lowD k 3) (due k 0) u m) in
 validMarks k u m -> length gs=m-j /\ Forall (taggedGap (upperP k)) gs.
Proof.
 intros gs [L G]. split;[unfold gs;now rewrite length_skipn,L|].
 rewrite <-(firstn_skipn j _) in G. apply Forall_app in G. exact (proj2 G).
Qed.
End lin3e718_paid.

Module lin3e719_init.
Import Individual62 lin3e9_unit lin3e20_zone lin3e35_kap lin3e38_lvl lin3e41_tow lin3e223_place lin3e257_measured lin3e504_hist lin3e573_order
 lin3e669_origin lin3e671_law lin3e715_saved lin3e594_prefix lin3e259_index lin3e546_gate lin3e548_cut lin3e504_update lin3e718_paid lin3e530_ledger
 lin3e11_inv lin3e717_cap lin3e717_digits.
Local Open Scope nat_scope.
Local Opaque rootDate valueAt lin3e659_bound.wideMarker lin3e27_geo.lam2.
Lemma last_valid k C :
 let d:=lowD k 3 in let r:=due k 0 in let v:=C-1 in
 6<=k -> lin3e548_cut.firstOver k C -> 1<=C ->
 (valueAt d r v (markerAt 2 v)<=dM d)%Z.
Proof.
 intros d r v K F H.
 assert (J:markerAt 2 v<=v) by (unfold markerAt;pose proof (Nat.Div0.mul_div_le (v+1) 2);lia).
 unfold d,r. rewrite bottom_price by lia. unfold lin3h15_e504_update.mark. rewrite written_value by lia.
 exact (proj1 (limit_iff k v ltac:(lia)) (proj1 F v ltac:(unfold v;lia))).
Qed.
Theorem initial_marks k :
 let C:=rootDate k in 6<=k -> validMarks k C (markerAt 2 C).
Proof.
 intros C K. set (v:=C-1). set (d:=lowD k 3). set (r:=due k 0).
 pose proof (proj1 (room_digits k C 0 K (le_n _) (Nat.le_0_l _))) as Age.
 unfold clearanceExp in Age.
 pose proof (last_valid k C K (root_date k K) ltac:(lia)) as T. fold d r v in T.
 destruct (bottom_ready k K) as [[D [_ [B _]]] A].
 unfold validMarks,passGaps,gapsOf,saved,ledger,tagged. fold d r v.
 split;[rewrite !length_map,length_seq;reflexivity|].
 rewrite !Forall_map. apply Forall_forall. intros i I. apply in_seq in I.
 assert (M:i<=markerAt 2 v /\ markerAt 2 v<v).
 { unfold v,markerAt in *. pose proof (Nat.div_mod C 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound C 2 ltac:(lia)).
   pose proof (Nat.Div0.mul_div_le (C+1) 2).
   replace (C-1+1) with C by lia. lia. }
 change (taggedGap (upperP k) (Z.to_N (KR (upperP k)+4-3*valueAt d r v i))).
 apply tagged_price.
 - exact (regPL k 1 ltac:(lia)).
 - apply Nat.mod_divide;[lia|]. exists (PK k+2). unfold upperP,Pnx. lia.
 - split;[exact (floor_root k v i K ltac:(lia))|].
   exact (Z.le_trans _ _ _ (mark_order d r v i v (markerAt 2 v) D B ltac:(lia) ltac:(lia)
     (le_n _) (proj1 M)) (Z.le_trans _ _ _ T (proj1 (proj2 (proj2 (proj2 A)))))).
 - exact (marker_digit k v i K ltac:(lia)).
Qed.
End lin3e719_init.

Module lin3f56_lean.
Import lin3e9_unit lin3e38_sz lin3e41_tow lin3e111_marg lin3e123_tg lin3e227_upper lin3e573_order lin3e665_align lin3e714_train lin3e0_fastphi
 lin3e669_align lin3e657_gap lin3e659_bound lin3e664_prefix lin3e707_cost lin3e717_paid lin3e318_three lin3e717_lean lin3e725_tag lin3e93_sweep
 lin3e717_cap lin3e108_end lin3f27_link.
Local Open Scope Z_scope.
Local Opaque lin3e671_law.rootDate lin3e38_k2.kap2K lin3e653_start.horizonX lin3e554_source.initialUpper valueAt wideMarker p4.
Definition clearOK d r (u0:nat) := forall (u y:nat),
 let P:=dP d in let x:=valueAt d r u (wideMarker d r u) in
 (u0<=u)%nat -> (y<=lin3e714_train.limit P)%nat -> 64*BQ y<=x-tollL P \/ 64*BQ y<=tollL P-x.
Lemma old_value d r u j : plainRow d r -> rapid d -> (j<u)%nat ->
 0<=3*valueAt d r (u-1) j<=valueAt d r u j.
Proof.
 intros A (La & Ka & _) J. pose proof (proj1 A) as V.
 pose proof (floor_value d r (u-1) j V ltac:(lia)) as F.
 pose proof (proj1 (proj2 (proj2 (proj2 (proj1 V))))) as Lo.
 pose proof (aged_mark d r (u-1) j (proj1 V) ltac:(lia)) as E.
 replace (S (u-1)) with u in E by lia. nia.
Qed.
Theorem lean_general d r u0 : plainRow d r -> rapid d -> (3<=u0)%nat -> leanOK d r u0.
Proof.
 intros A Rp U3 u y h P x D g U Y H.
 pose proof (proj1 A) as V. pose proof (proj1 (usable d r u V)) as B. fold h in B.
 pose proof (Nat.Div0.mul_div_le u 2).
 pose proof (proj1 (proj2 V)) as L. change (RegSz P) in L.
 destruct (lean_cost P x _ L H (old_value d r u h A Rp ltac:(lia))) as (Positive & T & G).
 split;[exact T|].
 fold D in G,Positive. set (z:=valueAt d r (u-1) h) in *.
 assert (E:g=KR P+4-3*z-4*D-12).
 { unfold g,gapAt. change (Z.of_N (Z.to_N (KR P+4-3*z))-4*D-12=KR P+4-3*z-4*D-12).
   rewrite Z2N.id by exact Positive. reflexivity. }
 rewrite E. apply end_form.
 - pose proof (small_cost P y ltac:(pose proof (proj1 L);lia) Y). lia.
 - pose proof (plain_digit d r (u-1) h A ltac:(lia)) as Digit. fold z in Digit.
   pose proof (proj1 (proj2 A)) as P4. fold P in P4.
   pose proof (Nat.div_mod P 4 ltac:(lia)) as Pq. rewrite P4 in Pq.
   assert (R:KR P mod 4=0) by (rewrite (KR_R _ L);lia).
   lia.
Qed.
Theorem paid_general d r u0 : plainRow d r -> rapid d -> (3<=u0)%nat -> clearOK d r u0 ->
 paidOK d r u0 /\ midOK d r u0.
Proof.
 intros A Rp U3 Cl. pose proof (proj1 A) as V.
 pose proof (proj1 (proj2 V)) as L. pose proof (proj1 (proj2 A)) as P4.
 split.
 - intros u y h P x U J Y T.
   destruct (usable d r u V) as (B & _ & Bd). fold h in B,Bd.
   pose proof (Nat.Div0.mul_div_le u 2).
   pose proof (Cl u y U Y) as D. fold P in D. fold h in D. fold x in D. pose proof (BQ_ge y).
   apply end_form.
   + specialize (Bd (h-1)%nat ltac:(lia)).
     pose proof (old_value d r u (h-1) A Rp ltac:(lia)) as O.
     pose proof (mark_across d r u (h-1) (proj1 V) ltac:(lia)) as E.
     replace (S (h-1)) with h in E by lia. fold x in E.
     change (RegSz P) in L. fold P in Bd.
     rewrite (AP_R _ L) in Bd. pose proof (L_A P L).
     unfold tollL in *. rewrite (UK_R P L) in *. rewrite p4_eq. lia.
   + pose proof (plain_digit d r u h A ltac:(lia)) as E. fold x in E.
     fold P in P4. change (RegSz P) in L.
     pose proof (Nat.div_mod P 4 ltac:(lia)) as Pq. rewrite P4 in Pq.
     assert (F:tollL P mod 4=0) by (unfold tollL;rewrite (UK_R P L);lia). lia.
 - intros u y K h P x U Y E (J & G & _).
   pose proof (Cl u y U Y) as D. fold P in D. fold h in D. fold x in D. pose proof (BQ_ge y).
   rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6.
   change (0<=UKg K-(UKg P-x)) in G.
   rewrite (UKg_gen _ (proj1 J)),UKg_C in G. fold (tollL P) in G. lia.
Qed.
Theorem lean_triple d r u0 : plainRow d r -> rapid d -> (3<=u0)%nat -> clearOK d r u0 ->
 paidOK d r u0 /\ midOK d r u0 /\ leanOK d r u0.
Proof.
 intros A Rp U3 Cl. destruct (paid_general d r u0 A Rp U3 Cl) as [Hp Hm].
 exact (conj Hp (conj Hm (lean_general d r u0 A Rp U3))).
Qed.
End lin3f56_lean.

Module lin3f57_third.
Import lin3e38_lvl lin3e318_three lin3e39_inst lin3e41_fin lin3e305_room lin3e318_ratio.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e93_sweep.p4.
Lemma third_rapid k : (3<=k)%nat -> rapid (d4K k 0 0 0).
Proof.
 intro H. split;[change (16<=lamT 2);vm_compute;discriminate|].
 exact (conj (kap_all k 2 H) (toll_ratio _ (regPL k 3 H))).
Qed.
End lin3f57_third.

Module lin3f57_clear.
Import lin3e9_inv lin3e38_sz lin3e39_inst lin3e41_tow lin3e111_marg lin3e227_upper lin3e714_train lin3b1_jump lin3e659_bound lin3e664_prefix
 lin3e725_tag lin3f56_lean lin3e726_digits.
Local Open Scope Z_scope.
Local Opaque lin3e671_law.rootDate lin3e38_k2.kap2K lin3e653_start.horizonX lin3e554_source.initialUpper lin3e573_order.valueAt wideMarker
 lin3e93_sweep.p4.
Definition scaleOK (P:nat) c (a:nat) :=
 forall y:nat,(y<=lin3e714_train.limit P)%nat -> 192*BQ y+Z.abs (9*Z.of_nat P+20+3*c)<=4^Z.of_nat a.
Theorem clear_general d r c (a cap u0:nat) :
 let P:=dP d in
 plainRow d r -> (4|dlam d) ->
 (forall t,(2*S t<=cap)%nat -> (dkap d+(dlam d-1)*c) mod mZ t=0) ->
 (2*a<=cap)%nat -> (a<=P)%nat -> (2*a<=u0)%nat -> scaleOK P c a ->
 clearOK d r u0.
Proof.
 intros P A Dv Res Cap AP U0 Sc u y P' x U Y. change P' with P in *.
 pose proof (proj1 A) as V. pose proof (proj1 (usable d r u V)) as B.
 pose proof (Nat.Div0.mul_div_le u 2).
 destruct (clock_digits d r c cap (wideMarker d r u) a u (proj1 V) Dv Res ltac:(lia) Cap) as [w W].
 fold x in W.
 pose proof (proj1 (proj2 V)) as L. change (RegSz P) in L.
 destruct (pow4_div a P AP) as [b Bq].
 pose proof (L_A P L) as G. specialize (Sc y Y).
 unfold tollL. rewrite (UK_R P L).
 set (M:=4^Z.of_nat a) in *.
 assert (E:3*(8*Z.of_N (LpN P)-3*Z.of_nat P-4-x)=(32*b-3*w)*M-(9*Z.of_nat P+20+3*c)) by lia.
 set (z:=32*b-3*w) in *.
 assert (M0:0<=M) by (unfold M;apply Z.pow_nonneg;lia).
 destruct (Z_lt_ge_dec z 0);[left|right].
 - pose proof (Z.mul_le_mono_nonneg_r z (-1) M ltac:(clear - Dv M M0;lia) ltac:(clear - Dv l z;lia)). lia.
 - assert (z<>0) by (intro N;rewrite N in E;lia).
   pose proof (Z.mul_le_mono_nonneg_r 1 z M ltac:(clear - Dv M M0;lia) ltac:(clear - Dv H0 g z;lia)). lia.
Qed.
End lin3f57_clear.

Module lin3f62_scale.
Import lin3e9_inv lin3e20_zone lin3e35_kap lin3e35_hcr lin3e38_k2 lin3e38_lvl lin3e111_marg lin3e123_tg lin3e714_train lin3f56_lean lin3f57_clear
 lin3e735_plain lin3e39_inst lin3e41_fin lin3e42_fast lin3e566_law lin3f57_third.
Local Open Scope Z_scope.
Local Opaque lin3e671_law.rootDate kap2K lin3e653_start.horizonX lin3e554_source.initialUpper lin3e573_order.valueAt lin3e659_bound.wideMarker
 lin3e93_sweep.p4.
Lemma conl_closed n : CONLf n=18*Z.of_nat n+13-64*4^Z.of_nat n.
Proof.
 unfold CONLf.
 replace (Z.of_nat (S (2*n+4))) with (Z.succ (Z.of_nat (S (2*n+3)))) by lia.
 rewrite Z.pow_succ_r by lia. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
 set (a:=4^Z.of_nat n). set (b:=4^Z.of_nat (S (2*n+3))).
 replace (54*Z.of_nat n+39-48*(4*a)-8*b+2*(4*b)) with ((18*Z.of_nat n+13-64*a)*3) by ring.
 apply Z.div_mul. lia.
Qed.
Lemma residue_shift m kp l c e : m<>0 -> (kp+(l-1)*c) mod m=0 -> (m|e) -> (kp+(l-1)*(c+e)) mod m=0.
Proof.
 intros N R D. apply (Z.mod_divide _ _ N). apply (Z.mod_divide _ _ N) in R.
 replace (kp+(l-1)*(c+e)) with ((kp+(l-1)*c)+(l-1)*e) by ring.
 apply Z.divide_add_r;[exact R|apply Z.divide_mul_r;exact D].
Qed.
Local Opaque lamT kapT cT.
Lemma third_poly k y :
 (6<=k)%nat -> (y<=lin3e714_train.limit (PL k 3))%nat ->
 BQ y<=2^107*(4^Z.of_nat k)^8.
Proof.
 intros K Y. pose proof (P_u k ltac:(lia)) as F.
 set (X:=4^Z.of_nat k) in *.
 assert (A:0<X) by (unfold X;apply Z.pow_pos_nonneg;lia).
 assert (V:Z.of_nat (4*PL k 3+16)+1<=4096*X) by (cbn [PL];unfold Pnx;lia).
 assert (M:Z.of_nat y+2<=(4096*X)^2).
 { unfold lin3e714_train.limit in Y. rewrite Nat.pow_2_r in Y. apply Nat2Z.inj_le in Y.
   rewrite Nat2Z.inj_mul in Y. set (z:=Z.of_nat (4*PL k 3+16)) in *.
   assert (H:1<=z) by (unfold z;lia).
   transitivity ((z+1)^2);[nia|apply Z.pow_le_mono_l;lia]. }
 refine (Z.le_trans _ _ _ (BQ_poly y) _).
 transitivity (2048*((4096*X)^2)^4).
 - apply Z.mul_le_mono_nonneg_l;[lia|apply Z.pow_le_mono_l;lia].
 - apply Z.eq_le_incl. ring.
Qed.
Lemma line_pow k : (6<=k)%nat -> 128*Z.of_nat k<4^Z.of_nat k.
Proof. intro K. induction K as [|k K IH];[vm_compute;reflexivity|]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia. Qed.
Lemma exponent_room k : (6<=k)%nat ->
 (2*(8*k+64)<=PbK k /\ 8*k+64<=PL k 3)%nat.
Proof.
 intro K. pose proof (lK_Z k ltac:(lia)) as G.
 assert (E:4^Z.of_nat k=2^Z.of_nat k*2^Z.of_nat k) by (rewrite <-Z.pow_mul_l;reflexivity).
 pose proof (Z.pow_gt_lin_r 2 (Z.of_nat k) ltac:(lia) ltac:(lia)) as L.
 set (Y:=2^Z.of_nat k) in *. assert (H:128*Z.of_nat k<4^Z.of_nat k) by exact (line_pow k K).
 cbn [PL]. unfold Pnx,PK,PbK,P0K. lia.
Qed.
End lin3f62_scale.

Module lin3i43_lean.
Import lin3e9_inv lin3e20_zone lin3e27_geo lin3e35_kap lin3e35_hcr lin3e38_k2 lin3e38_lvl lin3e41_tow lin3e111_marg lin3e123_tg lin3e714_train
 lin3e725_tag lin3f27_link lin3f56_lean lin3f57_clear lin3e318_three lin3e39_inst lin3e41_fin lin3e42_fast lin3f62_scale.
Local Open Scope Z_scope.
Local Opaque lin3e671_law.rootDate kap2K lin3e653_start.horizonX lin3e554_source.initialUpper lin3e573_order.valueAt lin3e659_bound.wideMarker
 lin3e93_sweep.p4.
Fixpoint czT (k i:nat) : Z := match i with O=>c2z k | S j=>17+18*Z.of_nat (PL k (S j))+10*czT k j end.
Fixpoint eT (k i:nat) : Z := match i with O=>0 | S j=>64*4^Z.of_nat (PL k (S j))+10*eT k j end.
Lemma cz_constf k i : czT k i=cTf k i+eT k i.
Proof.
 induction i as [|i IH];[cbn [czT cTf eT];ring|]. cbn [czT cTf eT]. rewrite IH,conl_closed. ring.
Qed.
Lemma cz_const k i : (3<=k)%nat -> czT k i=cT k i+eT k i.
Proof. intro K. rewrite <-(cTf_eq k i K). apply cz_constf. Qed.
Lemma pl_grow k i : (PL k 1+8*i<=PL k (S i))%nat.
Proof. induction i as [|i IH];[lia|]. change (PL k (S (S i))) with (Pnx (PL k (S i))). unfold Pnx. lia. Qed.
Lemma e_div k i t : (S t<=PL k 1)%nat -> (mZ t|eT k i).
Proof.
 intro L. induction i as [|i IH];[exists 0;reflexivity|]. cbn [eT].
 apply Z.divide_add_r;[|apply Z.divide_mul_r;exact IH]. apply Z.divide_mul_r.
 pose proof (pl_grow k i) as G.
 exists (4^Z.of_nat (PL k (S i)-S t)). unfold mZ. rewrite <-Z.pow_add_r by lia. f_equal. lia.
Qed.
Lemma cz_residue k i t : (3<=k)%nat -> (2*S t<=PbK k)%nat -> (kapT k i+(lamT i-1)*czT k i) mod mZ t=0.
Proof.
 intros K T. pose proof (res_tower k t i K T) as R.
 assert (N0:mZ t<>0) by (unfold mZ;apply Z.pow_nonzero;lia).
 rewrite (cz_const k i K).
 assert (L1:(S t<=PL k 1)%nat) by (cbn [PL];unfold Pnx,PK,PbK in *;lia).
 exact (residue_shift _ _ _ _ _ N0 R (e_div k i t L1)).
Qed.
Lemma lam_divides i : (4|lamT i).
Proof.
 induction i as [|i [q IH]];[exists 17079353344;reflexivity|].
 rewrite lamT_S. unfold lamNext. rewrite IH. exists (4*(q*muL (q*4))^2). ring.
Qed.
Lemma pl_up k i : Z.of_nat (PL k (S i))+3<=4^Z.of_nat i*(Z.of_nat (PL k 1)+3).
Proof.
 induction i as [|i IH];[change (4^Z.of_nat 0) with 1;lia|].
 change (PL k (S (S i))) with (Pnx (PL k (S i))). unfold Pnx.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
Lemma cz_abs k i B : Z.abs (c2z k)<=B -> 12*(Z.of_nat (PL k 1)+3)+17<=B ->
 Z.abs (czT k i)<=16^Z.of_nat i*B.
Proof.
 intros B0 B1. induction i as [|i IH];[change (16^Z.of_nat 0) with 1;cbn [czT];lia|].
 cbn [czT]. pose proof (pl_up k i) as U.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
 assert (T0:1<=4^Z.of_nat i) by (apply Z.pow_le_mono_r with (b:=0) (a:=4) (c:=Z.of_nat i);lia).
 assert (T1:4^Z.of_nat i<=16^Z.of_nat i).
 { apply Z.pow_le_mono_l. lia. }
 set (T:=4^Z.of_nat i) in *. set (S6:=16^Z.of_nat i) in *. set (c:=czT k i) in *.
 set (Q:=Z.of_nat (PL k (S i))) in *. set (Q0:=Z.of_nat (PL k 1)) in *.
 assert (Qn:0<=Q0) by (unfold Q0;lia). assert (Qm:0<=Q) by (unfold Q;(clear;lia)). clearbody T S6 c Q Q0.
 assert (A1:Q<=T*(Q0+3)) by lia.
 assert (A2:T*(Q0+3)<=S6*(Q0+3)) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (A3:S6*(12*(Q0+3)+17)<=S6*B) by (apply Z.mul_le_mono_nonneg_l;lia).
 lia.
Qed.
Theorem scale_ok_any k i : (6<=k)%nat -> scaleOK (PL k (S i)) (czT k i) (8*k+64+8*i).
Proof.
 intros K y Y. pose proof (P_u k ltac:(lia)) as F. pose proof (lK_Z k ltac:(lia)) as G.
 set (X:=4^Z.of_nat k) in *.
 assert (X7:4^6<=X) by (unfold X;apply Z.pow_le_mono_r;lia). change (4^6) with 4096 in X7.
 set (T:=4^Z.of_nat i).
 assert (T0:1<=T) by (unfold T;apply Z.pow_le_mono_r with (b:=0) (a:=4) (c:=Z.of_nat i);lia).
 pose proof (pl_up k i) as U. fold T in U.
 assert (Q0:Z.of_nat (PL k 1)=4*Z.of_nat (PK k)+8) by (cbn [PL];unfold Pnx;lia).
 assert (M:Z.of_nat y+2<=(T*(256*X))^2).
 { unfold lin3e714_train.limit in Y. rewrite Nat.pow_2_r in Y. apply Nat2Z.inj_le in Y.
   rewrite Nat2Z.inj_mul in Y. set (z:=Z.of_nat (4*PL k (S i)+16)) in *.
   assert (H:1<=z) by (unfold z;lia).
   assert (Hz:z+1<=T*(256*X)).
   { unfold z. rewrite Nat2Z.inj_add,Nat2Z.inj_mul. change (Z.of_nat 4) with 4. change (Z.of_nat 16) with 16.
     assert (A:T*(4*(Z.of_nat (PL k 1)+3)+5)<=T*(256*X)) by (apply Z.mul_le_mono_nonneg_l;lia).
     clear - U A T0. lia. }
   transitivity ((z+1)^2);[clear - Y H;nia|apply Z.pow_le_mono_l;clear - H Hz;lia]. }
 assert (Bq:BQ y<=2048*((T*(256*X))^2)^4).
 { refine (Z.le_trans _ _ _ (BQ_poly y) _). apply Z.mul_le_mono_nonneg_l;[lia|apply Z.pow_le_mono_l;lia]. }
 assert (D:4^Z.of_nat (8*k+64+8*i)=2^128*(X^8*T^8)).
 { unfold X,T. rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul,!Z.pow_add_r by (clear - K T T0 X X7;lia).
   rewrite (Z.mul_comm (Z.of_nat 8) (Z.of_nat k)),(Z.mul_comm (Z.of_nat 8) (Z.of_nat i)),!Z.pow_mul_r by (clear - K;lia).
   change (Z.of_nat 64) with 64. change (Z.of_nat 8) with 8. ring. }
 rewrite D.
 assert (E:((T*(256*X))^2)^4=2^64*(X^8*T^8)) by ring. rewrite E in Bq. clear E D M.
 set (B:=397*X+Z.of_N (lK k)+8+12*(Z.of_nat (PL k 1)+3)+17).
 pose proof (cz_abs k i B ltac:(unfold c2z,B;fold X;(clear - F G Q0 T T0 X X7;lia)) ltac:(unfold B;(clear - G T T0 X X7;lia))) as Ca.
 assert (E16:16^Z.of_nat i=T^2) by (unfold T;rewrite <-Z.pow_mul_r by (clear;lia);rewrite (Z.mul_comm (Z.of_nat i) 2),Z.pow_mul_r by (clear;lia);reflexivity). rewrite E16 in Ca.
 assert (X8:X<=X^8) by (rewrite <-(Z.pow_1_r X) at 1;apply Z.pow_le_mono_r;(clear - X X7;lia)).
 assert (T2:T<=T^2) by (rewrite <-(Z.pow_1_r T) at 1;apply Z.pow_le_mono_r;lia).
 assert (T8:T^2<=T^8) by (apply Z.pow_le_mono_r;(clear - T T0;lia)).
 set (c:=czT k i) in *. set (Q:=Z.of_nat (PL k (S i))) in *. set (Qa:=Z.of_nat (PL k 1)) in *.
 set (t2:=T^2) in *. set (t8:=T^8) in *. set (x8:=X^8) in *. set (q:=BQ y) in *.
 assert (W1:9*Q+20<=t8*(9*(Qa+3)+20)).
 { assert (A:T*(Qa+3)<=t8*(Qa+3)) by (apply Z.mul_le_mono_nonneg_r;(clear - F Q0 Qa T T0 T2 T8 X X7 t2 t8;lia)). clear - A Q Q0 Qa T T0 U X X7 t8;lia. }
 assert (W2:3*Z.abs c<=t8*(3*B)).
 { assert (A:t2*B<=t8*B) by (apply Z.mul_le_mono_nonneg_r;[unfold B;(clear - F G Q0 Qa T T0 X X7;lia)|exact T8]). clear - A B Ca T T0 X X7 c t2 t8;lia. }
 assert (W3:Z.abs (9*Q+20+3*c)<=t8*(9*(Qa+3)+20+3*B)) by (clear - W1 W2;lia).
 assert (W4:192*2048*2^64*x8+(9*(Qa+3)+20+3*B)<=2^128*x8).
 { unfold B. change (2^64) with 18446744073709551616. change (2^128) with 340282366920938463463374607431768211456.
   clear - X7 X8 F G Q0. lia. }
 assert (W5:t8*(192*2048*2^64*x8+(9*(Qa+3)+20+3*B))<=t8*(2^128*x8)) by (apply Z.mul_le_mono_nonneg_l;[clear - T0 T2 T8;lia|exact W4]).
 clearbody t8 x8 q c Q Qa B. clear - Bq W3 W5.
 change (2^64) with 18446744073709551616 in *. change (2^128) with 340282366920938463463374607431768211456 in *. nia.
Qed.
Lemma room_any k i : (6<=k)%nat -> (i<=k)%nat ->
 (2*(8*k+64+8*i)<=PbK k /\ 8*k+64+8*i<=PL k (S i))%nat.
Proof.
 intros K I. destruct (exponent_room k K) as [_ _]. pose proof (lK_Z k ltac:(lia)) as G.
 assert (E:4^Z.of_nat k=2^Z.of_nat k*2^Z.of_nat k) by (rewrite <-Z.pow_mul_l;reflexivity).
 pose proof (Z.pow_gt_lin_r 2 (Z.of_nat k) ltac:(lia) ltac:(lia)) as L.
 set (Y:=2^Z.of_nat k) in *. assert (H:128*Z.of_nat k<4^Z.of_nat k) by exact (lin3f62_scale.line_pow k K).
 pose proof (pl_grow k i) as Gr.
 split;[unfold PbK,P0K;lia|]. revert Gr. cbn [PL]. unfold Pnx,PK,P0K. lia.
Qed.
Theorem lean_any d r k i (u0:nat) :
 (6<=k)%nat -> (i<=k)%nat -> dP d=PL k (S i) -> dlam d=lamT i -> dkap d=kapT k i ->
 plainRow d r -> rapid d -> (2*(8*k+64+8*i)<=u0)%nat ->
 clearOK d r u0 /\ paidOK d r u0 /\ midOK d r u0 /\ leanOK d r u0.
Proof.
 intros K I EP EL EK A Rp U0. destruct (room_any k i K I) as [Cap AP].
 assert (Cl:clearOK d r u0).
 { refine (clear_general d r (czT k i) (8*k+64+8*i) (PbK k) u0 A ltac:(rewrite EL;exact (lam_divides i)) _ Cap
     ltac:(rewrite EP;exact AP) U0 ltac:(rewrite EP;exact (scale_ok_any k i K))).
   intros t T. rewrite EL,EK. exact (cz_residue k i t ltac:(lia) T). }
 exact (conj Cl (lean_triple d r u0 A Rp ltac:(lia) Cl)).
Qed.
End lin3i43_lean.

Module lin3h68_root.
Import lin3e9_unit lin3e27_geo lin3e35_kap lin3e38_sz lin3e38_lvl lin3e38_k2 lin3e38_fin lin3e41_tow lin3e83_law lin3e223_place lin3e227_upper
 lin3e257_measured lin3e259_index lin3e309_factors lin3e504_band lin3e546_gate lin3e547_product lin3e547_unit lin3e547_bounds lin3e550_scale
 lin3e570_row lin3e573_order lin3e653_find lin3e669_origin lin3e671_law lin3e697_bridge lin3e697_power lin3e697_mass lin3e92_crossz lin3h15_base
 lin3h15_e504_hist lin3h17_e546_gate lin3h17_e546_cut lin3h17_limit.
Local Open Scope Z_scope.
Definition startMassL (b:Line) ka := vL lam2 (kap2K ka) (@lin3h15_e504_hist.due b ka 0%nat).
Definition limitL (b:Line) ka Q := @lin3h17_e546_gate.rootLimit b ka Q.
Definition firstOverL (b:Line) k C := (forall q, (q<C)%nat -> limitL b k q) /\ ~limitL b k C.
Definition rootDateL (b:Line) k :=
 boundary_at (fun u=>(increase u*startMassL b k<=?limitMass k)%Z) (S (P0K k)).
Definition rootFirstL (b:Line) k C :=
 let d:=lowD k 3 in let x:=rowPrice d (@lin3h15_e504_hist.due b k 0%nat) C in
 tollL (dP d)<=x \/ ((C mod 2=1)%nat /\ AP (dP d)<x).
Definition rootEmptyL (b:Line) k C :=
 (C mod 2=0)%nat /\ valueAt (lowD k 3) (@lin3h15_e504_hist.due b k 0%nat) C (markerAt 2 C)<=AP (upperP k).
Theorem full_limitL b ka Q :
 limitL b ka Q <-> increase Q*startMassL b ka<=limitMass ka.
Proof.
 unfold limitL,lin3h17_e546_gate.rootLimit,increase,startMassL,limitMass. cbv zeta.
 set (m:=markerAt 2 Q).
 assert (H:(m<=Q)%nat) by (unfold m,markerAt;pose proof (Nat.Div0.mul_div_le (Q+1) 2);lia).
 replace (lam2^Z.of_nat Q) with (lam2^Z.of_nat m*lam2^Z.of_nat (Q-m)).
 2:{ rewrite <-Z.pow_add_r by lia. f_equal. lia. }
 generalize (vL lam2 (kap2K ka) (M2K ka)). generalize (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due b ka 0%nat)).
 intros t M.
 replace (muL lam2^Z.of_nat m*(lam2^Z.of_nat m*lam2^Z.of_nat (Q-m)*t))
    with (lam2^Z.of_nat m*(muL lam2^Z.of_nat m*lam2^Z.of_nat (Q-m)*t)) by ring.
 rewrite <-Z.mul_le_mono_pos_l by (apply Z.pow_pos_nonneg;unfold lam2;lia). reflexivity.
Qed.
Lemma start_regular ka : startMassL false ka=startMass ka.
Proof. unfold startMassL. symmetry. apply initial_eq. Qed.
Definition seedFactor (b:Line) : Z := if b then 16336 else 1.
Lemma mass_scale b ka : (6<=ka)%nat -> startMass ka=seedFactor b*startMassL b ka.
Proof.
 intro K. destruct b.
 - rewrite initial_eq. exact (seed_scale ka K).
 - unfold seedFactor. rewrite Z.mul_1_l. symmetry. exact (start_regular ka).
Qed.
Lemma factor_range b : 1<=seedFactor b<=16336.
Proof. destruct b;unfold seedFactor;lia. Qed.
Lemma start_positive b ka : (6<=ka)%nat -> 0<startMassL b ka.
Proof.
 intro K. pose proof (proj1 (proj2 (proj2 (initial_ratio ka K)))) as P.
 rewrite (mass_scale b ka K) in P. pose proof (factor_range b). nia.
Qed.
Lemma line_limit b ka Q : (6<=ka)%nat -> lin3e546_gate.rootLimit ka Q -> limitL b ka Q.
Proof.
 intros K H. apply full_limit in H. apply full_limitL. rewrite (mass_scale b ka K) in H.
 pose proof (factor_range b) as F. pose proof (start_positive b ka K) as SP.
 assert (A:0<=increase Q).
 { unfold increase. cbv zeta. apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;unfold muL,lam2;lia. }
 revert H. generalize (limitMass ka). generalize (increase Q) A. generalize (startMassL b ka) SP.
 generalize (seedFactor b) F. clear. intros f F s SP i A M H.
 assert (T:0<=i*s) by (apply Z.mul_nonneg_nonneg;lia).
 replace (i*(f*s)) with (f*(i*s)) in H by ring. nia.
Qed.
Lemma increase_step Q : 0<=increase Q /\ lam2*increase Q<=increase (S Q).
Proof.
 assert (L:0<=lam2) by (unfold lam2;lia). assert (M:lam2<=muL lam2) by (unfold muL,lam2;lia).
 pose proof (Nat.div_mod Q 2 ltac:(lia)) as D. pose proof (Nat.mod_upper_bound Q 2 ltac:(lia)) as R.
 set (a:=(Q/2)%nat) in *.
 assert (P:0<=paired^Z.of_nat a) by (apply Z.pow_nonneg;unfold paired,muL,lam2;lia).
 destruct (Nat.eq_dec (Q mod 2) 0) as [E|E].
 - assert (X:Q=(2*a)%nat) by lia. rewrite X.
   destruct (paid_pair a) as [A B]. rewrite A,B. split;[exact P|]. nia.
 - assert (X:Q=S (2*a)) by lia. rewrite X.
   assert (Y:S (S (2*a))=(2*S a)%nat) by lia. rewrite Y.
   destruct (paid_pair a) as [_ B]. destruct (paid_pair (S a)) as [A _]. rewrite A,B.
   rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
   split;[apply Z.mul_nonneg_nonneg;[exact P|lia]|].
   replace (paired*paired^Z.of_nat a) with (lam2*(paired^Z.of_nat a*muL lam2)) by (unfold paired;ring). lia.
Qed.
Lemma regular_limit b ka Q : (6<=ka)%nat -> limitL b ka (S Q) -> lin3e546_gate.rootLimit ka Q.
Proof.
 intros K H. apply full_limitL in H. apply full_limit. rewrite (mass_scale b ka K).
 pose proof (factor_range b) as F. pose proof (start_positive b ka K) as SP.
 destruct (increase_step Q) as [A B].
 revert H. generalize (limitMass ka). revert B. generalize (increase (S Q)). revert A. generalize (increase Q).
 revert SP. generalize (startMassL b ka). revert F. generalize (seedFactor b). unfold lam2. clear.
 intros f F s SP i A j B M H.
 assert (T:0<=i*s) by (apply Z.mul_nonneg_nonneg;lia).
 assert (U:68317413376*i*s<=j*s) by (apply Z.mul_le_mono_nonneg_r;lia).
 replace (i*(f*s)) with (f*(i*s)) by ring. nia.
Qed.
Theorem root_dateL b k : (7<=k)%nat -> firstOverL b k (rootDateL b k).
Proof.
 intro K.
 destruct (boundary_spec (fun u=>(increase u*startMassL b k<=?limitMass k)%Z) (S (P0K k)))
   as (_ & J & H). fold (rootDateL b k) in J,H. split.
 - intros i I. exact (proj2 (full_limitL b k i) (proj1 (Z.leb_le _ _) (H i I))).
 - destruct J as [J|J].
   + rewrite J. intro L. apply regular_limit in L;[|lia]. revert L.
     pose proof (pK_big k ltac:(lia)) as G.
     apply late_date;[lia|unfold pK in G;lia|unfold slow;fold (pK k);lia].
   + apply Z.leb_gt in J. intro L. apply full_limitL in L. lia.
Qed.
Lemma root_uniqueL b k C D : (6<=k)%nat -> firstOverL b k C -> firstOverL b k D -> C=D.
Proof.
 intros K X Y. destruct (lt_eq_lt_dec C D) as [[L|E]|L];[|exact E|].
 - exact (False_rect _ (proj2 X (proj1 Y C L))).
 - exact (False_rect _ (proj2 Y (proj1 X D L))).
Qed.
Theorem date_window b k : (7<=k)%nat -> (rootDate k<=rootDateL b k<=S (rootDate k))%nat.
Proof.
 intro K. pose proof (root_date k (PeanoNat.Nat.lt_le_incl _ _ K)) as [A B]. pose proof (root_dateL b k K) as F. split.
 - apply Nat.nlt_ge. intro L.
   exact (proj2 F (line_limit b k _ ltac:(lia) (A _ L))).
 - apply Nat.nlt_ge. intro L.
   exact (B (regular_limit b k _ ltac:(lia) (proj1 F _ L))).
Qed.
End lin3h68_root.

Module lin3h18_room.
Import lin3e83_law Znumtheory Zpow_facts lin3e221_loop lin3h05_origin lin3e137_cnt lin3e224_margin lin3e221_next.
Local Open Scope nat_scope.
Lemma exact_roomO o n Q :
 6<=level n -> (36*Z.of_nat Q+257+2*Z.of_nat (level n)<=pK (level n))%Z -> 8*Q+45<=lin3e137_cnt.kL (S n) -> roomAtO o n Q.
Proof.
 intros K H1 H2. unfold roomAtO,pairsO,indexO,countO. split.
 - unfold cntA.
   destruct o;cbn [lin3e368_origin.origin];destruct (Nat.even (S n));lia.
 - unfold lin3e224_margin.margin,smallIndex.
   destruct o;cbn [lin3e368_origin.origin];lia.
Qed.
End lin3h18_room.

Module lin3ex6u_c_h22_general.
Import Znumtheory Zpow_facts lin3e38_k2 lin3e93_sweep lin3h15_base lin3e41_tow lin3e503_direct lin3e238_range lin3e554_factor lin3e40_l3 lin3e41_fin
 lin3e39_inst lin3e20_zone lin3e514_deficit lin3e223_place lin3e302_pure lin3e27_geo lin3h15_e504_hist lin3h15_e504_band lin3h15_e505_survive
 lin3h17_e515_fund lin3h17_e546_order lin3h17_e546_cut lin3h17_e546_gate lin3h17_e549_bounds lin3e522_exact lin3h22_values.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque kap2K due lin3e257_exit.exitR lam3 kap3K lin3e237_amount.budget3 lin3e504_age.aged.
Section Line.
Context {LINE_ : Line}.
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Lemma value_band_at ka U v c : (7<=ka)%nat -> rootLimit ka (4*U+24) ->
 vL lam3 (kap3K ka) v=factor (upperP ka) lam2*(c*vL lam2 (kap2K ka) (due ka 0)) ->
 wt 0<=c<=wt U -> lo3K ka<=v<=M3K ka.
Proof.
 intros K H E [C0 C4]. assert (K6:(6<=ka)%nat) by lia.
 pose proof (lin3h20_adm.amount_band ka K (prior_limit ka 24 (4*U+24) K6 ltac:(lia) H)) as [Lo _].
 pose proof (lin3h20_adm.amount_mass ka K (prior_limit ka 11 (4*U+24) K6 ltac:(lia) H)) as MA.
 rewrite core_mass in MA by exact K6.
 pose proof (third_range ka _ ltac:(lia) (core_tiny_at ka U K6 H)) as [[_ Hi] _].
 pose proof (third_range ka _ ltac:(lia) (lin3h20_admt.core_tiny ka K6 (prior_limit ka 24 (4*U+24) K6 ltac:(lia) H))) as [_ P0].
 rewrite <-(lin3h20_adm.amount_exact ka K (prior_limit ka 11 (4*U+24) K6 ltac:(lia) H)),MA in P0.
 pose proof (triple_factor ka (lin3h20_admt.core0 ka U) ltac:(lia)) as T. cbv zeta in T.
 rewrite <-factor3,core_mass in T by exact K6.
 pose proof lam3_ge as G. pose proof (wt_pos 0) as W0.
 revert E MA T P0. generalize (vL lam2 (kap2K ka) (due ka 0)). generalize (factor (upperP ka) lam2).
 intros f m E MA T P0.
 assert (Y:0<=f*m).
 { replace (f*(wt 0*m)) with (wt 0*(f*m)) in P0 by ring. exact (proj1 (Z.mul_nonneg_cancel_l _ _ W0) P0). }
 replace (f*(c*m)) with (c*(f*m)) in E by ring. replace (f*(wt 0*m)) with (wt 0*(f*m)) in MA by ring.
 replace (f*(wt U*m)) with (wt U*(f*m)) in T by ring.
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ Y C0) as A0. pose proof (Z.mul_le_mono_nonneg_r _ _ _ Y C4) as A4.
 rewrite <-E in A0,A4. rewrite <-MA in A0. rewrite <-T in A4. unfold vL in A0,A4.
 split.
 - apply (Z.le_trans _ _ _ Lo). apply (Z.mul_le_mono_pos_l _ _ (lam3-1));lia.
 - apply (fun X=>Z.le_trans _ _ _ X Hi). apply (Z.mul_le_mono_pos_l _ _ (lam3-1));lia.
Qed.
Definition goodValue ka (U:nat) v := exists c,
 vL lam3 (kap3K ka) v=factor (upperP ka) lam2*(c*vL lam2 (kap2K ka) (due ka 0)) /\
 wt 0<=c<=wt U /\ lin3x17_row.occurs c.
Theorem value_tests_at ka U v : (7<=ka)%nat -> rootLimit ka (4*U+24) ->
 (p4 23 | 15*vL lam2 (kap2K ka) (due ka 0)) -> goodValue ka U v ->
 lo3K ka<=v<=M3K ka /\ upper_land (upstairs ka) (Z.to_N v) /\
 merge_test (dP (d3K ka 0 0 0)) (dD0 (d3K ka 0 0 0)) v.
Proof.
 intros K H Hd (c & E & C & Q).
 pose proof (value_band_at ka U v c ltac:(lia) H E C) as Band.
 assert (H4:(4<=upstairs ka)%nat) by (unfold upstairs,Pnx;lia).
 destruct (lin3x17_row.value_any ka v c ltac:(lia) E Q Band) as [Land Merge].
 split;[exact Band|]. split;[exact Land|exact Merge].
Qed.
Lemma amount_good ka U u : (7<=ka)%nat -> (u<=U)%nat -> rootLimit ka (4*S (S u)+3) ->
 goodValue ka U (amountAt ka u).
Proof.
 intros K HU L. exists (wt u). split;[exact (lin3ex6u_c_h22_values.amount_value ka u K L)|].
 split;[split;apply wt_mono;lia|exact (lin3x17_row.occurs_wt u)].
Qed.
End Line.
End lin3ex6u_c_h22_general.

Module lin3i31_cert.
Import Znumtheory Zpow_facts lin3e38_k2 lin3h17_limit lin3e41_tow lin3e42_fast lin3h30_ladder lin3e40_l3 lin3e39_inst lin3e20_zone lin3e514_deficit
 lin3e223_place lin3e302_pure lin3e27_geo lin3h15_e504_hist lin3h17_e546_gate lin3h22_values lin3e41_fin.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
Import lin3e252_formula lin3h32_line lin3e522_land lin3e534_size lin3h40_row lin3h32_rows lin3h42_nine.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
Local Opaque kap2K lam3 kap3K kapT lamT.
Local Notation e2 ka := (d3K ka 17 17 0).
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation massG := lin3h32_line.massG.
Local Notation cfL := lin3h32_line.cfL.
Theorem two_route ka : (9<=ka)%nat ->
 rowRect (e2 ka) (W2 ka) (fun u=>am ka u) 0 0.
Proof.
 intros K.
 pose proof (lin3h17_limit.origin_small ka (4*0+24) ltac:(lia) ltac:(lia)) as H.
 pose proof (lin3h20_admt.origin_digit ka ltac:(lia)) as Hd.
 assert (K7:(7<=ka)%nat) by lia.
 assert (PL:forall Q, (Q<=811)%nat -> @rootLimit true ka Q) by (intros Q HQ;exact (lin3h17_limit.origin_small ka Q ltac:(lia) HQ)).
 split;[exact (lvg3_T ka ltac:(lia))|]. split;[exact (regA_PL ka 2 ltac:(lia))|].
 split;[change (dP (d3K ka 17 17 0)) with (upstairs ka);unfold upstairs,Pnx;lia|].
 split;[exact lam3_four|].
 split.
 { pose proof (@lin3ex6u_c_h22_values.amount_value true ka 0 ltac:(lia) (PL (4*S (S 0)+3)%nat ltac:(lia))) as A0.
   pose proof (@lin3ex6u_c_h22_general.value_band_at true ka 0 _ _ ltac:(lia) H A0 (conj (Z.le_refl _) (wt_mono 0 0 ltac:(lia)))) as [Lo _].
   pose proof (kap3_positive ka ltac:(lia)) as J0. pose proof lam3_four as L4.
   change (W2 ka) with (factor (upperP ka) lam2*(wt 0*vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0))). rewrite <-A0.
   unfold lo3K in Lo. unfold vL. nia. }
 split.
 { intros u Hu. apply (proj2 (lin3h32_rows.mass_bridge ka _ _)). cbn [dlam d3K]. rewrite <-lam3_T. rewrite <-(wt_add 0 u).
   exact (@lin3ex6u_c_h22_values.amount_value true ka u ltac:(lia) (PL (4*S (S u)+3)%nat ltac:(lia))). }
 split.
 { intros u k v H1 H2 H3 M. assert (u=0%nat) by lia. assert (k=0%nat) by lia. subst u k.
   assert (M1:massG (d3K ka 17 17 0) (W2 ka) (cfL lam3 0 0) v) by exact M. clear M. rename M1 into M. apply (proj1 (lin3h32_rows.mass_bridge ka _ v)) in M. rewrite <-(cf_coef 0 0 (le_n _)) in M.
   destruct (@lin3ex6u_c_h22_general.value_tests_at true ka 0 v K7 H Hd (ex_intro _ (coefAt 0 0) (conj M (conj (conj (coef_low 0 0) (coef_high 0 0 (le_n _))) (lin3x17_row.occurs_coef 0 0 ltac:(lia)))))) as (B & La & Mt).
   split;[exact B|]. split;[|exact Mt].
   exact (proj2 (upper_land_iff (upstairs ka) _ ltac:(unfold upstairs,Pnx;lia)) La). }
 intros u k b c d Hk Mb Mc Y0. exact (lin3x17_row.hit_two ka 17 17 0 u k b c d ltac:(lia) Hk Mb Mc Y0).
Qed.
Theorem two_rectJ ka QM U K U' : (9<=ka)%nat ->
 (forall Q, (Q<=QM)%nat -> RL ka Q) ->
 (4*S (S U)+3<=QM)%nat -> (4*U'+24<=QM)%nat -> (K<=U)%nat ->
 coefAt U K<=wt U' -> rowRect (e2 ka) (W2 ka) (fun u=>am ka u) U K.
Proof.
 intros K9 PL HU HU' HK Top.
 pose proof (two_route ka K9) as R0.
 pose proof (PL (4*U'+24)%nat HU') as H.
 pose proof (lin3h20_admt.origin_digit ka ltac:(lia)) as Hd.
 assert (K7:(7<=ka)%nat) by lia.
 destruct R0 as (Y1 & Y2 & Y3 & Y4 & Y5 & _ & _ & Y6).
 split;[exact Y1|]. split;[exact Y2|]. split;[exact Y3|]. split;[exact Y4|]. split;[exact Y5|]. split;[|split;[|exact Y6]].
 - intros u Hu. apply (proj2 (lin3h32_rows.mass_bridge ka _ _)). cbn [dlam d3K]. rewrite <-lam3_T. rewrite <-(wt_add 0 u).
   exact (@lin3ex6u_c_h22_values.amount_value true ka u ltac:(lia) (PL (4*S (S u)+3)%nat ltac:(lia))).
 - intros u k v H0 H2 H3 M. assert (H1:(k<=u)%nat) by lia.
   assert (Good:@lin3ex6u_c_h22_general.goodValue true ka U' v).
   { assert (M':massG (e2 ka) (W2 ka) (cfL lam3 u k) v) by exact M. apply (proj1 (lin3h32_rows.mass_bridge ka _ v)) in M'. rewrite <-(cf_coef u k H1) in M'.
     exists (coefAt u k). split;[exact M'|]. split;[|exact (lin3x17_row.occurs_coef u k H0)].
     split;[exact (coef_low u k)|]. apply (Z.le_trans _ (coefAt U K));[|exact Top].
     rewrite (cf_coef u k H1),(cf_coef U K HK). pose proof (wt_pos 0).
     apply Z.mul_le_mono_nonneg_r;[lia|]. exact (cf_rect lam3 u k U K lam3_four H1 H2 H3 HK). }
   destruct (@lin3ex6u_c_h22_general.value_tests_at true ka U' v K7 H Hd Good) as (B & La & Mt).
   split;[exact B|]. split;[|exact Mt].
   exact (proj2 (upper_land_iff (upstairs ka) _ ltac:(unfold upstairs,Pnx;lia)) La).
Qed.
End lin3i31_cert.

Module lin3i31_line.
Import lin3e83_law Znumtheory Zpow_facts lin3e221_loop lin3h05_origin lin3e137_cnt lin3e92_crossz lin3h30_ladder lin3h17_e546_gate lin3h22_values
 lin3e41_fin lin3h32_rows.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Lemma pk_closed ka : (1<=ka)%nat -> 3*lin3e83_law.pK ka=23*4^Z.of_nat ka-11.
Proof.
 intro K. pose proof (lin3e92_crossz.pK_l ka) as A. pose proof (lin3e92_crossz.uK_l ka K) as B.
 unfold lin3e83_law.uK in B. lia.
Qed.
Lemma root_safe ka Q : (6<=ka)%nat -> 37*Z.of_nat Q+2*Z.of_nat ka+177<=lin3e83_law.pK ka -> RL ka Q.
Proof. intros K H. exact (lin3h68_root.line_limit true ka Q K (lin3e547_bounds.safe_date ka Q K H)). Qed.
Lemma pow_split ka : (6<=ka)%nat -> 4^Z.of_nat ka=4096*Z.of_nat (4^(ka-6)).
Proof.
 intro K. rewrite Nat2Z.inj_pow. change (Z.of_nat 4) with 4.
 replace (Z.of_nat ka) with (6+Z.of_nat (ka-6)) at 1 by lia. rewrite Z.pow_add_r by lia. reflexivity.
Qed.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3h22_values.amountAt.
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
Local Notation rowRect := lin3x17_row.rowRect.
Lemma root_window ka Q : (9<=ka)%nat -> (Q<=432*4^(ka-6)+60)%nat -> RL ka Q.
Proof.
 intros K H. apply root_safe;[lia|].
 pose proof (pk_closed ka ltac:(lia)) as P. rewrite (pow_split ka ltac:(lia)) in P.
 pose proof (lin3ex6_far.far_six ka ltac:(lia)) as T. apply Nat2Z.inj_le in H. rewrite Nat2Z.inj_add,Nat2Z.inj_mul in H.
 revert P T H. generalize (Z.of_nat (4^(ka-6))),(lin3e83_law.pK ka). intros t p P T H. lia.
Qed.
Theorem two_window ka kc jc kk : (9<=ka)%nat ->
 rowRect (d3K ka kc jc kk) (W2 ka) (fun u=>am ka u) (72*4^(ka-6)-6) (36*4^(ka-6)).
Proof.
 intros K. pose proof (Nat.pow_nonzero 4 (ka-6) ltac:(lia)) as T.
 assert (R:rowRect (d3K ka 17 17 0) (W2 ka) (fun u=>am ka u) (72*4^(ka-6)-6) (36*4^(ka-6))).
 { apply (lin3i31_cert.two_rectJ ka (432*4^(ka-6)+60) _ _ (72*4^(ka-6)-6+36*4^(ka-6)) K).
   - intros Q HQ. exact (root_window ka Q K HQ).
   - lia.
   - lia.
   - lia.
   - apply coef_high. lia. }
 exact R.
Qed.
End lin3i31_line.

Module lin3i34_line.
Import lin3e83_law Znumtheory Zpow_facts lin3e221_loop lin3e532_budget lin3h05_origin lin3e137_cnt lin3e226_space lin3h30_ladder lin3h17_e546_gate
 lin3h22_values lin3i31_line.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Lemma root_wide ka Q : (9<=ka)%nat -> (Q<=848*4^(ka-6))%nat -> RL ka Q.
Proof.
 intros K H. apply root_safe;[lia|].
 pose proof (pk_closed ka ltac:(lia)) as P. rewrite (pow_split ka ltac:(lia)) in P.
 pose proof (lin3ex6_far.far_six ka ltac:(lia)) as T.
 apply Nat2Z.inj_le in H. rewrite Nat2Z.inj_mul in H.
 revert P T H. generalize (Z.of_nat (4^(ka-6))),(lin3e83_law.pK ka). intros t p P T H. lia.
Qed.
Lemma room_wide n Q : (5<=n)%nat -> (Q<=848*4^(n-2)+16)%nat -> lin3h05_origin.roomAtO true n Q.
Proof.
 intros K H.
 assert (EL:level n=(n+4)%nat) by (unfold level;lia).
 pose proof (pk_closed (level n) ltac:(lia)) as P. rewrite (pow_split (level n) ltac:(lia)) in P.
 replace (level n-6)%nat with (n-2)%nat in P by lia.
 pose proof (lin3ex6_far.far_two n ltac:(lia)) as T.
 apply Nat2Z.inj_le in H. rewrite Nat2Z.inj_add,Nat2Z.inj_mul in H.
 pose proof (lin3e137_cnt.kL_closed (S n)) as KL.
 replace (4^Z.of_nat (S n+2)) with (1024*Z.of_nat (4^(n-2))) in KL.
 2:{ rewrite Nat2Z.inj_pow. change (Z.of_nat 4) with 4.
     replace (Z.of_nat (S n+2)) with (5+Z.of_nat (n-2)) by lia. rewrite Z.pow_add_r by lia. reflexivity. }
 apply lin3h18_room.exact_roomO.
 - lia.
 - revert P T H. generalize (Z.of_nat (4^(n-2))),(lin3e83_law.pK (level n)). intros t p P T H. lia.
 - apply Nat2Z.inj_le. rewrite Nat2Z.inj_add,Nat2Z.inj_mul.
   assert (C:4<=(if Nat.even (S n) then 4 else 5)<=5) by (destruct (Nat.even (S n));lia).
   revert KL C T H. generalize (if Nat.even (S n) then 4 else 5),(Z.of_nat (4^(n-2))),(Z.of_nat (lin3e137_cnt.kL (S n))).
   intros c t k KL C T H. lia.
Qed.
End lin3i34_line.

Module lin3h95_scale.
Import lin3e9_inv lin3e20_zone lin3e35_kap lin3e35_hcr lin3e38_k2 lin3e38_lvl lin3e41_tow lin3e111_marg lin3e714_train lin3e725_tag lin3f27_link
 lin3f56_lean lin3f57_clear lin3e318_three lin3e39_inst lin3e42_fast lin3f62_scale.
Local Open Scope Z_scope.
Local Opaque lin3e671_law.rootDate kap2K lin3e653_start.horizonX lin3e554_source.initialUpper lin3e573_order.valueAt lin3e659_bound.wideMarker
 lin3e93_sweep.p4.
Definition c3s k := 17+18*Z.of_nat (PL k 1)+10*c2z k.
Lemma second_const k : (3<=k)%nat -> c3s k=cT k 1+64*4^Z.of_nat (PL k 1).
Proof.
 intro K. rewrite <-(cTf_eq k 1 K). cbn [cTf]. rewrite conl_closed. unfold c3s. ring.
Qed.
Lemma root_residue k t : (3<=k)%nat -> (2*S t<=PbK k)%nat -> (kapT k 0+(lamT 0-1)*c2z k) mod mZ t=0.
Proof. intros K T. exact (res_tower k t 0 K T). Qed.
Theorem root_scale_ok k : (6<=k)%nat -> scaleOK (PL k 1) (c2z k) (8*k+64).
Proof.
 intros K y Y. pose proof (P_u k ltac:(lia)) as F. pose proof (lK_Z k ltac:(lia)) as G.
 assert (Y3:(y<=lin3e714_train.limit (PL k 3))%nat).
 { refine (Nat.le_trans _ _ _ Y (lin3f27_link.limit_mono _ _ _)). cbn [PL]. unfold Pnx. lia. }
 pose proof (third_poly k y K Y3) as B.
 assert (D:4^Z.of_nat (8*k+64)=2^128*(4^Z.of_nat k)^8).
 { rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Z.pow_add_r by lia.
   rewrite (Z.mul_comm (Z.of_nat 8)),Z.pow_mul_r by lia. change (Z.of_nat 64) with 64. change (Z.of_nat 8) with 8. ring. }
 rewrite D. set (X:=4^Z.of_nat k) in *.
 assert (A:0<X) by (unfold X;apply Z.pow_pos_nonneg;(clear - K;lia)).
 assert (E:X<=X^8) by (rewrite <-(Z.pow_1_r X) at 1;apply Z.pow_le_mono_r;lia).
 set (X8:=X^8) in *. set (q:=BQ y) in *.
 unfold c2z. fold X. cbn [PL]. unfold Pnx. clearbody X8 q. clear - B E F G K X;lia.
Qed.
Theorem root_lean d r k (u0:nat) :
 (6<=k)%nat -> dP d=PL k 1 -> dlam d=lamT 0 -> dkap d=kapT k 0 ->
 plainRow d r -> rapid d -> (2*(8*k+64)<=u0)%nat ->
 clearOK d r u0 /\ paidOK d r u0 /\ midOK d r u0 /\ leanOK d r u0.
Proof.
 intros K EP EL EK A Rp U0. destruct (exponent_room k K) as [Cap _].
 assert (AP:(8*k+64<=PL k 1)%nat) by (cbn [PL];unfold Pnx,PK,PbK in *;lia).
 assert (Dv:(4|dlam d)) by (exists 17079353344;rewrite EL;reflexivity).
 assert (Cl:clearOK d r u0).
 { refine (clear_general d r (c2z k) (8*k+64) (PbK k) u0 A Dv _ Cap ltac:(rewrite EP;exact AP) U0
     ltac:(rewrite EP;exact (root_scale_ok k K))).
   intros t T. rewrite EL,EK. exact (root_residue k t ltac:(lia) T). }
 exact (conj Cl (lean_triple d r u0 A Rp ltac:(lia) Cl)).
Qed.
Local Opaque lamT kapT cT.
Lemma second_residue k t : (3<=k)%nat -> (2*S t<=PbK k)%nat ->
 (kapT k 1+(lamT 1-1)*c3s k) mod mZ t=0.
Proof.
 intros K T. pose proof (res_tower k t 1 K T) as R.
 assert (N0:mZ t<>0) by (unfold mZ;apply Z.pow_nonzero;lia).
 rewrite (second_const k K).
 assert (L1:(S t<=PL k 1)%nat) by (cbn [PL];unfold Pnx,PK,PbK in *;lia).
 apply (residue_shift _ _ _ _ _ N0 R). apply Z.divide_mul_r.
 exists (4^Z.of_nat (PL k 1-S t)). unfold mZ. rewrite <-Z.pow_add_r by lia. f_equal. lia.
Qed.
Theorem second_scale_ok k : (6<=k)%nat -> scaleOK (PL k 2) (c3s k) (8*k+64).
Proof.
 intros K y Y. pose proof (P_u k ltac:(lia)) as F. pose proof (lK_Z k ltac:(lia)) as G.
 assert (Y3:(y<=lin3e714_train.limit (PL k 3))%nat).
 { refine (Nat.le_trans _ _ _ Y (lin3f27_link.limit_mono _ _ _)). cbn [PL]. unfold Pnx. lia. }
 pose proof (third_poly k y K Y3) as B.
 assert (D:4^Z.of_nat (8*k+64)=2^128*(4^Z.of_nat k)^8).
 { rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Z.pow_add_r by lia.
   rewrite (Z.mul_comm (Z.of_nat 8)),Z.pow_mul_r by lia. change (Z.of_nat 64) with 64. change (Z.of_nat 8) with 8. ring. }
 rewrite D. set (X:=4^Z.of_nat k) in *.
 assert (A:0<X) by (unfold X;apply Z.pow_pos_nonneg;lia).
 assert (E:X<=X^8) by (rewrite <-(Z.pow_1_r X) at 1;apply Z.pow_le_mono_r;(clear - A X;lia)).
 set (X8:=X^8) in *. set (q:=BQ y) in *.
 unfold c3s,c2z. fold X. cbn [PL]. unfold Pnx. clearbody X8 q. lia.
Qed.
Lemma second_room k : (6<=k)%nat -> (2*(8*k+64)<=PbK k /\ 8*k+64<=PL k 2)%nat.
Proof.
 intro K. destruct (exponent_room k K) as [Cap _]. split;[exact Cap|].
 cbn [PL]. unfold Pnx,PK,PbK in *. lia.
Qed.
Theorem second_lean d r k (u0:nat) :
 (6<=k)%nat -> dP d=PL k 2 -> dlam d=lamT 1 -> dkap d=kapT k 1 ->
 plainRow d r -> rapid d -> (2*(8*k+64)<=u0)%nat ->
 clearOK d r u0 /\ paidOK d r u0 /\ midOK d r u0 /\ leanOK d r u0.
Proof.
 intros K EP EL EK A Rp U0. destruct (second_room k K) as [Cap AP].
 assert (Dv:(4|dlam d)).
 { rewrite EL. exists (lamT 1/4).
Local Transparent lamT.
vm_compute. reflexivity. }
 assert (Cl:clearOK d r u0).
 { refine (clear_general d r (c3s k) (8*k+64) (PbK k) u0 A Dv _ Cap ltac:(rewrite EP;exact AP) U0
     ltac:(rewrite EP;exact (second_scale_ok k K))).
   intros t T. rewrite EL,EK. exact (second_residue k t ltac:(lia) T). }
 exact (conj Cl (lean_triple d r u0 A Rp ltac:(lia) Cl)).
Qed.
End lin3h95_scale.

Module lin3h70_root.
Import Individual62 lin3e573_order lin3e664_prefix lin3e663_drift lin3e257_measured lin3e259_index lin3e669_origin lin3e671_law lin3e675_zero
 lin3e695_base lin3e695_turn lin3e695_edge lin3e570_row lin3e323_land lin3e502_date lin3e38_lvl lin3e318_three lin3h68_root.
Local Open Scope nat_scope.
Local Opaque firstTest fitsRow forced lin3e606_gate.LevelInv.
Local Notation dueL b k Q := (@lin3h15_e504_hist.due b k Q).
Local Opaque lin3h15_e504_hist.due.
Lemma bottom_cashL (b:lin3h15_base.Line) k u :
 6<=k -> rowIn (lowD k 3) (dueL b k 0) u=dueL b k u.
Proof.
 intro K. induction u as [|u IH];[reflexivity|].
 rewrite (@lin3h15_e504_hist.due_step b) by exact K. rewrite <-IH. reflexivity.
Qed.
Lemma bottom_priceL (b:lin3h15_base.Line) k u j :
 6<=k -> valueAt (lowD k 3) (dueL b k 0) u j= @lin3h15_e504_update.mark b k (S u) j.
Proof.
 intro K. rewrite (@lin3h15_e505_pay.mark_out b) by exact K. unfold lin3h15_e505_pay.exitPay.
 rewrite <-(bottom_cashL b k u K). reflexivity.
Qed.
Lemma bottom_readyL (b:lin3h15_base.Line) k :
 6<=k -> viable (lowD k 3) (dueL b k 0) /\ rapid (lowD k 3).
Proof.
 intro K. destruct (@lin3h15_e504_band.due_band b k 0 ltac:(lia) ltac:(lia)) as [Lo [_ B]].
 pose proof (regPL k 1 ltac:(lia)) as Reg.
 split;[exact (conj (proj1 (bottom_ledger k 3 ltac:(lia))) (conj Reg (conj B Lo)))|exact (proj2 (bottom_ready k K))].
Qed.
Lemma first_dateL (b:lin3h15_base.Line) k : @lin3h15_base.first_date b k<=S (first_date k).
Proof.
 apply (@lin3h15_base.correct_date b). left.
 pose proof (proj1 (correct_date k (first_date k)) (le_n _)).
 pose proof (@lin3h15_base.origin_range b). lia.
Qed.
Lemma bottom_ageL (b:lin3h15_base.Line) k C :
 7<=k -> firstOverL b k C -> 2* @lin3h15_base.first_date b k<=C.
Proof.
 intros K F. pose proof (root_uniqueL b k _ _ ltac:(lia) F (root_dateL b k K)) as E.
 pose proof (proj1 (date_window b k K)) as W.
 pose proof (bottom_age k _ (PeanoNat.Nat.lt_le_incl _ _ K) (root_date k (PeanoNat.Nat.lt_le_incl _ _ K))). pose proof (first_dateL b k). lia.
Qed.
Lemma root_marksL (b:lin3h15_base.Line) k C :
 7<=k -> firstOverL b k C -> markedFrom (lowD k 3) (dueL b k 0) C.
Proof.
 intros K F Q j L J. pose proof (bottom_ageL b k C K F). pose proof (Nat.Div0.mul_div_le C 2).
 rewrite bottom_priceL by lia.
 exact (proj2 (@lin3h15_e504_class.marker_class b k (S Q) j ltac:(lia) ltac:(lia)) ltac:(lia)).
Qed.
Local Transparent fitsRow.
Theorem root_onceL (b:lin3h15_base.Line) k C q :
 let d:=lowD k 3 in let r:=dueL b k 0 in
 7<=k -> firstOverL b k C -> rootFirstL b k C ->
 fitsRow d r C (markerAt 2 C) /\ turnWindow d r 0 C (S (S C+q)).
Proof.
 intros d r K F T. destruct (bottom_readyL b k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V A]. fold d in V,A. fold r in V.
 assert (B:fitsRow d r C (markerAt 2 C) /\ forced d r C).
 { pose proof (Nat.div_mod C 2 ltac:(lia)). pose proof (Nat.mod_upper_bound C 2 ltac:(lia)).
   pose proof (Nat.div_mod (C+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(lia)).
   destruct T as [T|[E T]].
   - pose proof (proj2 (first_iff d r C V A) T) as X. split;[|exact (forced_fit d r C A X)].
     unfold markerAt,fitsRow in *. destruct X as [X|[X P]];[left;lia|right;split;[lia|exact P]].
   - destruct (reached_bar d r C (C/2) (le_n _) T) as [P U].
     split;[left;unfold markerAt;lia|exact P]. }
 split;[exact (proj1 B)|]. intros v J _.
 exact (automatic_turns d r 0 C V eq_refl (root_lined k (PeanoNat.Nat.lt_le_incl _ _ K)) (root_marksL b k C K F)
    (proj2 B) v (proj1 J)).
Qed.
End lin3h70_root.

Module lin3h90_root.
Import Znumtheory Zpow_facts lin3h15_e504_hist lin3h15_base.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Lemma bottom_writesL (b:lin3h15_base.Line) k u m :
 6<=k -> 0<u -> lin3e594_prefix.saved (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due b k 0) u m
   = @lin3h15_e504_class.writes b k u m.
Proof.
 intros K U. unfold lin3e594_prefix.saved,lin3e530_ledger.ledger,lin3h15_e504_class.writes. apply map_ext. intro i.
 transitivity (lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due b k 0) (u-1) i).
 { reflexivity. }
 rewrite lin3h70_root.bottom_priceL by exact K. replace (S (u-1)) with u by lia. reflexivity.
Qed.
End lin3h90_root.

Module lin3h98_mass.
Import lin3e9_unit lin3e27_geo lin3e35_kap lin3e38_sz lin3e38_k2 lin3e38_fin lin3e83_law lin3e223_place lin3e257_measured lin3e259_index
 lin3e309_factors lin3e547_product lin3e555_order lin3e573_order lin3e697_mass lin3h15_base lin3h15_e504_hist lin3h68_root.
Local Open Scope Z_scope.
Local Notation dueL b k Q := (@lin3h15_e504_hist.due b k Q).
Local Notation rootVal b k u j := (lin3e573_order.valueAt (lowD k 3) (dueL b k 0%nat) u j).
Local Opaque lin3e573_order.valueAt lin3h15_e504_hist.due Nat.add Nat.mul Nat.sub Z.add Z.mul Z.sub N.add N.mul N.sub Z.of_nat Z.to_nat N.to_nat
 N.of_nat Z.to_N Z.of_N lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF
 lin3e257_div.token lin3e257_exit.exitR lin3e570_row.rowPrice lin3e570_row.rowIn lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2
 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e573_land.hitAt lin3e580_sound.allGate lin3e9_inv.mZ lin3e516_order.odd_at
 lin3e38_lvl.PL lin3e570_row.rowFund lin3e270_range.span lin3e584_row.profile.
Lemma root_mass (b:Line) k u j : (7<=k)%nat -> (j<=u)%nat ->
 vL lam2 (kap2K k) (rootVal b k u j)=gainAt lam2 u j*startMassL b k.
Proof.
 intros K J. destruct (lin3h70_root.bottom_readyL b k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V _].
 pose proof (lin3e573_order.mass_mark (lowD k 3) (dueL b k 0%nat) u j (proj1 V) J) as H.
 unfold lin3e573_order.capital in H. unfold startMassL. exact H.
Qed.
Local Transparent Nat.add Nat.mul Nat.sub Z.add Z.mul Z.sub N.add N.mul N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e9_unit.KR
 lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token lin3e257_exit.exitR
 lin3e570_row.rowPrice lin3e570_row.rowIn lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K
 lin3e83_law.pK lin3e223_place.upperP lin3e573_land.hitAt lin3e580_sound.allGate lin3e9_inv.mZ lin3e516_order.odd_at lin3e38_lvl.PL
 lin3e570_row.rowFund lin3e270_range.span lin3e584_row.profile.
Lemma vl_le kap x y : vL lam2 kap x<=vL lam2 kap y -> x<=y.
Proof. unfold vL,lam2. lia. Qed.
Theorem limit_under (b:Line) k Q j : (7<=k)%nat -> limitL b k Q -> (j<=markerAt 2 Q)%nat ->
 rootVal b k Q j<=AP (upperP k).
Proof.
 intros K L J.
 assert (M:(markerAt 2 Q<=Q)%nat) by (unfold markerAt;pose proof (Nat.Div0.mul_div_le (Q+1) 2);lia).
 apply (proj1 (full_limitL b k Q)) in L.
 pose proof (root_mass b k Q j K ltac:(lia)) as E.
 pose proof (gain_order lam2 Q j Q (markerAt 2 Q) ltac:(unfold lam2;lia) ltac:(lia) M (le_n _) J) as G.
 change (gainAt lam2 Q (markerAt 2 Q)) with (increase Q) in G.
 pose proof (start_positive b k ltac:(lia)) as SP.
 assert (T:gainAt lam2 Q j*startMassL b k<=increase Q*startMassL b k) by (apply Z.mul_le_mono_nonneg_r;lia).
 rewrite <-E in T. rewrite final_eq in L.
 pose proof (vl_le _ _ _ (Z.le_trans _ _ _ T L)) as X.
 destruct (lin3h70_root.bottom_readyL b k (PeanoNat.Nat.lt_le_incl _ _ K)) as [_ (_ & _ & _ & D & _)].
 change (M2K k<=AP (upperP k)) in D. lia.
Qed.
Definition unit0 ka :=
 let a:=4^Z.of_nat (PK ka) in let w:=base_power ka in (a*a*a)*(w*w*w).
Definition seedLo ka := lin3h78_sharp.mLo*((17*Yq ka 20 5)*9600).
Definition seedHi ka := lin3h78_sharp.mHi*((17*Yq ka 20 5)*9601).
Lemma unit0_nonneg ka : 0<=unit0 ka.
Proof. unfold unit0,base_power. cbv zeta. repeat apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia. Qed.
Theorem start_bracket ka : (6<=ka)%nat -> 2^9<=base_power ka ->
 seedLo ka*unit0 ka<=startMass ka<=seedHi ka*unit0 ka.
Proof.
 intros K W. assert (K3:(3<=ka)%nat) by lia.
 pose proof (lin3h78_sharp.bq_bracket ka W) as HBq. pose proof (lin3h78_sharp.magnify_bracket ka K3) as Mg.
 cbv zeta in HBq,Mg.
 assert (F:lin3e92_inv.expOK 20 5) by (unfold lin3e92_inv.expOK;lia).
 assert (Y:0<=17*Yq ka 20 5) by (assert (0<Yq ka 20 5) by (apply lin3e92_inv.Yq_pos;auto;lia);lia).
 assert (M0:0<=lin3h78_sharp.mLo) by (vm_compute;discriminate).
 unfold seedLo,seedHi,unit0. cbv zeta. rewrite (lin3h78_sharp.start_form ka K).
 set (a:=4^Z.of_nat (PK ka)) in *. set (w:=base_power ka) in *.
 assert (Xa:0<=a*a*a) by (unfold a;repeat apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia).
 assert (Xw:0<=w*w*w) by (unfold w,base_power;repeat apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia).
 assert (N96:0<=9600) by lia.
 exact (lin3h78_sharp.scale_bracket _ _ _ (17*Yq ka 20 5) _ _ _ _ _ M0 Xa Y N96 Xw Mg HBq).
Qed.
Lemma chain1 x2 a w : x2=65536*a^4 -> a=16*w^4 -> x2=1048576*((a*a*a)*(w*w*w)*w).
Proof.
 intros E2 Ea.
 assert (A3:x2=65536*(a*a*a)*a) by (rewrite E2;ring).
 assert (A4:a=16*(w*w*w)*w) by (rewrite Ea;ring).
 clear E2 Ea. revert A3 A4. generalize (a*a*a) (w*w*w). intros ca cw A3 A4.
 rewrite A3,A4. ring.
Qed.
Lemma root_unit ka : root_power ka=1048576*(unit0 ka*base_power ka).
Proof.
 unfold unit0,root_power. cbv zeta. apply chain1.
 - exact (lin3h78_sharp.pow_next (PK ka)).
 - exact (base_four ka).
Qed.
Local Opaque Z.pow Yq.
Lemma ap_low P : lin3e38_sz.RegSz P -> 7*4^Z.of_nat P-11<=AP P.
Proof.
 intro A. pose proof (lin3e38_sz.L_A P A). pose proof (lin3e38_sz.n_A P A).
 rewrite (lin3e127_toti.AP_R P A). lia.
Qed.
Lemma below_arith G sL s U w khi C6 :
 0<=G -> 0<=U -> s=16336*sL -> s<=khi*U -> G*khi<=C6*16336*w -> G*sL<=C6*(U*w).
Proof.
 intros PG PU ES S1 B. subst s.
 assert (A1:G*(16336*sL)<=G*(khi*U)) by (apply Z.mul_le_mono_nonneg_l;assumption).
 assert (A2:G*khi*U<=C6*16336*w*U) by (apply Z.mul_le_mono_nonneg_r;assumption).
 lia.
Qed.
End lin3h98_mass.

Module lin3ex6u_c_h30_ladder.
Import Znumtheory Zpow_facts lin3e38_k2 lin3e93_sweep lin3h15_base lin3e41_tow lin3e288_reserve lin3e503_direct lin3e554_guard lin3e40_l3 lin3e41_fin
 lin3e271_full lin3e20_zone lin3e514_deficit lin3e34_tr lin3e27_geo lin3h15_e504_hist lin3h17_e546_cut lin3h17_e546_gate lin3e522_exact lin3e525_tick
 lin3h22_values lin3h22_general lin3h24_two lin3h30_ladder.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Section Line.
Context {LINE_ : Line}.
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Local Opaque lin3e39_inst.lam3 wt lin3e39_inst.kap3K kap2K due lin3e302_pure.factor coefAt.
Lemma ladder_good ka U u rs : forall k, ladder ka u k rs -> (3*(k+length rs)<=2*u+5)%nat -> (u+k+length rs<=S U)%nat ->
 Forall (lin3ex6u_c_h22_general.goodValue ka U) rs.
Proof.
 induction rs as [|a rs IH];intros k L H1 H2;[constructor|].
 cbn [length] in *. destruct L as [A L]. constructor;[|exact (IH _ L ltac:(lia) ltac:(lia))].
 exists (coefAt u k). split;[exact A|]. split;[|exact (lin3x17_row.occurs_coef u k ltac:(lia))].
 split;[exact (coef_low u k)|]. pose proof (coef_high u k ltac:(lia)). pose proof (wt_mono (u+k) U ltac:(lia)). lia.
Qed.
Lemma good_budgeted ka U r rs :
 (7<=ka)%nat -> rootLimit ka (4*U+24) ->
 (p4 23 | 15*vL lam2 (kap2K ka) (due ka 0)) ->
 Forall (lin3ex6u_c_h22_general.goodValue ka U) rs -> Forall (lin3ex6u_c_h22_general.goodValue ka U) (newL (upstairs ka) r rs) ->
 budgeted (d3K ka 0 0 0) r rs.
Proof.
 intros K H Hd Frs Fnew.
 assert (H4:(4<=upstairs ka)%nat) by (unfold upstairs,Pnx;lia).
 assert (V:forall v, lin3ex6u_c_h22_general.goodValue ka U v -> lo3K ka<=v<=M3K ka /\ upper_land (upstairs ka) (Z.to_N v) /\
   merge_test (dP (d3K ka 0 0 0)) (dD0 (d3K ka 0 0 0)) v) by (intros v Gv;exact (lin3ex6u_c_h22_general.value_tests_at ka U v K H Hd Gv)).
 split;[exact (lvg3_T ka ltac:(lia))|]. split;[exact H4|].
 apply (proj2 (test_equiv _ _ _ _ _ H4)). split.
 - eapply Forall_impl;[|exact Frs]. intros v Gv. exact (proj1 (V v Gv)).
 - eapply Forall_impl;[|exact Fnew]. intros v Gv. destruct (V v Gv) as (X & Y & _). exact (conj X Y).
Qed.
Local Opaque hold ownOf keep save train_cost lin3e237_amount.budget3 lin3e504_age.aged lin3e257_exit.exitR.
Theorem quarter_states ka U u rs G t :
 (7<=ka)%nat -> rootLimit ka (4*U+24) ->
 (p4 23 | 15*vL lam2 (kap2K ka) (due ka 0)) ->
 ladder ka u 0 rs -> (3*length rs<=2*u+3)%nat -> (u+length rs+4<=U)%nat ->
 readyGap (d3K ka 0 0 0) (rs,G,None,None) ->
 let C:=upstairs ka in
 let x1:=amountAt ka (S u) in let x2:=amountAt ka (S (S u)) in let x3:=amountAt ka (S (S (S u))) in
 let rs1:=newL C x1 rs in let a:=lastPaid C x1 rs in
 let rs2:=removelast (newL C x2 rs1) in let b:=lastPaid C x2 rs1 in
 let rs3:=newL C x3 rs2 in let c:=lastPaid C x3 rs2 in
 exists z1 z2,
  Rise C x1 (lvOf C (rs,G,None,None)::t) z1 /\ Rise C x2 z1 z2 /\
  Rise C x3 z2 (lvOf C (rs3,sixGap C,Some (train_cost C b c),Some (save C G a b))::t) /\
  readyGap (d3K ka 0 0 0) (rs3,sixGap C,Some (train_cost C b c),Some (save C G a b)) /\
  ladder ka (S (S (S u))) 0 rs3 /\ length rs3=S (S (length rs)).
Proof.
 intros K H Hd L Hn0 HU G0 C x1 x2 x3 rs1 a rs2 b rs3 c.
 assert (Hn:(length rs<=S u)%nat) by lia. assert (K6:(6<=ka)%nat) by lia. assert (K7:(7<=ka)%nat) by lia.
 assert (PL:forall Q, (Q<=4*U+24)%nat -> rootLimit ka Q) by (intros Q HQ;exact (prior_limit ka Q (4*U+24) K6 HQ H)).
 assert (A1:massAt ka (wt (S u)) x1) by exact (lin3ex6u_c_h22_values.amount_value ka (S u) K7 (PL (4*S (S (S u))+3)%nat ltac:(lia))).
 assert (A2:massAt ka (wt (S (S u))) x2) by exact (lin3ex6u_c_h22_values.amount_value ka (S (S u)) K7 (PL (4*S (S (S (S u)))+3)%nat ltac:(lia))).
 assert (A3:massAt ka (wt (S (S (S u)))) x3) by exact (lin3ex6u_c_h22_values.amount_value ka (S (S (S u))) K7 (PL (4*S (S (S (S (S u))))+3)%nat ltac:(lia))).
 assert (L1:ladder ka (S u) 0 rs1) by exact (ladder_new ka u C x1 rs Hn A1 L).
 assert (N1:length rs1=S (length rs)) by apply newL_length.
 assert (L2':ladder ka (S (S u)) 0 (newL C x2 rs1)) by (apply ladder_new;[lia|exact A2|exact L1]).
 assert (N2':length (newL C x2 rs1)=S (S (length rs))) by (rewrite newL_length,N1;reflexivity).
 assert (L2:ladder ka (S (S u)) 0 rs2) by exact (ladder_cut _ _ _ _ L2').
 assert (N2:length rs2=S (length rs)) by (unfold rs2;rewrite cut_length,N2';lia).
 assert (L3:ladder ka (S (S (S u))) 0 rs3) by (apply ladder_new;[lia|exact A3|exact L2]).
 assert (N3:length rs3=S (S (length rs))) by (unfold rs3;rewrite newL_length,N2;reflexivity).
 pose proof (ladder_good ka U u rs 0 L ltac:(lia) ltac:(lia)) as F0.
 pose proof (ladder_good ka U _ rs1 0 L1 ltac:(lia) ltac:(lia)) as F1.
 pose proof (ladder_good ka U _ _ 0 L2' ltac:(lia) ltac:(lia)) as F2'.
 pose proof (ladder_good ka U _ rs2 0 L2 ltac:(lia) ltac:(lia)) as F2.
 pose proof (ladder_good ka U _ rs3 0 L3 ltac:(lia) ltac:(lia)) as F3.
 pose proof (good_budgeted ka U x1 rs K H Hd F0 F1) as B1.
 pose proof (good_budgeted ka U x2 rs1 K H Hd F1 F2') as B2.
 pose proof (good_budgeted ka U x3 rs2 K H Hd F2 F3) as B3.
 pose proof (proj2 (proj2 (lin3ex6u_c_h22_general.value_tests_at ka U _ K H Hd (proj1 (Forall_forall _ _) F2' _ (newL_last C x2 rs1))))) as M.
 set (d:=d3K ka 0 0 0) in *.
 destruct (place_state d x1 rs G None t B1 G0) as (R1 & G1).
 destruct (merge_state d x2 rs1 _ t B2 G1 M) as (R2 & G2).
 destruct (place_state d x3 rs2 _ _ t B3 G2) as (R3 & G3).
 eexists _,_. rewrite (save_keep C G a b),(cost_hold C b c).
 split;[exact R1|]. split;[exact R2|]. split;[exact R3|]. split;[exact G3|]. split;[exact L3|exact N3].
Qed.
End Line.
End lin3ex6u_c_h30_ladder.

Module lin3h22_four.
Import lin3e8_arith Znumtheory Zpow_facts lin3e38_k2 lin3e93_sweep lin3h15_base lin3e41_tow lin3e503_direct lin3e554_guard lin3e40_l3 lin3e41_fin
 lin3e20_zone lin3e514_deficit lin3e34_tr lin3e27_geo lin3h15_e504_hist lin3h16_e511_scale lin3h17_e546_cut lin3h17_e546_gate lin3e522_exact
 lin3e525_tick lin3h22_values lin3h22_rises lin3h22_general.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque kap2K due lin3e257_exit.exitR lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e237_amount.budget3 lin3e504_age.aged.
Lemma newL_two P r a b : newL P r [a;b]=[r;4*r-3*a;4*(4*r-3*a)-3*b].
Proof. unfold newL. cbn [map trR]. unfold gOut. f_equal. f_equal;[lia|]. f_equal. lia. Qed.
Import lin3e39_inst lin3h15_e504_band lin3h15_e505_survive lin3h17_e515_fund lin3h17_e546_order lin3h17_e549_bounds.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lam3 kap3K.
Section Line.
Context {LINE_ : Line}.
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Lemma mixed_good ka U u : (7<=ka)%nat -> (S (S u)<=U)%nat -> rootLimit ka (4*S (S (S u))+3) ->
 lin3ex6u_c_h22_general.goodValue ka U (4*amountAt ka (S u)-3*amountAt ka u).
Proof.
 intros K HU L. exists (4*wt (S u)-3*wt u). split;[exact (lin3ex6u_c_h22_values.mixed_value ka u K L)|].
 split;[|exact (lin3x17_row.occurs_mixed u)].
 pose proof (wt_mono 0 (S u) ltac:(lia)). pose proof (wt_mono u (S u) ltac:(lia)).
 pose proof (wt_quad (S u)). pose proof (wt_mono (S (S u)) U ltac:(lia)). pose proof (wt_pos u). lia.
Qed.
Theorem fourth_tests ka : (7<=ka)%nat -> rootLimit ka 48 ->
 (p4 23 | 15*vL lam2 (kap2K ka) (due ka 0)) ->
 let d:=d3K ka 0 0 0 in let x2:=amountAt ka 2 in let x3:=amountAt ka 3 in let x4:=amountAt ka 4 in
 budgeted d x4 [x3;4*x3-3*x2] /\
 lastPaid (dP d) x4 [x3;4*x3-3*x2]=4*(4*x4-3*x3)-3*(4*x3-3*x2) /\
 merge_test (dP d) (dD0 d) (4*(4*x4-3*x3)-3*(4*x3-3*x2)).
Proof.
 intros K H Hd d x2 x3 x4. assert (K6:(6<=ka)%nat) by lia. assert (K7:(7<=ka)%nat) by lia.
 assert (H4:(4<=upstairs ka)%nat) by (unfold upstairs,Pnx;lia).
 assert (PL:forall Q, (Q<=48)%nat -> rootLimit ka Q) by (intros Q HQ;exact (prior_limit ka Q 48 K6 HQ H)).
 assert (V:forall v, lin3ex6u_c_h22_general.goodValue ka 6 v -> lo3K ka<=v<=M3K ka /\ upper_land (upstairs ka) (Z.to_N v) /\
   merge_test (dP d) (dD0 d) v) by (intros v Gv;exact (lin3ex6u_c_h22_general.value_tests_at ka 6 v K (PL (4*6+24)%nat ltac:(lia)) Hd Gv)).
 pose proof (lin3ex6u_c_h22_general.amount_good ka 6 3 K7 ltac:(lia) (PL (4*S (S 3)+3)%nat ltac:(lia))) as A3.
 pose proof (lin3ex6u_c_h22_general.amount_good ka 6 4 K7 ltac:(lia) (PL (4*S (S 4)+3)%nat ltac:(lia))) as A4.
 pose proof (mixed_good ka 6 2 K7 ltac:(lia) (PL (4*S (S (S 2))+3)%nat ltac:(lia))) as A23.
 pose proof (mixed_good ka 6 3 K7 ltac:(lia) (PL (4*S (S (S 3))+3)%nat ltac:(lia))) as A34.
 assert (A234:lin3ex6u_c_h22_general.goodValue ka 6 (4*(4*x4-3*x3)-3*(4*x3-3*x2))).
 { exists (4*(4*wt 4-3*wt 3)-3*(4*wt 3-3*wt 2)).
   pose proof (lin3ex6u_c_h22_values.mixed_value ka 3 K7 (PL (4*S (S (S 3))+3)%nat ltac:(lia))) as M34.
   pose proof (lin3ex6u_c_h22_values.mixed_value ka 2 K7 (PL (4*S (S (S 2))+3)%nat ltac:(lia))) as M23.
   fold x2 x3 x4 in M34,M23. split;[unfold vL in *;lia|]. split.
   - pose proof (wt_quad 2). pose proof (wt_quad 3). pose proof (wt_quad 4). pose proof (wt_quad 5).
     pose proof (wt_mono 0 4 ltac:(lia)). pose proof (wt_pos 2). lia.
   - exists 4%nat,2%nat. split;[lia|]. rewrite (lin3h32_rows.cf_coef 4 2 ltac:(lia)). pose proof (lin3h30_ladder.wt_add 0 2) as W2e. pose proof (lin3h30_ladder.wt_add 0 3) as W3e. pose proof (lin3h30_ladder.wt_add 0 4) as W4e. cbn [Nat.add] in W2e,W3e,W4e. rewrite W2e,W3e,W4e. unfold lin3h32_line.cfL. change (Z.of_nat (4-2)) with 2. change (Z.of_nat 2) with 2. change (Z.of_nat 3) with 3. change (Z.of_nat 4) with 4. generalize (wt 0). generalize lam3. clear. intros l w. unfold muL. ring. }
 fold x2 x3 x4 in A3,A4,A23,A34.
 assert (E:lastPaid (dP d) x4 [x3;4*x3-3*x2]=4*(4*x4-3*x3)-3*(4*x3-3*x2)).
 { unfold lastPaid. rewrite newL_two. reflexivity. }
 split;[|split;[exact E|exact (proj2 (proj2 (V _ A234)))]].
 split;[exact (lvg3_T ka ltac:(lia))|]. split;[exact H4|].
 apply (proj2 (test_equiv _ _ _ _ _ H4)). split.
 - constructor;[exact (proj1 (V _ A3))|]. constructor;[exact (proj1 (V _ A23))|constructor].
 - change (dP d) with (upstairs ka). rewrite newL_two.
   constructor;[destruct (V _ A4) as (X & Y & _);exact (conj X Y)|].
   constructor;[destruct (V _ A34) as (X & Y & _);exact (conj X Y)|].
   constructor;[destruct (V _ A234) as (X & Y & _);exact (conj X Y)|constructor].
Qed.
End Line.
Import Znumtheory Zpow_facts lin3h17_limit.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3h15_e504_hist.due.
Theorem origin_fourth ka : (9<=ka)%nat ->
 let d:=d3K ka 0 0 0 in
 let x2:=@amountAt true ka 2 in let x3:=@amountAt true ka 3 in let x4:=@amountAt true ka 4 in
 budgeted d x4 [x3;4*x3-3*x2] /\
 lastPaid (dP d) x4 [x3;4*x3-3*x2]=4*(4*x4-3*x3)-3*(4*x3-3*x2) /\
 merge_test (dP d) (dD0 d) (4*(4*x4-3*x3)-3*(4*x3-3*x2)).
Proof.
 intro K.
 exact (@lin3h22_four.fourth_tests true ka ltac:(lia) (lin3h17_limit.origin_small ka 48 ltac:(lia) ltac:(lia))
   (lin3h20_admt.origin_digit ka ltac:(lia))).
Qed.
End lin3h22_four.
