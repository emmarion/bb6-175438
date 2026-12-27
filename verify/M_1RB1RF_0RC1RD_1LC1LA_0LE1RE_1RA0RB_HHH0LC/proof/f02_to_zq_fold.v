(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import c0_to_c0_closure c1_to_e25_sim c3_to_d28_climb d0_to_e12_ret e101_to_e121_lev e105_to_e107_skel e105_to_e707_train
 e111_to_e612_bound e122_lev_to_seq e123_to_e707_start e126_to_e402_gate e12_to_e17_bval e131_to_e197_turn e196_to_e205_collision e19_to_e21_chk
 e200_to_i39_walk e202_to_e357_gate e202_to_i05_turn e22_to_e122_dig e22_to_e55_even e232_to_e493_land e25_to_e74_c0 e26_to_e485_digits
 e33_to_e115_p10 e36_to_e78_old e477_to_f03_head e48_to_e88_norm e491_to_e706_join e51_to_e111_item e51_to_e93_frz e52_to_e53_q3 e56_to_e57_ev
 e72_to_e76_stop e74_to_e196_spill e74_to_e84_seq e76_to_e121_irr e78_to_e79_pop e79_to_e455_front e82_to_e456_cap e83_to_e89_tokj e84_to_e714_step
 e84_to_zq_form e87_to_e608_exact e89_to_e701_range e93_to_e612_life.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3f02_child.
Import Znumtheory Zpow_facts lin3e92_inv lin3e94_trunc Lia Individual62 ES_v3 lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c1_entry lin3d18_frame
 lin3e35_kap List Arith NArith ZArith Bool lin3e72_ind lin3e76_res lin3e35_hcr lin3e36_res lin3e36_resK lin3e16_res lin3e21_res lin3e70_step
 lin3e96_ind lin3e101_hand lin3e82_word lin3b1_jump lin3s7_blk lin3e112_cls lin3e112_join lin3e122_seq lin3e477_count lin3e331_read lin3e705_end
 lin3e706_join lin3e93_sweep ListNotations.
Local Open Scope nat_scope.
Lemma left_one m : leftCount m=1 <-> (m mod 4=0 \/ m mod 4=1).
Proof.
 unfold leftCount. rewrite (pair_selected m false). unfold lin3e137_cnt.hf.
 assert (X:exists x,m=2*x \/ m=2*x+1).
 { exists (m/2). pose proof (Nat.div_mod_eq m 2). pose proof (Nat.mod_upper_bound m 2 ltac:(lia)). lia. }
 assert (Y:exists y,(m+1)/2=2*y \/ (m+1)/2=2*y+1).
 { exists ((m+1)/2/2). pose proof (Nat.div_mod_eq ((m+1)/2) 2).
   pose proof (Nat.mod_upper_bound ((m+1)/2) 2 ltac:(lia)). lia. }
 pose proof (Nat.div_mod_eq (m+1) 2) as D2. pose proof (Nat.mod_upper_bound (m+1) 2 ltac:(lia)) as B2.
 pose proof (Nat.div_mod_eq m 4) as D4. pose proof (Nat.mod_upper_bound m 4 ltac:(lia)) as B4.
 set (hm:=(m+1)/2) in *. set (r2:=(m+1) mod 2) in *. set (j4:=m/4) in *. set (r4:=m mod 4) in *.
 destruct X as (x & [X|X]),Y as (y & [Y|Y]);rewrite Y.
 - assert (A:Nat.even m=true) by (apply Nat.even_spec;exists x;lia).
   assert (B:Nat.odd (2*y)=false) by (rewrite Nat.odd_mul;reflexivity).
   rewrite A,B. cbn [Bool.eqb]. lia.
 - assert (A:Nat.even m=true) by (apply Nat.even_spec;exists x;lia).
   assert (B:Nat.odd (2*y+1)=true) by (apply Nat.odd_spec;exists y;lia).
   rewrite A,B. cbn [Bool.eqb]. lia.
 - assert (A:Nat.even m=false).
   { assert (Z:Nat.odd m=true) by (apply Nat.odd_spec;exists x;lia).
     unfold Nat.odd in Z. destruct (Nat.even m);[discriminate|reflexivity]. }
   assert (B:Nat.odd (2*y)=false) by (rewrite Nat.odd_mul;reflexivity).
   rewrite A,B. cbn [Bool.eqb negb]. lia.
 - assert (A:Nat.even m=false).
   { assert (Z:Nat.odd m=true) by (apply Nat.odd_spec;exists x;lia).
     unfold Nat.odd in Z. destruct (Nat.even m);[discriminate|reflexivity]. }
   assert (B:Nat.odd (2*y+1)=true) by (apply Nat.odd_spec;exists y;lia).
   rewrite A,B. cbn [Bool.eqb negb]. lia.
Qed.
Definition overParent m (s:sst) W (K:list nat) np G n (obj:side->side) :=
 cfgS s W (ls (Lpin m) (K++[O;np])) n ([S0]^^(N.to_nat G) *> obj 0inf).
Definition atChild m Fb t g R dst :=
 let q:=qE m in
 exists s' np,1<=s'<=2*Lp q /\ UO q t1 s'=LamL m Fb /\ NF (blkS q s') /\
 (Z.of_nat np=tAzE (seqL m)-3*Z.of_nat s')%Z /\
 Rep (scE m Fb) (WcE m) (N.of_nat (GE m Fb)) /\
 dst=overParent m (scE m Fb) (WcE m) (Kpar q s') np (N.of_nat (GE m Fb)) 2 (incoming m t g R).
Theorem singleton_child m Fb n Gx R cf :
 Nat.even m=false -> 1<=n -> expOK (i0K (S m+2)+(nnL m-2)) (n+1) ->
 TrS (S m+2) (nnL m) n Gx [] R (lin3e326_suffix.last_left (S m+2) (nnL m) (Lres m Fb)) cf ->
 exists dst,cf -[tm]->+ dst /\ atChild m Fb n Gx R dst.
Proof.
 intros Em N1 E H.
 assert (J:nnL m=nnE m) by (unfold nnL;rewrite Em;reflexivity).
 assert (H':TrS (S m+2) (nnE m) n Gx [] R
   (resN (LE (seqL m) (FbStop m Fb))
     [(nk (P0K (S m+2)) (dK (S m+2)) (G0K (S m+2)) (nnE m),Wk (P0K (S m+2)) (dK (S m+2)) (G0K (S m+2)) (nnE m))]) cf).
 { rewrite <-J. revert H. unfold lin3e326_suffix.last_left,Lres. rewrite Em. exact (fun x=>x). }
 destruct (EB_join m Fb n Gx [] R cf Em N1 H' (eb4 m Fb Em)) as (s' & np & B1 & B2 & B4 & B5 & RR).
 rewrite J in E. rewrite (lead_ok (S m+2) (nnE m) n Gx R ltac:(lia) E) in RR.
 assert (H5:(5<=LpN (qE m-1))%N)
   by (rewrite LpN_eq;pose proof (lin3c1_entry.Lp_ge5 (qE m-1) ltac:(lia));lia).
 assert (HL:length (WcE m)=qE m-1) by apply blkN_length.
 assert (HRp:Rep (scE m Fb) (WcE m) (N.of_nat (GE m Fb))).
 { unfold Rep. split;[intro E0;rewrite E0 in HL;cbn [length] in HL;lia|]. split;[exact HL|].
   split;[reflexivity|]. unfold Eh. cbn [hv]. lia. }
 eexists. split;[exact RR|].
 exists s',np. split;[exact B1|]. split;[exact B2|]. split;[exact B4|]. split;[exact B5|].
 split;[exact HRp|].
 unfold overParent,incoming. rewrite J. cbn [cfgS].
 rewrite (endO0 (WcE m) (qE m-1) _ _ _ HL H5 eq_refl),Nat2N.id. reflexivity.
Qed.
End lin3f02_child.

Module lin3f02_last.
Import lin3r_rules lin3e221_loop lin3e36_res lin3e108_l1s lin3e79_pop lin3e137_cnt lin3e368_origin lin3e451_pairs lin3e705_end lin3e96_ind
 lin3e706_shape lin3e706_single lin3f01_trail lin3f02_child.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem tail_child n Fb h a t g R c :
 let m:=S n in let k:=level n in
 Nat.even m=false -> leftCount m=1 ->
 firstIndex false h=i0K k+a -> 2*h+4<=cntA m false ->
 tailAt n (Lres m Fb) h a t g R c ->
 exists dst,c -[tm]->+ dst /\
 atChild m Fb (tailSeed m+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) dst.
Proof.
 intros m k E One I N Start. unfold tailAt in Start. cbv zeta in Start.
 pose proof (terminal_index n h a I N) as Z.
 pose proof (final_exp m) as Exp. cbv zeta in Exp.
 fold m in Z. unfold endIndex in Z,Exp. rewrite One in Z,Exp.
 replace (nnL m+1-1) with (nnL m) in Z,Exp by lia.
 fold k m in Start. rewrite Z,One in Start.
 unfold lin3e451_pairs.residual in Start. cbn [seq map] in Start.
 rewrite (proj1 (lin3e79_pop.chk_shift k (nnL m) ltac:(unfold k,level;lia))) in Start.
 exact (singleton_child m Fb (tailSeed m+1) _ _ c E ltac:(lia) Exp Start).
Qed.
End lin3f02_last.

Module lin3f40_pay.
Import lin3f07_class lin3f07_parent lin3e714_reserve lin3f10_guard lin3e121_ind lin3e121_c0 lin3e91_irr lin3e111_marg lin3e112_cls lin3f02_child
 lin3e101_hand lin3e22_fam lin3e17_val lin3e93_sweep lin3e136_fs lin3k_phi lin3e48_abse lin3b1_jump.
Local Open Scope Z_scope.
Notation p4 := lin3e93_sweep.p4.
Lemma p4z n : p4 n=4^Z.of_nat n.
Proof. apply lin3e93_sweep.p4_eq. Qed.
Lemma p4_sum a b : p4 (a+b)=p4 a*p4 b.
Proof. rewrite !p4z,Nat2Z.inj_add,Z.pow_add_r by lia. reflexivity. Qed.
Lemma p4_gt n : 0<p4 n.
Proof. rewrite p4z. apply Z.pow_pos_nonneg;lia. Qed.
Lemma p4_next n : p4 (S n)=4*p4 n.
Proof. rewrite !p4z,Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity. Qed.
Lemma p4_split a b : (a<=b)%nat -> p4 b=p4 a*p4 (b-a).
Proof. intro H. rewrite <-p4_sum. f_equal. lia. Qed.
Lemma p4_15 : p4 15=1073741824.
Proof. rewrite p4z. reflexivity. Qed.
Lemma p4_lin n : (5<=n)%nat -> 8*Z.of_nat n+208<=p4 n.
Proof.
 induction n as [|n IH];[lia|]. intro H.
 destruct (Nat.eq_dec n 4) as [->|N];[rewrite p4z;cbn;lia|].
 rewrite p4_next. specialize (IH ltac:(lia)). lia.
Qed.
Lemma p4_id n : Z.of_nat n<p4 n.
Proof.
 induction n as [|n IH];[rewrite p4z;cbn;lia|]. rewrite p4_next. pose proof (p4_gt n). lia.
Qed.
Lemma Lp_p4 q : 3*Z.of_nat (Lp q)+1=p4 (S q).
Proof.
 induction q as [|q IH];[rewrite p4z;reflexivity|].
 cbn [Lp]. rewrite (p4_next (S q)). lia.
Qed.
Lemma Lp_p4a q : 3*Z.of_nat (Lp q)+1=4*p4 q.
Proof. rewrite Lp_p4. apply p4_next. Qed.
Lemma Lp_p4b q : 3*Z.of_nat (Lp (S q))+1=16*p4 q.
Proof. rewrite Lp_p4,!p4_next. lia. Qed.
Theorem margin_gap_cap r X k h q b st :
 lin3xs6_rel.rOK r -> 0<=X -> (15<=q)%nat -> lin3xs6_rel.margin r X k h q b st ->
 2*p4 (q-15)<=endGap st+4*Z.of_nat q+6+Z.of_nat (tlen (kT k)).
Proof.
 intros [Hr1 Hr2] HX Hq (HF & m & HM & Hz).
 pose proof (p4_split 15 q Hq) as Eq. rewrite p4_15 in Eq.
 pose proof (p4_gt (q-15)) as HY. set (Y:=p4 (q-15)) in *.
 assert (Hk:0<=keep k X) by (unfold keep;destruct (isV k);lia).
 destruct st as [[[k0 Hd] q0] Fv]. destruct HF as (-> & HL & -> & _).
 unfold zl in Hz. unfold Mg in HM.
 destruct Hd as [|hd [|hd2 Hd]].
 - assert (Hm:0<m-keep k X) by nia.
   assert (Hb:r*(m-keep k X)<=1073741824*(m-keep k X)) by (apply Z.mul_le_mono_nonneg_r;lia).
   assert (Hm2:2*Y<=m) by lia.
   destruct k;cbn [endGap];lia.
 - destruct HM as [Hh HM].
   assert (Hm:0<m-keep k X) by nia.
   assert (Hb:r*(m-keep k X)<=1073741824*(m-keep k X)) by (apply Z.mul_le_mono_nonneg_r;lia).
   assert (Hm2:4*Y<=m) by lia.
   pose proof (p4_next q) as EN.
   assert (Hh2:Z.of_nat hd=0 \/ Z.of_nat hd=1) by lia.
   destruct Hh2 as [E|E];rewrite E in HM;destruct k;cbn [endGap];unfold tofs;lia.
 - destruct HM.
Qed.
Theorem margin_gap r X k h q b st :
 rOK r -> 0<=X -> (15<=q)%nat -> lin3e714_reserve.margin r X k h q b st ->
 2*p4 (q-15)<=endGap st+4*Z.of_nat q+6+Z.of_nat (tlen (kT k)).
Proof. intros (R & _) HX Hq F. exact (margin_gap_cap 1073741824 X k h q b st ltac:(unfold lin3xs6_rel.rOK;lia) HX Hq (lin3xs6_rel.marginF_cap r X k h q b st R F)). Qed.
Theorem margin_endOK_cap r X k h q b st :
 lin3xs6_rel.rOK r -> 0<=X -> (32<=q)%nat -> lin3xs6_rel.margin r X k h q b st -> endOK st.
Proof.
 intros [Hr1 Hr2] HX Hq (HF & m & HM & Hz).
 pose proof (p4_split 15 q ltac:(lia)) as Eq. rewrite p4_15 in Eq.
 pose proof (p4_lin (q-15) ltac:(lia)) as HL.
 pose proof (p4_gt (q-15)) as HY. set (Y:=p4 (q-15)) in *.
 assert (Hk:0<=keep k X) by (unfold keep;destruct (isV k);lia).
 destruct st as [[[k0 Hd] q0] Fv]. destruct HF as (-> & HL0 & -> & _).
 unfold zl in Hz. unfold Mg in HM.
 destruct Hd as [|hd [|hd2 Hd]].
 - assert (Hm:0<m-keep k X) by nia.
   assert (Hb:r*(m-keep k X)<=1073741824*(m-keep k X)) by (apply Z.mul_le_mono_nonneg_r;lia).
   cbn [endOK]. split;lia.
 - destruct HM as [Hh HM].
   assert (Hm:0<m-keep k X) by nia.
   assert (Hb:r*(m-keep k X)<=1073741824*(m-keep k X)) by (apply Z.mul_le_mono_nonneg_r;lia).
   pose proof (p4_next q) as EN. cbn [endOK]. split;lia.
 - destruct HM.
Qed.
Theorem margin_endOK r X k h q b st :
 rOK r -> 0<=X -> (32<=q)%nat -> lin3e714_reserve.margin r X k h q b st -> endOK st.
Proof. intros (R & _) HX Hq F. exact (margin_endOK_cap 1073741824 X k h q b st ltac:(unfold lin3xs6_rel.rOK;lia) HX Hq (lin3xs6_rel.marginF_cap r X k h q b st R F)). Qed.
Lemma EvE_upper p x : EvEOf p x<=530*16^Z.of_nat p.
Proof.
 unfold EvEOf. assert (H16:0<16^Z.of_nat p) by (apply Z.pow_pos_nonneg;lia).
 assert (H4:0<4^Z.of_nat p) by (apply Z.pow_pos_nonneg;lia).
 apply Z.div_le_upper_bound;[lia|]. nia.
Qed.
Lemma abs0_upper q : absI 0 (dtsN q)<=2*4^Z.of_nat q.
Proof.
 pose proof (absI_dts q) as H.
 assert (H16:0<16^Z.of_nat q) by (apply Z.pow_pos_nonneg;lia).
 assert (H4:0<4^Z.of_nat q) by (apply Z.pow_pos_nonneg;lia). lia.
Qed.
Theorem c0cost_upper p q x Fb :
 c0cost p q x Fb<=16*4^Z.of_nat q*(530*16^Z.of_nat p+2)+5*Z.of_nat (2*p+4+q+2)+20.
Proof.
 pose proof (c0cost_bnd p q x Fb) as H. cbv zeta in H. destruct H as [_ H].
 rewrite absI_aff,dtsN_length in H.
 pose proof (abs0_upper q) as H0. pose proof (EvE_upper p x) as HE.
 assert (H4:0<4^Z.of_nat q) by (apply Z.pow_pos_nonneg;lia).
 assert (HI:4^Z.of_nat q*(EvEOf p x-Z.of_N (Fb-4))<=4^Z.of_nat q*(530*16^Z.of_nat p))
   by (apply Z.mul_le_mono_nonneg_l;lia).
 lia.
Qed.
Theorem costL_upper m Fb : Nat.even m=false -> costL m Fb<=p4 (3*qE m+6).
Proof.
 intro Em. pose proof (qE_pk m Em) as Eq.
 set (p:=lin3e56_memo.lp (lin3e72_ind.seqL (S m))).
 assert (Ep:p=(qE m-1)%nat) by (unfold p;rewrite lin3e84_seq.lp_S;lia).
 match goal with |- c0cost ?p0 ?q0 ?x0 ?F0<=_ => pose proof (c0cost_upper p0 q0 x0 F0) as H end.
 fold p in H.
 replace (S (qE m)) with (p+2)%nat in H by lia.
 replace (3*qE m+6)%nat with (p+(p+(p+9)))%nat by lia.
 rewrite !p4_sum. rewrite (p4z 9). change (4^Z.of_nat 9) with 262144.
 rewrite (Nat2Z.inj_add p 2),Z.pow_add_r in H by lia. change (4^Z.of_nat 2) with 16 in H.
 replace (16^Z.of_nat p) with (4^Z.of_nat p*4^Z.of_nat p) in H
   by (rewrite <-Z.pow_mul_l;reflexivity).
 rewrite <-p4z in H. pose proof (p4_id p) as Hp. pose proof (p4_gt p) as Hp0.
 set (a:=p4 p) in *.
 assert (H1:1<=a*a) by nia. assert (H2:a<=a*a) by nia. assert (H3:a*a<=a*(a*a)) by nia.
 replace (S (qE m)) with (p+2)%nat by lia.
 eapply Z.le_trans;[exact H|]. clear H.
 assert (E1:16*(a*16)*(530*(a*a)+2)=135680*(a*(a*a))+512*a) by ring.
 assert (E2:a*(a*(a*262144))=262144*(a*(a*a))) by ring.
 rewrite E1,E2. lia.
Qed.
Theorem kEB_lower m Fb t g R c :
 Nat.even m=false -> atChild m Fb t g R c -> -6*Z.of_nat (Lp (S (qE m)))<=kEB m Fb.
Proof.
 intros Em (s' & np & B1 & B2 & B4 & B5 & HRp & _).
 pose proof (qE_pk m Em) as Eq.
 destruct (parent_law (qE m) s' ltac:(lia) ltac:(lia) B4) as (_ & _ & _ & _ & _ & _ & sp & Hsp & Esp & EP).
 pose proof (eb_cells m Fb s' sp Em B1 B2 B4 Esp EP) as Ek. lia.
Qed.
Lemma tlen_kT k : (tlen (kT k)<=16)%nat.
Proof. destruct k;vm_compute;lia. Qed.
Theorem margin_pays m Fb t g R c (len:nat) st r X k h q b (res:nat) :
 Nat.even m=false -> atChild m Fb t g R c ->
 rOK r -> 0<=X -> lin3e714_reserve.margin r X k h q b st ->
 (3*qE m+24<=q)%nat -> (res+21<=q)%nat ->
 endOK st /\ costL m Fb<=ggR m Fb len st /\
 1024*p4 res<=ggR m Fb len st-costL m Fb.
Proof.
 intros Em HA Hr HX HM Hq Hres.
 pose proof (qE_pk m Em) as Eq.
 split;[exact (margin_endOK r X k h q b st Hr HX ltac:(lia) HM)|].
 pose proof (margin_gap r X k h q b st Hr HX ltac:(lia) HM) as HG.
 pose proof (costL_upper m Fb Em) as HC.
 pose proof (kEB_lower m Fb t g R c Em HA) as HK.
 pose proof (tlen_kT k) as HT.
 pose proof (Lp_p4a (qE m)) as L1. pose proof (Lp_p4b (qE m)) as L2.
 pose proof (p4_id (qE m)) as Hid.
 pose proof (p4_lin (q-15) ltac:(lia)) as HL.
 pose proof (p4_split (3*qE m+6+3) (q-15) ltac:(lia)) as S1. rewrite p4_sum in S1.
 pose proof (p4_split (qE m+4) (q-15) ltac:(lia)) as S2. rewrite p4_sum in S2.
 pose proof (p4_split (res+6) (q-15) ltac:(lia)) as S3. rewrite p4_sum in S3.
 rewrite (p4z 3) in S1. change (4^Z.of_nat 3) with 64 in S1.
 rewrite (p4z 4) in S2. change (4^Z.of_nat 4) with 256 in S2.
 rewrite (p4z 6) in S3. change (4^Z.of_nat 6) with 4096 in S3.
 pose proof (p4_gt (q-15-(3*qE m+6+3))) as G1.
 pose proof (p4_gt (q-15-(qE m+4))) as G2.
 pose proof (p4_gt (q-15-(res+6))) as G3.
 pose proof (p4_gt (3*qE m+6)) as G4. pose proof (p4_gt (qE m)) as G5. pose proof (p4_gt res) as G6.
 set (Y:=p4 (q-15)) in *. set (C:=p4 (3*qE m+6)) in *. set (E:=p4 (qE m)) in *. set (Rr:=p4 res) in *.
 assert (A1:64*C<=Y) by (clear -S1 G1 G4;nia).
 assert (A2:256*E<=Y) by (clear -S2 G2 G5;nia).
 assert (A3:4096*Rr<=Y) by (clear -S3 G3 G6;nia).
 clear S1 S2 S3 G1 G2 G3. unfold ggR. clearbody Y C E Rr. lia.
Qed.
End lin3f40_pay.

Module lin3f28_entry.
Import Znumtheory Zpow_facts lin3r_rules lin3k_phi lin3e9_unit lin3e84_seq lin3e91_sweep lin3e101_hand lin3e107_cfold lin3e112_cls lin3e112_join
 lin3e121_ind lin3e706_join lin3f02_child lin3e51_blife lin3e23_body lin3f07_parent lin3e93_sweep lin3f07_class lin3f40_gap.
Local Open Scope nat_scope.
Theorem child_gap0 m Fb t g R c obj (len:nat) (st:sst) :
 Nat.even m=false -> atChild m Fb t g R c ->
 StepOKC (scE m Fb) obj len st -> obj 0inf=incoming m t g R 0inf -> endOK st ->
 (costL m Fb<=ggR m Fb len st)%Z ->
 exists dst,c -[tm]->+ dst /\
 DeathGap m Fb (Z.to_nat (ggR m Fb len st-costL m Fb)) (endTail st) dst.
Proof.
 intros Em (s' & np & B1 & B2 & B4 & B5 & HRp & ->) HS E0 HE Hcost.
 pose proof (costL_pos m Fb Em) as Hc0.
 assert (Hq:1<=qE m) by lia.
 destruct (parent_law (qE m) s' Hq ltac:(lia) B4) as (HKp & HU & EFw & _ & _ & _ & sp & Hsp & Esp & EP).
 pose proof (eb_gap m Fb s' np sp Em B1 B2 B4 B5 Esp) as Ea.
 pose proof (eb_cells m Fb s' sp Em B1 B2 B4 Esp EP) as Ek.
 pose proof (lin3e51_blife.clO_le (S (qE m)) sp) as Hcl.
 pose proof (lin3e51_blife.Lp_ge (qE m)) as HLp.
 unfold ggR in Hcost. unfold ggR.
 set (CC:=(Z.of_nat (2+clS (scE m Fb) (WcE m)+GE m Fb+len)+endGap st)%Z) in *.
 set (gg:=Z.to_nat (CC-3+kEB m Fb-21-8*Z.of_nat (Lp (qE m))-4*Z.of_nat (qE m))).
 set (GG:=Z.to_nat (CC-3)).
 assert (OK:parentOK (Kpar (qE m) s') (S (qE m)) sp (hdd (hbS (qE m) s')::dg (blkS (qE m) s')++[0;1])).
 { split;[exact HKp|]. split;[lia|]. split;[exact Hsp|]. split;[exact HU|]. split;[exact EFw|exact EP]. }
 assert (HG:gapEq (S (qE m)) sp GG gg).
 { unfold gapEq,GG,gg. replace (S (qE m)-1) with (qE m) by lia. lia. }
 pose proof (end_return (scE m Fb) obj len st (WcE m) (N.of_nat (GE m Fb)) 2
   (Kpar (qE m) s') (S (qE m)) sp np _ (map N.to_nat (pinchK m)) GG gg
   HRp HS HE OK (pinchK_ge2 m) HG ltac:(rewrite Nat2N.id;unfold GG;fold CC;(clear - CC Ek Esp HLp Hc0 Hcl Hcost;lia))) as R1.
 rewrite E0 in R1. unfold pinched in R1. rewrite !retS_app in R1. cbn [retS] in R1.
 replace (6+3*sp+(3+np)-2) with (N.to_nat (aE sp np)) in R1 by (unfold aE;(clear - CC Ek Esp HLp Hc0 Hcl Hcost;lia)).
 assert (EaN:aE sp np=aEBN m Fb) by (rewrite <-Ea,N2Z.id;reflexivity).
 rewrite EaN in R1.
 destruct (pinch_irr_tail m (aEBN m Fb) (S (qE m)) gg _
   (eb_IrrL m Fb _ 1 gg Em eq_refl ltac:(unfold gg;(clear - B1 B5 CC Ea EaN Ek Esp HLp Hc0 Hcl Hcost;lia))) (Fin_endTail st)) as (gd & Eg & R2).
 eexists. split;[exact (progress_trans _ _ _ _ R1 R2)|].
 exists gd. split;[exact Eg|].
 replace (Z.to_nat (CC-3+kEB m Fb-21-8*Z.of_nat (Lp (qE m))-4*Z.of_nat (qE m)-costL m Fb))
   with (N.to_nat (Z.to_N (Z.of_nat gg-costL m Fb))) by (unfold gg;(clear - B1 B5 CC Ea EaN Ek Esp HLp Hc0 Hcl Hcost;lia)).
 reflexivity.
Qed.
End lin3f28_entry.

Module lin3zq_tail.
(* The end of a level with odd m, by general laws: from the join with the child (atChild) and the fold of the remainder at the right
   (any StepOKC up to a state st) to the opening of the next level (child_opens).  No digits; level 4 is m = 1. *)
(* what the level above needs from the state st in which the remainder at the right is folded *)
Import lin3r_rules lin3e84_seq lin3e112_join lin3e112_cls lin3e107_cfold lin3e108_l1s lin3e137_cnt lin3e200_gap lin3e201_apply lin3e201_law
 lin3e368_origin lin3e451_pairs lin3e705_end lin3e706_join lin3e706_shape lin3e706_single lin3f01_trail lin3f02_child lin3f02_last lin3f07_parent
 lin3f07_class lin3f28_entry lin3f40_gap lin3e93_sweep lin3e91_irr lin3e121_ind lin3e35_kap lin3e36_res lin3e92_inv lin3e83_law lin3e37_lean
 lin3e221_loop lin3e72_ind lin3e17_val lin3e96_ind lin3e202_path lin3e203_parent lin3e328_opening lin3e356_opening.
Local Notation tm := lin3r_rules.tm.
Definition spare m Fb len st := Z.to_nat (ggR m Fb len st-costL m Fb).
Record rest_ok m Fb t g R (len:nat) (st:sst) : Prop := {
 r_fold : exists obj, StepOKC (scE m Fb) obj len st /\ obj 0inf=incoming m t g R 0inf;
 r_end : endOK st;
 r_cost : (costL m Fb<=ggR m Fb len st)%Z;
 r_need : needed (t0 m)<=spare m Fb len st;
 r_room : roomV (t0 m) (spare m Fb len st) }.
Definition opened m Fb g rr src := exists gd c, lin3e196_born.birth_cost (P0K (S (S m)+2)) c /\
 Z.of_nat gd=gDeath (S (S m)) (seqL (S m)) (Fb0of m (aEBN m Fb)) (dtsN (S (qE m))) /\
 open_sum m g rr src (Lres (S m) (Z.to_N (Fb1I (S (S m)) (seqL (S m)) (Fb0of m (aEBN m Fb)) (dtsN (S (qE m)))))) (opening_width m g (Z.of_nat gd) c).
Lemma gap_opens m Fb g rr src dst : Nat.even m=false -> src -[tm]->+ dst -> DeathGap m Fb g rr dst -> needed (t0 m)<=g -> roomV (t0 m) g ->
 opened m Fb g rr src.
Proof.
 intros E Run (gd & D & ->) N V. rewrite next_front in Run.
 destruct (opening_mass m Fb _ gd g rr src E D N V Run) as (b & B & W).
 exists gd,b. exact (conj B (conj D W)).
Qed.
Theorem child_opens m Fb t g R src c len st : Nat.even m=false -> src -[tm]->* c -> atChild m Fb t g R c -> rest_ok m Fb t g R len st ->
 opened m Fb (spare m Fb len st) (endTail st) src.
Proof.
 intros E Pre A [(obj & S & O) K C N V].
 destruct (child_gap0 m Fb t g R c obj len st E A S O K C) as (dst & Run & D).
 exact (gap_opens m Fb _ _ src dst E (evstep_progress_trans _ _ _ _ Pre Run) D N V).
Qed.
(* the numbers of level 4's row at chunk 440, with 86 numbers in it *)
Lemma count4 : cntA 1 false=487.
Proof. pose proof cntF_vals as (H & _). change (cntA 1 false) with (cntF 1). lia. Qed.
Lemma left4 : leftCount 1=1.
Proof. unfold leftCount. rewrite count4. reflexivity. Qed.
Lemma seed4 : 2=tailSeed 1+1.
Proof. unfold tailSeed. rewrite left4. reflexivity. Qed.
Lemma fit4 : 2*222+4<=cntA 1 false.
Proof. rewrite count4. lia. Qed.
Lemma exp4 : expOK 442 88.
Proof. unfold expOK. lia. Qed.
End lin3zq_tail.

Module lin3zq_fold.
(* The fold of the remainder at the right of a level with odd m, from bounds on its items: the two marks after the join, then any list of
   items that a list of boxes covers.  Result: rest_ok, the open condition of lin3zq_tail. *)
Import lin3r_rules lin3k_phi lin3e51_sweepv lin3e84_seq lin3e96_ind lin3e93_sweep lin3e105_skel lin3e107_cfold lin3e111_item lin3e111_marg
 lin3e112_join lin3e112_cls lin3e123_tg lin3e123_chk lin3e123_ea lin3e130_cy lin3e395_pad lin3e121_ind lin3e201_apply lin3e201_law lin3e202_path
 lin3e203_parent lin3e203_ret lin3e706_join lin3f02_child lin3f07_parent lin3f07_class lin3f10_entry lin3f40_pay lin3zq_tail.
Local Notation p4 := lin3e93_sweep.p4.
Lemma fits_both s k q b : fitsA s ((k,1,q,b),(2^31-2^25)%Z,399507454%Z) -> fitsT s ((k,1,q,b),399507454%Z).
Proof.
 destruct s as [[[j Hd] p] Iv]. intros (F & K & hd & a & c & -> & H & (L & U) & A & B).
 split;[exact F|]. exists (Z.min a c). split;[cbn [Mg];split;[exact H|];destruct F as (_ & _ & <- & _);lia|].
 destruct F as (_ & _ & -> & _). cbn [zl]. pose proof (lin3e111_conv.p4_pos q).
 destruct (Z.min_spec a c) as [[_ ->]|[_ ->]];[|exact B]. eapply Z.le_trans;[|exact A]. apply Z.mul_le_mono_nonneg_r;lia.
Qed.
Lemma fits_margin s k hl q b c : (268435456<=c)%Z -> fitsT s ((k,hl,q,b),c) -> lin3e714_reserve.margin 16 0 k hl q b s.
Proof.
 intros C (F & m & M & H). apply lin3xs6_rel.marginF_low;[lia|]. split;[exact F|]. exists m. split;[exact M|].
 replace (m-lin3xs6_rel.keep k 0)%Z with m by (unfold lin3xs6_rel.keep;destruct k;cbn;lia).
 assert (0<=zl s)%Z by (rewrite (zl_fits _ _ F);pose proof (zlK_ge (k,hl,q,b)) as Z0;pose proof (lin3e111_conv.p4_pos (qK (k,hl,q,b)));lia).
 assert (268435456*zl s<=c*zl s)%Z by (apply Z.mul_le_mono_nonneg_r;assumption). unfold UU in H. change (2^32)%Z with 4294967296%Z in H. lia.
Qed.
Lemma room_enough t g res : 20<=t -> 7*t+16<=res -> (1024*p4 res<=Z.of_nat g)%Z -> needed t<=g /\ roomV t g.
Proof.
 intros T R G. destruct (layout t T) as (_ & Y & _ & _ & B). set (j:=front t-1) in *.
 assert (J:j=3*t+6) by (unfold j,front;lia).
 pose proof (Lp_p4 j) as L. pose proof (p4_split (S j) (7*t+20) ltac:(lia)) as S1.
 pose proof (p4_split (7*t+16) res R) as S2. pose proof (p4_gt (res-(7*t+16))) as G2.
 pose proof (p4_gt (7*t+16)) as G3. pose proof (p4_sum (7*t+16) 4) as S3. replace (7*t+16+4) with (7*t+20) in S3 by lia.
 rewrite (p4z 4) in S3. change (4^Z.of_nat 4)%Z with 256%Z in S3.
 pose proof (p4_gt (S j)) as G4. pose proof (p4_id (7*t+20)) as I0.
 pose proof (p4_lin (7*t+20-S j) ltac:(lia)) as I1.
 assert (P:power (sizeV t)=p4 (7*t+20)) by (unfold power,sizeV;rewrite p4z;f_equal;lia).
 assert (N:(Z.of_nat (needed t)<=3*p4 (S j)+4*Z.of_nat j+9)%Z) by lia.
 assert (I2:(Z.of_nat (S j)<p4 (S j))%Z) by apply p4_id.
 assert (A1:(208*p4 (S j)<=p4 (7*t+20))%Z) by (rewrite S1;nia).
 assert (A2:(1024*p4 (7*t+16)<=1024*p4 res)%Z) by (rewrite S2;nia).
 unfold roomV. rewrite P. split;lia.
Qed.
Theorem odd_fold m Fb t g R c X g1 g2 xs ss its gs g0 hl P :
 Nat.even m=false -> atChild m Fb t g R c ->
 incoming m t g R 0inf=itemsV (XM g1::XM g2::its++[XO (OA gs g0)]) 0inf ->
 64<=qE m-1 -> (p4 (qE m-1)=16*X)%Z -> (2^40<=X)%Z ->
 rN g1=1 -> rN g2=2 -> (87*X-8<=4*Z.of_N g1)%Z -> (Z.of_N g1<=64*X)%Z -> (Z.of_N g2=8*X-2)%Z ->
 cfull4 K1 1 (N.of_nat (S (S (qE m-1)))) 399507454 xs ss (KV,hl,P,268435456%Z)=true -> Forall fzI xs ->
 Forall2 inItB its (map toIt xs) -> segsOK gs (map toSeg ss) ->
 3*qE m+24<=N.to_nat P -> 7*t0 m+37<=N.to_nat P ->
 exists len st rho cc, ((268435456<=cc)%Z /\ fitsT st ((KV,hl,N.to_nat P,rho),cc)) /\ rest_ok m Fb t g R len st /\
  (1024*p4 (N.to_nat P-21)<=Z.of_nat (spare m Fb len st))%Z /\
  exists g',(Z.of_N g'<=2*p4 (N.to_nat P))%Z /\ len=ilen (XM g1::XM g2::its++[XO (OA gs g')]) /\
   vsweepY (scE m Fb) (XM g1::XM g2::its++[XO (OA gs g')])=Some st.
Proof.
 intros E A Inc Q0 Q1 Q2 R1 R2 L1 U1 E2 Ck Fz Bx Sg Pq Pt.
 destruct (front_fitsA X K1 (qE m-1) _ _ g1 g2 (eb_start m Fb E) Q0 Q1 Q2 R1 R2 L1 U1 E2) as (d & V & D).
 pose proof (fits_both _ _ _ _ D) as T. rewrite <-(Nat2N.id (S (S (qE m-1)))) in T.
 destruct (small_fold _ _ _ _ _ _ _ _ _ _ Ck Fz 2 its gs d ltac:(lia) Bx Sg T) as (g' & st & rho & cc & Hc & Bg & Sw & F & Same).
 set (all:=XM g1::XM g2::its++[XO (OA gs g')]).
 assert (W:vsweepY (scE m Fb) all=Some st).
 { unfold all. cbn [vsweepY vitemX]. cbn [vtrain] in V. destruct (vmk (scE m Fb) g1) as [s1|];[|discriminate V].
   destruct (vmk s1 g2) as [s2|];[|discriminate V]. injection V as ->. exact Sw. }
 assert (O:itemsV all 0inf=incoming m t g R 0inf) by (rewrite Inc;unfold all;cbn [itemsV];rewrite (Same g0);reflexivity).
 pose proof (proj1 (sizes m)) as T20.
 destruct (margin_pays m Fb t g R c (ilen all) st 16 0 KV hl (N.to_nat P) rho (N.to_nat P-21) E A ltac:(split;[lia|];lia) ltac:(lia)
   (fits_margin _ _ _ _ _ _ Hc F) ltac:(lia) ltac:(lia)) as (K1' & K2 & K3).
 destruct (room_enough (t0 m) (spare m Fb (ilen all) st) (N.to_nat P-21) T20 ltac:(lia) ltac:(unfold spare;lia)) as (N1 & N2).
 exists (ilen all),st,rho,cc. split;[exact (conj Hc F)|].
 assert (Lo:(1024*p4 (N.to_nat P-21)<=Z.of_nat (spare m Fb (ilen all) st))%Z) by (unfold spare;lia).
 split;[|split;[exact Lo|exists g';exact (conj Bg (conj eq_refl W))]].
 split;[exists (itemsV all);exact (conj (sweep_lawCY all _ _ W) O)|exact K1'|exact K2|exact N1|exact N2].
Qed.
Lemma tail_open st P rho cc : fitsT st ((KV,0,P,rho),cc) -> endTail st=lin3e52_even.fzV P 0inf.
Proof. destruct st as [[[k Hd] q] Iv]. intros ((-> & L & -> & _) & _). destruct Hd;[reflexivity|discriminate L]. Qed.
End lin3zq_fold.
