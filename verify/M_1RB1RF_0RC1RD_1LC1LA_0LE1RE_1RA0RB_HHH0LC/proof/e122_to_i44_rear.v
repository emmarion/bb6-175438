(* 23 former files, each a module of its old name. *)
From L3 Require lin3e106_ea lin3e477_index lin3e478_seed lin3e705_end.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk c3_to_d16_seeds c4_to_e30_gen c6_to_z09_h2 d0_to_e18_cycle d18_to_d26_hand d27_to_d36_late
 e0_to_e0_fastphi e101_to_e106_link e101_to_i18_meter e107_to_e472_return e109_to_e112_eb e111_conv_to_int e112_to_e216_room e121_to_e202_path
 e126_to_e402_gate e131_to_f79_base e134_to_i06_rear e136_to_e608_balance e137_to_e293_walk e15_to_e17_bval e17_to_e54_endl e206_to_e482_bill
 e210_to_e690_price e21_to_e196_balance e227_to_e373_lift e22_aend_to_aend e22_to_e57_ev e25_to_e67_next e331_to_e709_stage e33_to_e108_tow e35_to_e702_origin
 e37_to_e127_toti e453_to_e453_pinch e50_to_e54_e3end e50_to_e87_run e51_to_z07_low e56_to_e71_step e56_to_e84_odd e59_to_f07_parent e61_to_e112_gap
 e63_to_e72_lev e70_to_e84_gen e72_to_e76_num e74_to_e91_irr e74_to_e96_ind e77_to_e98_inst e83_to_e105_model e84_to_e734_frozen e85_to_e121_irr
 e89_to_e493_accept e89_to_e701_range e93_to_e191_boundary e94_to_e109_gh e98_to_e106_ev e9_to_e16_pi r_to_t_count.
From L3 Require lin3e122_poly.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e395_join.
Import lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3s7_blk lin3e15_psi lin3e17_any lin3e50_sweep lin3e96_ind lin3e35_kap lin3e56_memo
 lin3e63_step lin3e36_res lin3e109_gh lin3e16_res lin3e21_res lin3e35_hcr lin3e36_resK lin3e72_ind lin3e29_chain lin3e23_seq lin3e65_lock lin3e95_odd
 lin3e106_ea lin3e77_real lin3e98_inst lin3e109_alt lin3e72_join lin3e76_gap lin3e76_res lin3e109_cst lin3e51_wakef lin3e94_trunc lin3e91_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition wakeCost m Fb0 :=
  let m0:=S m in let l:=seqL m in let ka:=(m0+2)%nat in let p:=lp l in let P0:=P0K ka in
  let nn:=(lin3e63_step.kOf l-i0K ka-1)%nat in
  let Gs:=Z.to_N (cUA (lc l)+zA (lp l) (lc l) (lgA l) (lgB l) (lin3e63_step.kOf l)) in
  let Fbs:=FbQ p (lc l) (KfL p) ka (lgA l) (lgB l) 0 Fb0 (lin3e63_step.kOf l) in
  let q:=(4*p+11)%nat in
  WkGen (Z.to_N (cntZ p (KfL p) Gs Fbs)+3) (cellsW (ZfO m0 l Fb0))
     1 (N.to_nat (gapEnd ka nn 4)) P0 (2*p+5) q +
  gOf ka nn + hOf ka nn.
Theorem measured_join m Fb0 n Gx objs R cf : Nat.even m = true ->
  let m0 := S m in let l := seqL m in
  let ka := (m0 + 2)%nat in let p := lp l in let P0 := P0K ka in let nn := (lin3e63_step.kOf l - i0K ka - 1)%nat in
  let na := nk P0 (dK ka) (G0K ka) nn in let Wa := Wk P0 (dK ka) (G0K ka) nn in
  let V := VO m0 l Fb0 in let q := (4 * p + 11)%nat in let b := Z.of_N (bneed P0) in
  let g := gOf ka nn in let h := hOf ka nn in let I := V - (g - b) in
  (1 <= n)%nat ->
  TrS ka nn n Gx objs R (resN (LOd m0 l Fb0) [(na, Wa)]) cf ->
  exists X n1, okG X /\ length X = S q /\ Ew X = 4 * I + 28 - h + h mod 4 /\
    Z.of_N n1 + Z.of_N (cellsW X) + h mod 4 = wakeCost m Fb0 /\
    progress tm cf (rden (FE (S q) t1, idx X, n1) (Lpin m) ([S0]^^(Z.to_nat (h mod 4)) *> rrOf ka nn n Gx objs R)).
Proof.
  intros Em m0 l ka p P0 nn na Wa V q b g h I Hn1 HI.
  assert (Ho : Nat.odd m0 = true) by (unfold m0; rewrite Nat.odd_succ; exact Em).
  assert (Hm : (1 <= m0)%nat) by (unfold m0; lia).
  pose proof (memo_seq_closed m) as HR. fold l m0 in HR.
  destruct (odd_premises m0 l Hm Ho HR Fb0) as (N4 & G1 & G2 & G3 & G4 & G5 & G6 & _).
  fold ka p P0 nn V q b g h I in N4, G1, G2, G3, G4, G5, G6.
  pose proof HR as (_ & HN & HL & _). destruct (fits_odd m0 l Hm HN HL Ho) as (FT & _).
  assert (Hk : (3 <= ka)%nat) by (unfold ka; (clear - Hm m0;lia)).
  assert (Hb0 : 0 <= b) by (unfold b; lia).
  destruct (trs_shape ka nn Hk FT n Gx objs R _ cf N4 Hn1 ltac:(fold g; (clear - G1 G2 N4 P0 b g ka l nn p q;lia)) ltac:(fold h; (clear - G5 N4 h ka l nn p q;lia)) HI) as (Ktop & r0 & -> & HK & HZ).
  set (rr := rrOf ka nn n Gx objs R) in *. fold g h P0 in HZ.
  pose proof (ea_odd_exact m0 l Fb0 Ktop [Tp] r0 (Z.to_nat g) (Z.to_nat h) rr Hm Ho HR) as EC. cbv zeta in EC.
  fold ka P0 nn na Wa p q in EC. fold (VO m0 l Fb0) in EC. fold V in EC.
  assert (Eb : Z.of_nat (N.to_nat (bneed P0)) = b) by (unfold b; (clear - P0;lia)).
  assert (Egb : Z.of_nat (Z.to_nat g - N.to_nat (bneed P0)) = g - b) by (clear - G1 Hb0 Eb;lia).
  rewrite Egb in EC. rewrite !Z2Nat.id in EC by (clear - G1 G5 Hb0;lia).
  specialize (EC HK eq_refl HZ ltac:(clear - Eb Egb G1 G2 G5 N4 P0 b g h ka l nn p q;lia)).
  assert (M4 : ((Z.to_nat g - N.to_nat (bneed P0)) mod 4 = 1)%nat).
  { apply Nat2Z.inj. rewrite Nat2Z.inj_mod, Egb. exact G2. }
  specialize (EC M4 G3 G4 ltac:(clear - Egb G1 G2 G5 N4 P0 b g h ka l nn p q;lia) G6).
  destruct EC as (X & n1 & A0 & A1 & A2 & A3 & Len & A4). exists X, n1. split; [exact A0|]. split; [exact A1|].
  assert (Em4 : Z.of_nat (Z.to_nat h mod 4) = h mod 4) by (rewrite Nat2Z.inj_mod, Z2Nat.id by (clear - G5 N4 h ka l nn p q;lia); reflexivity).
  rewrite Em4 in A3,Len. split; [exact A3|]. split.
  { rewrite Len. rewrite Z.sub_add. unfold wakeCost. cbv zeta. reflexivity. }
  replace (Z.to_nat (h mod 4)) with (Z.to_nat h mod 4)%nat by (clear - Egb Em4 G1 G2 N4 P0 b g h ka l nn p q;lia).
  unfold Lpin. rewrite <- (leftO m Em). exact A4.
Qed.
End lin3e395_join.

Module lin3e395_band.
Import lin3b1_jump lin3s7_blk lin3e82_word lin3e107_cfold lin3e136_gap lin3e130_ind lin3e56_memo lin3e72_ind lin3e395_join lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition initial_width m fb :=
 wakeCost m fb + 6 * Z.of_nat (S (4*lp (seqL m)+11)) + 9.
Lemma measured_width m fb X n h :
  length X=S (4*lp (seqL m)+11) -> 0<=h ->
  Z.of_N n + Z.of_N (cellsW X) + h = wakeCost m fb ->
  Z.of_nat (N.to_nat n+clS (sEA m fb) X+N.to_nat (Z.to_N h))=initial_width m fb.
Proof.
 intros A B E. unfold clS,sEA. cbv zeta. rewrite cl_P by (discriminate || reflexivity).
 change (hc []) with 0%nat. change (tlen (kT K1)) with 1%nat.
 unfold initial_width. rewrite A. lia.
Qed.
End lin3e395_band.

Module lin3i03_meter.
(* The step of the metered routes (pinch, fold, line) is the step of the child: the run and the length law.  The names below are other names of lin3f79_base's. *)
Import Individual62 lin3r_rules lin3e96_ind lin3e608_fold lin3e758_meter lin3e93_sweep.
Local Open Scope nat_scope.
Notation StepM := lin3f79_base.StepOKL.
Notation StepM_trans := lin3f79_base.StepOKL_trans.
Notation trainM_ok := lin3f79_base.vtrainC_okL.
Notation fullM_motion := lin3f79_base.full_motionL.
Notation vobjXM_ok := lin3f79_base.vobjXC_okL.
Notation vitemVM_ok := lin3f79_base.vitemVC_okL.
Notation sweepM_lawCV := lin3f79_base.sweepM_lawCV.
Lemma met_run M n s obj len e W G t r : StepM s obj len e -> Rep s W G -> meter M s W G t ->
 exists W' G' t',Rep e W' G' /\ cfgS s W (Lpin n) t ([S0]^^(N.to_nat G) *> obj r) -[tm]->* cfgS e W' (Lpin n) t' ([S0]^^(N.to_nat G') *> r) /\ meter M e W' G' t'.
Proof.
 intros St Rp Mt. destruct (St W G Rp (Lpin n) t r) as (W' & G' & t' & Rp' & X & Eq & L).
 exists W',G',t'. exact (conj Rp' (conj X (meter_move _ _ _ _ _ _ _ _ _ _ Mt L Eq))).
Qed.
Definition metAt (M:Z) (n:nat) (P:sst->Prop) (obj:side->side) (c:Q*tape) : Prop :=
 exists s W G t, P s /\ Rep s W G /\ c=counted n s W G t obj /\ meter M s W G t.
Lemma met_weaken M n (P Q:sst->Prop) obj c : (forall s,P s -> Q s) -> metAt M n P obj c -> metAt M n Q obj c.
Proof. intros H (s & W & G & t & A & B). exists s,W,G,t. exact (conj (H s A) B). Qed.
Theorem met_step M n (P Q:sst->Prop) (obj obj2:side->side) c :
 (forall s,P s -> exists o len e,StepM s o len e /\ Q e /\ obj 0inf=o (obj2 0inf)) ->
 metAt M n P obj c -> exists dst,c -[tm]->* dst /\ metAt M n Q obj2 dst.
Proof.
 intros H (s & W & G & t & A & Rp & -> & Mt). destruct (H s A) as (o & len & e & St & Qe & E).
 destruct (met_run M n s o len e W G t (obj2 0inf) St Rp Mt) as (W' & G' & t' & Rp' & X & Mt').
 unfold counted. rewrite E. eexists. split;[exact X|].
 exists e,W',G',t'. exact (conj Qe (conj Rp' (conj eq_refl Mt'))).
Qed.
End lin3i03_meter.

Module lin3e123_ea.
Import Znumtheory Zpow_facts lin3e17_law lin3e98_inst lin3e106_link lin3c1_entry lin3e17_word lin3e35_kap lin3e56_memo lin3e63_step lin3e72_ind
 lin3e36_res lin3e51_wakef lin3e17_any lin3e84_seq lin3e72_join lin3e96_ind lin3e109_alt lin3e109_cst lin3e93_sweep lin3e15_psi lin3b1_jump lin3s7_blk
 lin3e112_cls lin3e112_join lin3e105_skel lin3e111_marg lin3e123_tg.
Local Open Scope Z_scope.
Lemma lp_seq_ge m : (14 <= lp (seqL m))%nat.
Proof. induction m as [|m IH]; [vm_compute; repeat constructor|]. rewrite lp_S. lia. Qed.
Lemma ea_start m Fb0 : Nat.even m = true ->
  let m0 := S m in let l := seqL m in
  let ka := (m0 + 2)%nat in let p := lp l in let P0 := P0K ka in let nn := (lin3e63_step.kOf l - i0K ka - 1)%nat in
  let V := VO m0 l Fb0 in let q := (4 * p + 11)%nat in let b := Z.of_N (bneed P0) in
  let g := gOf ka nn in let h := hOf ka nn in let I := V - (g - b) in
  fitsT (K1, [], S q, 4 * I + 28 - h) ((K1, 0%nat, S q, bres (4 * I + 28 - h)), 1000000000).
Proof.
  intros Em m0 l ka p P0 nn V q b g h I.
  assert (Ho : Nat.odd m0 = true) by (unfold m0; rewrite Nat.odd_succ; exact Em).
  destruct (odd_premises m0 l ltac:(unfold m0; lia) Ho (memo_seq_closed m) Fb0) as (_ & _ & _ & _ & _ & _ & _ & A1 & A2 & A3 & A4 & _).
  cbv zeta in A1, A2, A3, A4. fold ka p P0 nn V q b g h I in A1, A2, A3, A4.
  assert (ED : p4 (S q) = 4 * 4 ^ Z.of_nat q) by (rewrite p4S', p4_eq; reflexivity).
  set (D := 4 * 4 ^ Z.of_nat q) in *.
  split.
  - unfold fits. repeat split. left. split; [apply bres_lt|reflexivity].
  - exists (4 * I + 28 - h - 2 * D). split.
    + unfold Mg. right. rewrite ED. lia.
    + unfold zl, UU. rewrite ED. change (2 ^ 32) with 4294967296. lia.
Qed.
Lemma eb_start m Fb1 : Nat.even m = false ->
  fitsA (scE m Fb1) ((K1, 1%nat, (qE m - 1)%nat, bres (Ew (WcE m) - Z.of_nat (GE m Fb1))), 3 * 2 ^ 30, 2 ^ 20).
Proof.
  intro Em. destruct (even_S m Em) as [He Hm].
  destruct (even_premises (S m) (seqL m) (FbStop m Fb1) Hm He (memo_seq_closed m) (FbStop_real m Fb1 Em))
    as (_ & _ & _ & _ & _ & _ & N1 & N2 & A1 & A2 & A3 & A4 & A5).
  destruct (eb_seq m Fb1 Em) as (Q1 & _). cbv zeta in N1, N2, A1, A2, A3, A4, A5, Q1.
  pose proof (lp_seq_ge m) as HL.
  set (q := qE m) in *. set (P := (q - 1)%nat).
  assert (Hq : (64 <= q)%nat) by (unfold q; lia).
  set (rho := (LpN P - 4)%N).
  assert (H5 : (5 <= LpN P)%N) by (rewrite LpN_eq; pose proof (lin3c1_entry.Lp_ge5 P ltac:(unfold P; lia)); lia).
  assert (Hr : (rho < LpN P)%N) by (unfold rho; lia).
  pose proof (lin3e15_psi.idx3 (blkN P rho) (lin3e17_word.okG_fex _ (lin3e15_psi.blk_okG P rho Hr))) as E3.
  rewrite (lin3e15_psi.idx_blkN P rho Hr), blkN_length, lin3e17_any.Ew_Ev in E3.
  pose proof (lin3e22_aend.cellsW_le3 (blkN P rho)) as C3. rewrite blkN_length in C3.
  pose proof (lin3e17_law.LpN_Z P) as EL. replace (S P) with q in EL by (unfold P; lia).
  assert (Hhc : (lin3e58_hand.hcost q <= 4)%nat) by (unfold lin3e58_hand.hcost; destruct (snd _); lia).
  assert (EZ : 4 * p4 P = 4 ^ Z.of_nat q) by (rewrite <- p4S', p4_eq; f_equal; unfold P; lia).
  pose proof (BQ_UU q Hq) as BU. pose proof (BQ_ge q) as BG. rewrite p4_eq in BU. unfold UU in BU. change (2 ^ 32) with 4294967296 in BU.
  set (hh := hE m) in *. set (II := IE m Fb1) in *.
  unfold fitsA. cbv beta iota. split.
  - unfold fits. repeat split. left. split; [apply bres_lt|reflexivity].
  - split; [discriminate|].
    exists 0%nat, (Ew (blkN P rho) - Z.of_nat (GE m Fb1)), (4 * p4 P - (Ew (blkN P rho) - Z.of_nat (GE m Fb1))).
    split; [reflexivity|]. split; [lia|].
    fold q hh II. rewrite EZ. unfold UU. change (2 ^ 32) with 4294967296. change (2 ^ 30) with 1073741824. change (2 ^ 20) with 1048576.
    lia.
Qed.
End lin3e123_ea.

Module lin3e477_count.
Import lin3e137_cnt.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem pair_selected m irr :
 Nat.even (cntA m irr) =
 (if Bool.eqb (Nat.even m) irr then negb (Nat.odd (hf m)) else Nat.odd (hf m)).
Proof.
 unfold cntA. rewrite <-kL_par. pose proof (kL_ge m).
 destruct (Nat.even m),irr;cbn [Bool.eqb];try reflexivity.
 - replace (kL m) with (S (kL m-1)) at 2 by lia.
   rewrite Nat.even_succ. unfold Nat.odd. now rewrite Bool.negb_involutive.
 - apply Nat.even_succ.
Qed.
End lin3e477_count.

Module lin3e706_shape.
Import lin3e221_loop lin3e36_res lin3e92_inv lin3e137_cnt lin3e368_origin lin3e705_end lin3e96_ind.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition endIndex m := nnL m+1-leftCount m.
Lemma stack_eq m :
 cntA m false=i0K (S m+2)+nnL m+1.
Proof.
 pose proof (kL_ge m). pose proof (Nat.Div0.mul_div_le (S m+2) 2).
 unfold nnL,cntA,i0K. unfold kL in *. destruct (Nat.even m);lia.
Qed.
Lemma terminal_index n h a :
 let m:=S n in let k:=level n in
 firstIndex false h=i0K k+a -> 2*h+4<=cntA m false ->
 a+2*turnsLeft m h=endIndex m.
Proof.
 intros m k H C. destruct (turns_spec m h C) as (_ & T).
 pose proof (stack_eq m) as Z. change (cntA m false=i0K k+nnL m+1) in Z.
 unfold endIndex,firstIndex,origin in *. lia.
Qed.
Lemma final_exp m :
 let k:=S m+2 in let a:=endIndex m in
 expOK (i0K k+(a-2)) (tailSeed m+1+1).
Proof.
 intros k a. pose proof (kL_ge m).
 pose proof (Nat.Div0.mul_div_le k 2).
 unfold expOK,a,endIndex,nnL,tailSeed,leftCount,k,i0K in *.
 unfold kL in *. destruct (Nat.even (cntA m false)),(Nat.even m);lia.
Qed.
End lin3e706_shape.

Module lin3e707_lead.
Import lin3e83_law lin3e92_crossz lin3e92_inv lin3e134_tok lin3e36_res lin3e478_ratio.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma price_fit k i a x :
 3<=k -> (x=pK k+6-4*Z.of_nat i)%Z -> expOK i (a+2) ->
 bracket (cqK k) x a -> (capK k<=tokJ k i (a+2))%Z.
Proof.
 intros K L E (X & T & _).
 apply (proj2 (cross_Y k K i (a+2) ltac:(lia) E)).
 unfold Yq. rewrite p2_pow.
 replace (a+2-2) with a by lia.
 change (5*(1479*cqK k*1021^Z.of_nat a*2^(4*Z.of_nat i-6-8*Z.of_nat a))<2^pK k)%Z.
 set (e:=(4*Z.of_nat i-6-8*Z.of_nat a)%Z).
 assert (A:(0<=e)%Z) by (unfold expOK in *;unfold e;lia).
 replace (5*(1479*cqK k*1021^Z.of_nat a*2^e))%Z with (price (cqK k) a*2^e)%Z by (unfold price;ring).
 replace (2^pK k)%Z with (limit x a*2^e)%Z.
 - apply Z.mul_lt_mono_pos_r;[apply Z.pow_pos_nonneg;lia|exact T].
 - unfold limit. rewrite <-Z.pow_add_r by (unfold e in *;lia). f_equal. unfold e. lia.
Qed.
End lin3e707_lead.

Module lin3e707_start.
Import lin3e105_skel lin3e35_kap lin3e37_lean lin3e707_guard lin3e707_token lin3e96_ind lin3e331_read lin3e56_memo lin3e72_ind lin3e72_join lin3e109_num
 lin3e123_ea lin3e130_ind lin3e707_train lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma init_margin m fb :
 let k:=S m+2 in Nat.even m=true ->
 exists b, snug k K1 0 (PK k+4) b (sEA m fb).
Proof.
 intros k E.
 pose proof (ea_start m fb E) as A. cbv zeta in A. fold (sEA m fb) in A.
 destruct (ro_basic (S m) (seqL m) ltac:(lia)
   ltac:(rewrite Nat.odd_succ;exact E) (memo_seq_closed m))
   as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & V & _).
 assert (R:S (4*lp (seqL m)+11)=PK k+4) by (unfold PK,k;lia).
 rewrite R in A.
 eexists. eapply safe_start;[exact A| |].
 - replace (PK k+4) with (S (S (S (S (PK k))))) by lia.
   rewrite !p4S'. ring.
 - pose proof (large_scale k ltac:(unfold k;lia)). lia.
Qed.
Definition front m := let k:=S m+2 in lin3e331_read.lead k (nnL m) 3 (L6K k).
End lin3e707_start.

Module lin3e760_fold.
Import lin3e82_word lin3e96_ind lin3e36_res lin3e112_join lin3e130_ind lin3e63_step lin3e109_cst lin3e72_ind lin3e206_single lin3e608_fold lin3e331_read
 lin3e92_inv lin3r_rules lin3e706_join lin3e758_meter lin3e395_join lin3e395_band lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition metFold m b t g R dst :=
 let G:=Z.to_N (lin3e109_cst.hOf (S m+2) (nnL m) mod 4) in
 exists X n, Rep (sEA m b) X G /\
 dst=counted m (sEA m b) X G n (incoming m t g R) /\
 meter (initial_width m b) (sEA m b) X G n.
Theorem met_singleton_fold m Fb0 n Gx R cf :
 Nat.even m=true -> expOK (i0K (S m+2)+(nnL m-2)) (n+1) ->
 single m Fb0 n Gx [] R cf ->
 exists dst,cf -[tm]->+ dst /\ metFold m Fb0 n Gx R dst.
Proof.
 intros Em E (Hn1 & HI).
 set (m0:=S m). set (l:=seqL m). set (ka:=(m0+2)%nat).
 set (nn:=(lin3e63_step.kOf l-i0K ka-1)%nat).
 destruct (measured_join m Fb0 n Gx [] R cf Em Hn1 HI) as (X & n1 & A0 & A1 & A2 & Eq & A3).
 fold m0 l ka nn in A1,A2,A3.
 assert (J:nnL m=nn) by (unfold nnL;rewrite Em;reflexivity).
 fold m0 ka in E. rewrite J in E.
 rewrite (lead_ok ka nn n Gx R ltac:(unfold ka;lia) E) in A3.
 set (h:=lin3e109_cst.hOf ka nn) in *.
 assert (Hm4 : 0 <= h mod 4 < 4) by (apply Z.mod_pos_bound; lia).
 assert (HR : Rep (sEA m Fb0) X (Z.to_N (h mod 4))).
 { unfold Rep, sEA. fold m0 l ka nn. cbv zeta. fold h. split; [intro E0; subst X; discriminate A1|]. split; [exact A1|].
   split; [reflexivity|]. unfold Eh. cbn [hv]. clear - A2 Hm4 h ka l m0 nn;lia. }
 eexists. split;[exact A3|].
 unfold metFold,incoming. rewrite J. fold m0 ka h.
 exists X,(N.to_nat n1). split;[exact HR|]. split.
 2: { apply meter_start;[exact HR|]. unfold lin3e757_bound.span.
      rewrite (measured_width m Fb0 X n1 (h mod 4) A1 (proj1 Hm4) Eq). lia. }
 unfold counted,sEA. cbn [cfgS]. fold m0 l ka nn h.
 rewrite (endE1 X _ _ _ _ A0 A1),N2Nat.id.
 replace (N.to_nat (Z.to_N (h mod 4))) with (Z.to_nat (h mod 4)) by (clear - Hm4 h;lia). reflexivity.
Qed.
Local Open Scope nat_scope.
End lin3e760_fold.

Module lin3e452_debt.
Import lin3e83_law Znumtheory Zpow_facts lin3e37_lean lin3e92_inv lin3e19_cert lin3e35_kap lin3e36_deb lin3e35_hcr lin3e36_res lin3e21_res lin3e9_unit
 lin3e16_turn lin3e94_trunc lin3e94_reg.
Local Open Scope Z_scope.
Section EndPair.
Variable ka : nat.
Hypothesis K : (3<=ka)%nat.
Notation P0 := (P0K ka).
Notation P := (PK ka).
Notation kc := (lin3e36_res.kcK ka).
Notation c1 := (c1Z P0 (dK ka) kc).
Notation kp := (kpZ P0 kc).
Lemma short_bill i xm x0 :
 expOK i 2 -> x0=256*xm+17*c1 ->
 30*remT ka i 2=R30 P0 c1 kp kc (debc P0) xm ->
 tokJ ka (i+2) 2<=14 ->
 exists g, R30 P0 c1 kp kc (debc P0) x0=30*(UKKv ka+Z.of_nat g) /\
           3*Z.of_nat g=14-tokJ ka (i+2) 2.
Proof.
 intros E X H T.
 pose proof (hcr_K ka K kc (debc_K ka K)) as C.
 pose proof (remT_f ka K i 2 (le_n 2) E) as F.
 pose proof (tok_div3 ka K (i+2) 2 (le_n 2) ltac:(unfold expOK in *;lia)) as B.
 pose proof (K14 ka K) as L.
 assert (A:R30 P0 c1 kp kc (debc P0) x0=30*remT ka (i+2) 2).
 { rewrite R30_aff,X. rewrite R30_aff in H. lia. }
 change (KR P+6-3*UKKv ka=14) in L.
 exists (Z.to_nat (remT ka (i+2) 2-UKKv ka)). lia.
Qed.
End EndPair.
End lin3e452_debt.

Module lin3e452_place.
Import lin3e83_law lin3e26_step lin3e30_gen Znumtheory Zpow_facts lin3e92_inv lin3r_rules lin3r_round lin3b2_rle lin3e19_cert lin3e35_kap lin3e35_hcr
 lin3e36_res lin3e36_resK lin3e21_res lin3e9_inv lin3e137_emp lin3e16_turn lin3e94_trunc lin3e33_trunc lin3e94_reg lin3e452_exit lin3e452_debt
 lin3e451_pairs.
Local Open Scope Z_scope.
Section EndPair.
Variable ka : nat.
Hypothesis K : (3<=ka)%nat.
Notation P0 := (P0K ka).
Notation kc := (lin3e36_res.kcK ka).
Notation c1 := (c1Z P0 (dK ka) kc).
Notation kp := (kpZ P0 kc).
Notation atR a := (Z.of_nat (rk P0 (dK ka) (G0K ka) a)).
Definition remaining_side i t Gx R :=
 trailR (map (fun r => (fB P0 r - 2)%N) (rzT ka i t))
    ([S1]^^6 *> [S0]^^(N.to_nat Gx) *> den R 0inf).
Definition OneLeft a t Gx R l dst :=
 let i:=(i0K ka+(a-2))%nat in
 exists X g,(2<=X)%N /\ 30*(Z.of_N X-6)=L30 P0 c1 kp kc (atR a) /\
 3*Z.of_nat g=14-tokJ ka (i+2) 2 /\
 dst=plain_return ka l X g (remaining_side i t Gx R).
Theorem zero_pair nn a t Gx R l c :
 fitsK ka nn -> (4<=a)%nat -> (a+1<=nn)%nat ->
 let i:=(i0K ka+(a-2))%nat in
 expOK i 2 -> tokJ ka (i+2) 2<=14 ->
 TrS ka a t Gx [] R (residual ka a 2 l) c ->
 exists dst,c -[tm]->+ dst /\ OneLeft a t Gx R l dst.
Proof.
 intros F A B i E T Start.
 destruct (trs_chr_any ka a t Gx [] R _ c K Start) as (X0 & top & r0 & H & L & Eq & U & Y).
 fold i in Y. change (rs (tl0 (lin3w_episodes.fw top [Tp])) r0=
     [S0]^^(N.to_nat (X0-2)) *> remaining_side i t Gx R) in Y.
 pose proof (ResOK_K ka nn K F 1 a A ltac:(lia)) as Res.
 pose proof Res as (_ & _ & _ & _ & Prev & _).
 assert (Head:30*remT ka i 2=R30 P0 c1 kp kc (debc P0) (atR (a-4)%nat)).
 { unfold TrS,InvS in Start. destruct Start as (_ & _ & _ & N & _ & HD & _).
   unfold rzT in *. destruct t;[contradiction|]. exact HD. }
 destruct (short_bill ka K i _ _ E Prev Head T) as (g & D & G).
 assert (Split:residual ka a 2 l=resS26 l (chks P0 (dK ka) (G0K ka) a 1)).
 { pose proof (pair_suffix ka l 1 a 0 K) as Q. exact Q. }
 rewrite Split in Eq. cbn [chks resS26 chk6] in Eq,Res.
 destruct (direct_place ka K _ _ _ _ _ _ _ _ l _ _ X0 top r0 _ g Res H L D U Y)
    as (X & J & LL & Run).
 rewrite Eq. eexists. split;[exact Run|].
 exists X,g. exact (conj J (conj LL (conj G eq_refl))).
Qed.
End EndPair.
End lin3e452_place.

Module lin3e453_join.
Import lin3e83_law Znumtheory Zpow_facts lin3e92_inv lin3r_rules lin3e36_res lin3e96_ind lin3e137_end lin3e94_trunc lin3e452_place lin3e453_pinch
 lin3e453_spec lin3e451_pairs.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition TailZero m Fb a t Gx R dst :=
 let ka:=S m+2 in let i:=i0K ka+(a-2) in
 exists g,(3*Z.of_nat g=14-tokJ ka (i+2) 2)%Z /\
 dst=empty_pinch m Fb (last_side ka g (remaining_side ka i t Gx R)).
Theorem one_to_pinch m Fb a t Gx R c :
 a=nnL m-1 ->
 OneLeft (S m+2) a t Gx R (Lres m Fb) c ->
 exists dst, c -[tm]->+ dst /\ TailZero m Fb a t Gx R dst.
Proof.
 intros E (X & g & H & EL & D & ->).
 rewrite E in EL.
 eexists. split;[exact (proj2 (pinch_one m Fb X g _ H EL))|].
 exists g. exact (conj D eq_refl).
Qed.
Theorem zero_to_pinch m Fb a t Gx R c :
 let ka:=S m+2 in let i:=i0K ka+(a-2) in
 4<=a -> a+1=nnL m -> expOK i 2 -> (tokJ ka (i+2) 2<=14)%Z ->
 TrS ka a t Gx [] R (residual ka a 2 (Lres m Fb)) c ->
 exists dst, c -[tm]->+ dst /\ TailZero m Fb a t Gx R dst.
Proof.
 intros ka i A B E T S.
 destruct (zero_pair ka ltac:(unfold ka;lia) (nnL m) a t Gx R (Lres m Fb) c
   (proj1 (fitsL m)) A ltac:(lia) E T S) as (mid & P & End).
 destruct (one_to_pinch m Fb a t Gx R mid ltac:(lia) End) as (dst & J & Out).
 exists dst. exact (conj (progress_trans _ _ _ _ P J) Out).
Qed.
Local Opaque nnL.
End lin3e453_join.

Module lin3e455_front.
Import lin3r_round lin3k_phi lin3e51_sweepv lin3e84_seq lin3e36_res lin3d24_leftend lin3c3_marker lin3e25_body lin3e112_join lin3e140_dth lin3e140_gap
 lin3e196_root lin3e196_contact lin3d25_train lin3e196_train lin3e453_pinch lin3e453_spec lin3e453_join lin3e452_place lin3e93_sweep.
Local Open Scope Z_scope.
Definition behind_gap m b r :=
 [S0]^^(6*Lp (qS m-1)) *> trainR (lin3e51_wake.dts (qS m-1))
  (lin3e50_btrain.Db *> [S0]^^(Z.to_nat (gd2L m b)) *> r).
Lemma split_zero m b r :
 mk6 *> behind_gap m b r=objsV [dead m b] r.
Proof.
 unfold behind_gap,dead,objsV. cbv zeta. rewrite dts_dtsN,Z_N_nat.
 replace (qS m-1)%nat with (S (shortP m)) by (unfold qS,shortP;lia). reflexivity.
Qed.
Theorem sweep_at m b r s : Nat.odd m=true ->
 ChildAt m b (behind_gap m b r) s -> Swept m b r s.
Proof.
 intros H HC.
  destruct (child_rep m b _ _ H HC) as (W & nf & gf & HR & HG & EC & R).
  pose proof (entry_total _ _ _ _ _ HR HG EC) as EN.
  destruct (train_even m b H W gf HR (ls 0inf (map N.to_nat (pinchK m) ++ KA)) nf
    r) as (V & G & k & HV & T & EQ).
  exists V,G,k. split; [exact HV|]. split.
  - rewrite EQ, Nat2Z.inj_add, EN. reflexivity.
  - rewrite split_zero in R. exact (progress_evstep_trans _ _ _ _ R T).
Qed.
Theorem sweep_first m b r : Nat.odd m=true -> Fin r ->
 Swept m b r (empty_pinch m b r).
Proof.
 intros H F.
 assert (P:Fin (behind_gap m b r)).
 { unfold behind_gap. apply Fin_pow,Fin_trainR,Fin_app,Fin_pow. exact F. }
 pose proof (pinch_child m b _ H P) as HC.
 exact (sweep_at m b r _ H HC).
Qed.
Theorem sweep_zero m b a t Gx R s : Nat.odd m=true ->
 TailZero m b a t Gx R s ->
 let ka:=(S m+2)%nat in let i:=(i0K ka+(a-2))%nat in
 exists g, 3*Z.of_nat g=14-lin3e83_law.tokJ ka (i+2) 2 /\
 Swept m b (last_side ka g (remaining_side ka i t Gx R)) s.
Proof.
 intros H (g & E & ->) ka i.
 exists g. split;[exact E|]. apply sweep_first;[exact H|].
 unfold last_side,remaining_side.
 apply Fin_app,Fin_pow,Fin_trainR,Fin_app,Fin_pow,Fin_app,Fin_pow,Fin_trailR,Fin_app,Fin_pow,Fin_den.
Qed.
End lin3e455_front.

Module lin3e451_guard.
Import lin3e83_law lin3e92_crossz lin3e134_tok.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma no_first ka i :
 (3<=ka)%nat -> 0<=expZ i 2 ->
 4*2^pK ka<=15*Yq ka i 2 ->
 forall j, (2<=j)%nat -> 0<=expZ i j ->
 tokJ ka i j<=14 /\ ~capK ka<=tokJ ka i j.
Proof.
 intros K E H j J.
 induction J as [|j J IH];intro X.
 - rewrite (full_Y ka K i 2 (le_n _) E),(cross_Y ka K i 2 (le_n _) E). lia.
 - pose proof (Yq_j1 ka K i j J X) as D.
   pose proof (IH ltac:(unfold expZ in *;lia)) as [B _].
   rewrite (full_Y ka K i j J ltac:(unfold expZ in *;lia)) in B.
   rewrite (full_Y ka K i (S j) ltac:(lia) X),(cross_Y ka K i (S j) ltac:(lia) X). lia.
Qed.
End lin3e451_guard.

Module lin3e477_pair.
Import lin3e83_law lin3e134_tok lin3e451_guard lin3e477_index lin3e92_crossz.
Local Open Scope Z_scope.
Lemma last_prices m irr :
 let ka:=(m+3)%nat in let i:=last_index m irr in
 (if Nat.even m then 5*Yq ka i 2<2^pK ka else 4*2^pK ka<=15*Yq ka i 2) /\
 4*2^pK ka<=15*Yq ka i 3.
Proof.
 intros ka i. pose proof (last_exp m irr) as E. fold i in E.
 pose proof (final_scale m irr) as F. cbv zeta in F. fold ka i in F.
 assert (K:(3<=ka)%nat) by (unfold ka;lia).
 assert (X:0<=expZ i (S 2)) by (unfold expZ in *;lia).
 pose proof (Yq_j1 ka K i 2 (le_n _) X) as J.
 assert (B:64<=uK ka) by (change (4^3<=4^Z.of_nat ka);apply Z.pow_le_mono_r;lia).
 assert (P:0<2^expZ i 2) by (apply Z.pow_pos_nonneg;lia).
 pose proof (Z.mul_le_mono_nonneg_l _ _ _ (Z.lt_le_incl _ _ P) B) as D.
 assert (Y:Yq ka i 2=2^expZ i 2*(87*1479)+2^expZ i 2*uK ka*(30*1479)).
 { unfold Yq. rewrite p2_pow.
   change (1479*cqK ka*1*2^expZ i 2=2^expZ i 2*(87*1479)+2^expZ i 2*uK ka*(30*1479)). unfold cqK. ring. }
 rewrite Z.mul_assoc in F. destruct (Nat.even m);split;lia.
Qed.
Lemma beyond_first ka i :
 (3<=ka)%nat -> 4*2^pK ka<=15*Yq ka i 3 ->
 forall j, (3<=j)%nat -> 0<=expZ i j ->
 tokJ ka i j<=14 /\ ~capK ka<=tokJ ka i j.
Proof.
 intros K H j J.
 induction J as [|j J IH];intro X.
 - rewrite (full_Y ka K i 3 ltac:(lia) X),(cross_Y ka K i 3 ltac:(lia) X). lia.
 - pose proof (Yq_j1 ka K i j ltac:(lia) X) as D.
   pose proof (IH ltac:(unfold expZ in *;lia)) as [B _].
   rewrite (full_Y ka K i j ltac:(lia) ltac:(unfold expZ in *;lia)) in B.
   rewrite (full_Y ka K i (S j) ltac:(lia) X),(cross_Y ka K i (S j) ltac:(lia) X). lia.
Qed.
Theorem last_pair_split m irr :
 let ka:=(m+3)%nat in let i:=last_index m irr in
 (if Nat.even m then capK ka<=tokJ ka i 2 else tokJ ka i 2<=14) /\
 forall j, (2<=j)%nat -> 0<=expZ i j ->
 (capK ka<=tokJ ka i j <-> Nat.even m=true /\ j=2%nat).
Proof.
 intros ka i. assert (K:(3<=ka)%nat) by (unfold ka;lia).
 destruct (last_prices m irr) as [H B]. fold ka i in H,B.
 assert (E:0<=expZ i 2) by (unfold i;pose proof (last_exp m irr);lia).
 destruct (Nat.even m).
 - split;[apply (proj2 (cross_Y ka K i 2 (le_n _) E));exact H|].
   intros j J X. destruct (Nat.eq_dec j 2) as [->|N].
   + rewrite (cross_Y ka K i 2 (le_n _) E). tauto.
   + pose proof (proj2 (beyond_first ka i K B j ltac:(lia) X)). tauto.
 - split;[exact (proj1 (no_first ka i K E H 2 (le_n _) E))|].
   intros j J X. pose proof (proj2 (no_first ka i K E H j J X)). intuition discriminate.
Qed.
End lin3e477_pair.

Module lin3e122_lev.
Import Znumtheory Zpow_facts lin3e98_inst lin3e109_num lin3k_phi lin3e16_child lin3e23_seq lin3e65_const lin3e69_lci lin3e35_kap lin3e56_memo
 lin3e63_step lin3e67_step lin3e36_res lin3e71_step lin3e51_wakef lin3e106_kc lin3e106_ev lin3e76_num lin3e70_step lin3e101_hand lin3e109_cst
 lin3e112_eb lin3e122_dig.
Local Open Scope Z_scope.
Module QP := lin3e109_poly.
Module QT := lin3e122_poly.
Section E.
Variables (m0 : nat) (l : Lv) (Fb : N).
Hypothesis Hm : (2 <= m0)%nat.
Hypothesis He : Nat.even m0 = true.
Hypothesis HR : RealL m0 l.
Hypothesis HF : FbReal m0 l Fb.
Theorem land_even :
  let ka := (m0 + 2)%nat in let p := lp l in let P0 := P0K ka in let nn := (lin3e63_step.kOf l - i0K ka)%nat in
  let V := VE m0 l Fb in let q := (4 * p + 11)%nat in let b := Z.of_N (bneed P0) in
  let g := gOf ka nn in let I := V - (g - b) in let D := 4 * 4 ^ Z.of_nat q in
  let Lam := LamE m0 l (Z.to_nat g) I in
  let a := aL m0 in let Fi := 16 ^ Z.of_nat (lin3e63_step.kOf l - 2) in let X := (3 * a + 1) * Fi in
  let T := Lam - D - 3 * Z.of_nat q - 3 in
  225 * T = QT.T225 X Fi a /\ TL q true Lam = T /\ 26 * D <= 100 * T /\ 100 * T <= 31 * D /\ T mod 4 = 0 /\
  Z.divide (4 ^ Z.of_nat (m0 + 6)) (15 * (T / 4) + 940 * 4 ^ Z.of_nat (S m0) + 74) /\
  DigOK q (T / 4) /\ LandDig q true Lam /\ LandOK q Lam.
Proof using Hm He HR HF.
  intros ka p P0 nn V q b g I D Lam a Fi X T.
  destruct (eb_arith m0 l Fb Hm He HR HF) as (_ & _ & _ & _ & _ & Hg0 & _ & _). fold ka nn g in Hg0.
  destruct (re_basic m0 l Hm He HR) as (Pa & A5 & Kp & EP & F1 & XF & XA & I1 & I2 & _ & FT & K100 & EP0 & EA4).
  pose proof (re_g m0 l Hm He HR) as Eg. fold ka nn g in Eg.
  destruct (re_GK m0 l Hm He HR) as [_ Gb]. fold ka in Gb.
  pose proof (re_V m0 l Hm He HR Fb HF) as EV. fold V in EV.
  pose proof (re_b m0 l Hm He HR) as Eb. fold ka P0 b in Eb.
  pose proof HR as (_ & HN & HL & _).
  pose proof (lin3e106_ev.tA_even m0 l Hm He HR Fb HF) as TE.
  destruct (lin3e76_num.atoms m0 l Hm He HN HL) as (A1 & _ & A3 & _ & _ & A6 & _).
  pose proof (lin3e76_num.EV1_15 m0 l Hm He HN HL) as E1. pose proof (lin3e76_num.EV2_15 m0 l Hm He HN HL) as E2.
  fold a Fi X in Pa, A5, EP, F1, XF, XA, Eg, Gb, EV, Eb, EA4, TE, A6, E1, E2. fold p in Pa, Kp, EP, TE, A1, A3, A6, E1, E2.
  assert (Ha : 0 <= a) by (clear - A5; lia).
  assert (Eq : Z.of_nat q = 184 * a + 59) by (unfold q; clear - Pa; lia).
  assert (EaS : aL (S m0) = 4 * a + 1) by (unfold a, aL; cbn [Lp]; clear; lia).
  assert (EFk : 16 ^ Z.of_nat (lin3e63_step.kOf l - 1) = 16 * Fi).
  { unfold Fi. replace (Z.of_nat (lin3e63_step.kOf l - 1)) with (Z.succ (Z.of_nat (lin3e63_step.kOf l - 2))) by (clear - K100; lia). rewrite Z.pow_succ_r by (clear; lia). reflexivity. }
  rewrite EFk in A6, E1, E2.
  assert (Eu : 4 ^ Z.of_nat (p - 1) = QT.ue X) by (unfold QT.ue; clear - A1 EP; lia).
  rewrite Eu in A3, A6, E1, E2.
  assert (ED : D = QT.De X).
  { unfold D, q. rewrite lin3e109_alt.pow_q. unfold QT.De, QT.Pe. rewrite EP. reflexivity. }
  assert (EF : FF (2 * p + 4) = QT.Fe X).
  { rewrite FF_P4. unfold QT.Fe, QT.Pe. rewrite EP. reflexivity. }
  rewrite EF in TE.
  assert (Ep : Z.of_nat p = QT.pe a) by (unfold QT.pe; clear - Pa; lia).
  assert (Ez : 15 * zA p (lc l) (lgA l) (lgB l) (lin3e63_step.kOf l) = QT.z15 X Fi a) by (unfold QT.z15, QT.Fke; clear - A6; lia).
  assert (ELm : 3 * LN_ (p - 1) = QT.Lm3 X) by (unfold QT.Lm3; clear - A3; lia).
  set (z := zA p (lc l) (lgA l) (lgB l) (lin3e63_step.kOf l)) in *. set (Lm := LN_ (p - 1)) in *.
  match type of E1 with 15 * ?e = _ => set (ev1 := e) in * end.
  match type of E2 with 15 * ?e = _ => set (ev2 := e) in * end.
  assert (EE1 : 15 * ev1 = QT.EV1f X Fi a) by (unfold QT.EV1f, QT.Fke; clear - E1; lia).
  assert (EE2 : 15 * ev2 = QT.EV2f X Fi a) by (unfold QT.EV2f, QT.Fke; clear - E2; lia).
  set (tA := tAzE l) in *.
  assert (ET : 225 * tA = QT.tA225 X Fi a).
  { unfold QT.tA225. rewrite <- Ez, <- ELm, <- EE2, <- Ep.
    replace (225 * tA) with (15 * (15 * tA)) by ring. rewrite TE. replace (Z.of_nat (2 * p + 4)) with (2 * Z.of_nat p + 4) by (clear; lia). ring. }
  assert (EC : 15 * ClE m0 l = QT.Cl15 X Fi a).
  { unfold ClE, KspE, QT.Cl15. fold a p z Lm ev1. rewrite <- Ez, <- ELm, <- EE1, <- Ep, <- Gb. fold ka. ring. }
  assert (EI : 75 * I = QP.I75 16384 X Fi a false) by (unfold QP.I75, I; clear - EV Eg Eb; lia).
  assert (EL : Lam = tA + 53 + 178 * (4 * a + 1) - (ClE m0 l + g + 4 * I) - 1).
  { unfold Lam, LamE, ZcE, eAz. rewrite EaS, Z2Nat.id by exact Hg0. clear; lia. }
  assert (E225 : 225 * T = QT.T225 X Fi a).
  { unfold T. rewrite EL. exact (QT.T225_lin X Fi a tA (ClE m0 l) g I D (Z.of_nat q) ET EC Eg EI ED Eq). }
  assert (HFi : (4 ^ Z.of_nat (m0 + 7) | Fi)).
  { unfold Fi. assert (H4 : 16 ^ Z.of_nat (lin3e63_step.kOf l - 2) = 4 ^ Z.of_nat (2 * (lin3e63_step.kOf l - 2))).
    { rewrite Nat2Z.inj_mul, Z.pow_mul_r by (clear; lia). reflexivity. }
    rewrite H4. apply QT.pdiv.
    pose proof (pow4_lin (S m0)) as PL. clear - PL EA4 Kp Pa. lia. }
  assert (ETL : TL q true Lam = T).
  { unfold TL. rewrite Kc_hb, lin3e69_lci.cO0_k. unfold lin3e69_lci.k1.
    assert (Eqn : q = (2 * P0K ka + 5)%nat) by (unfold ka; rewrite EP0; unfold q; clear; lia).
    assert (Ek : lin3e35_kap.kapG 1 q = (N.of_nat q - 1)%N) by (rewrite Eqn; exact (lin3e106_kc.kap1_q ka ltac:(unfold ka; clear - Hm; lia))).
    rewrite Ek.
    unfold T, D. rewrite q4S. assert (Hq1 : (1 <= q)%nat) by (unfold q; clear; lia). clear - Hq1. lia. }
  destruct (QT.T225_rng X Fi a F1 XF Ha XA) as (R0 & R1 & R2 & R3). rewrite <- E225 in R0, R1, R2, R3.
  assert (R2' : 26 * D <= 100 * T) by (clear - R2 ED; lia). assert (R3' : 100 * T <= 31 * D) by (clear - R3 ED; lia).
  pose proof (QT.T225_low (4 ^ Z.of_nat (m0 + 7)) Fi a HFi) as HLow. fold X in HLow. rewrite <- E225 in HLow.
  assert (E47 : 4 ^ Z.of_nat (m0 + 7) = 4 * 4 ^ Z.of_nat (m0 + 6)).
  { replace (Z.of_nat (m0 + 7)) with (Z.succ (Z.of_nat (m0 + 6))) by (clear; lia). rewrite Z.pow_succ_r by (clear; lia). reflexivity. }
  assert (HM4 : T mod 4 = 0).
  { destruct HLow as [c Ec]. rewrite E47 in Ec. set (y := 4 ^ Z.of_nat (m0 + 6)) in Ec. clear - Ec.
    assert (E : T = 4 * (c * y - 56 * T - 42300 * a - 15210)) by lia. rewrite E, Z.mul_comm, Z.mod_mul; lia. }
  assert (ETN : T = 4 * (T / 4)).
  { pose proof (Z.div_mod T 4 ltac:(clear; lia)) as DM. clear - DM HM4. lia. }
  set (Nn := T / 4) in *.
  assert (HNd : (4 ^ Z.of_nat (m0 + 7) | 225 * (4 * Nn) + 169200 * a + 60840)) by (rewrite <- ETN; exact HLow).
  assert (HDig : DigOK q Nn).
  { apply (DigOK_cut q (m0 + 6) Nn).
    - intros j r _ Hj Hr. exact (QT.low_ok m0 a Nn Hm EA4 HNd j r Hj Hr).
    - intros r Hr. rewrite Eq in Hr. exact (QT.high_ok m0 a Nn Hm EA4 HNd r Hr). }
  assert (HLD : LandDig q true Lam).
  { unfold LandDig. rewrite ETL, q4S. fold D. fold Nn. split; [clear - R0 R1 ED; lia|]. split; [exact HM4|exact HDig]. }
  split; [exact E225|]. split; [exact ETL|]. split; [exact R2'|]. split; [exact R3'|]. split; [exact HM4|].
  split; [exact (QT.N15 m0 a Nn Hm EA4 HNd)|]. split; [exact HDig|]. split; [exact HLD|].
  exact (proj1 (LandOK_dig q Lam true ltac:(unfold q; clear; lia) HLD)).
Qed.
End E.
End lin3e122_lev.

Module lin3e122_seq.
Import Znumtheory Zpow_facts lin3e106_link lin3e72_ind lin3e84_seq lin3e72_join lin3e96_ind lin3e101_hand lin3e112_cls lin3e122_dig lin3e122_lev.
Local Open Scope Z_scope.
Theorem eb4_seq m Fb1 : Nat.even m = false ->
  let q := qE m in let D := 4 * 4 ^ Z.of_nat q in let T := LamL m Fb1 - D - 3 * Z.of_nat q - 3 in
  LandOK q (LamL m Fb1) /\ LandDig q true (LamL m Fb1) /\ TL q true (LamL m Fb1) = T /\
  26 * D <= 100 * T /\ 100 * T <= 31 * D /\ T mod 4 = 0 /\
  Z.divide (4 ^ Z.of_nat (S m + 6)) (15 * (T / 4) + 940 * 4 ^ Z.of_nat (S (S m)) + 74) /\ DigOK q (T / 4).
Proof.
  intro Em. destruct (even_S m Em) as [He Hm].
  pose proof (land_even (S m) (seqL m) (FbStop m Fb1) Hm He (memo_seq_closed m) (FbStop_real m Fb1 Em)) as H.
  cbv zeta in H. destruct H as (_ & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
  cbv zeta. split; [exact H9|]. split; [exact H8|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|].
  split; [exact H5|]. split; [exact H6|exact H7].
Qed.
Corollary eb4 m Fb1 : Nat.even m = false -> LandOK (qE m) (LamL m Fb1).
Proof. intro Em. exact (proj1 (eb4_seq m Fb1 Em)). Qed.
End lin3e122_seq.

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

Module lin3f07_class.
Import Znumtheory Zpow_facts lin3r_rules lin3r_round lin3k_phi lin3d25_train lin3d38_level0 lin3e17_val lin3e25_body lin3e72_ind lin3c3_marker
 lin3e84_seq lin3e96_ind lin3b1_jump lin3e91_chain lin3e107_cfold lin3e112_cls lin3e112_join lin3e91_irr lin3e121_irr lin3e121_ind lin3e51_blife
 lin3e60_c0 lin3e23_body lin3e51_wakef lin3f07_parent lin3e93_sweep.
Local Open Scope nat_scope.
Definition tailX (q g:nat) (rr:side) : side :=
 retS (lin3e51_blife.dstk (q-1)) (rs [T0] ([S1] *> [S0]^^g *> rr)).
Lemma tailX_train q g rr : 1<=q ->
 mk6 *> [S0]^^0 *> tailX q g rr=
 trainR (map N.to_nat (lin3e17_val.dtsN q)) (lin3e50_btrain.Db *> [S0]^^g *> rr).
Proof.
 intro Hq. unfold tailX. rewrite lin3e60_c0.dts_dtsN. replace q with (S (q-1)) at 2 by lia.
 exact (lin3e60_c0.tail_train (q-1) _).
Qed.
Lemma Fin_tailX q g rr : lin3e25_body.Fin rr -> lin3e25_body.Fin (tailX q g rr).
Proof.
 intro F. apply lin3e53_link.Fin_retS. rewrite rs_flat. apply lin3e25_body.Fin_app.
 apply (lin3e25_body.Fin_app [S1]). apply lin3e25_body.Fin_pow. exact F.
Qed.
Theorem pinch_irr_tail n a q g rr :
 IrrL n a (FarE 1 q g) -> lin3e25_body.Fin rr ->
 exists gd:nat,Z.of_nat gd=gDeath (S (S n)) (seqL (S n)) (Fb0of n a) (dtsN q) /\
 lin3d38_level0.Barr0 (retS (map N.to_nat (pinchK n))
   ([S0]^^(N.to_nat a) *> mk6 *> [S0]^^0 *> tailX q g rr)) -[tm]->+
 DthAt (S n) (Z.to_N (Fb1I (S (S n)) (seqL (S n)) (Fb0of n a) (dtsN q))) true gd
   (lin3e51_wakef.fzB (PbS n q) ([S1] *> [S0]^^(N.to_nat (Z.to_N (Z.of_nat g-costS n a q))) *> rr)).
Proof.
 intros HI HF. destruct HI as (Hc & Hq4 & Hsz & HF4 & Hmod & Hcost).
 pose proof (pinch_seq n a 0 (tailX q g rr) Hc (Fin_tailX q g rr HF)) as R0.
 rewrite (tailX_train q g rr ltac:(lia)) in R0 at 2.
 assert (Hcost':(costS n a q<=Z.of_N (N.of_nat g))%Z) by (rewrite nat_N_Z;exact Hcost).
 assert (Eg':Z.to_nat (Z.of_N (N.of_nat g)-costS n a q)=N.to_nat (Z.to_N (Z.of_nat g-costS n a q)))
   by (rewrite nat_N_Z;lia).
 destruct (Nat.even n) eqn:En.
 - assert (Ho:Nat.odd (S n)=true) by (rewrite Nat.odd_succ;exact En).
   destruct (irrL_seq_even (S n) (Fb0of n a) q (N.of_nat g) _ Ho HF4 Hmod Hq4 Hsz Hcost' HF) as (gd & Eg & R).
   rewrite Nat2N.id,Eg' in R. unfold Fb0of in R. pose proof (progress_trans _ _ _ _ R0 R) as RR.
   exists gd. split;[exact Eg|].
   rewrite (DthAt_Ei (S n) _ gd _ (evS_f n En)). unfold DthE,Fb0of. exact RR.
 - assert (He:Nat.even (S n)=true) by exact (evS_t n En).
   destruct (irrL_seq_odd (S n) (Fb0of n a) q (N.of_nat g) _ He HF4 Hmod Hq4 Hsz Hcost' HF) as (gd & Eg & R).
   rewrite Nat2N.id,Eg' in R. unfold Fb0of in R. pose proof (progress_trans _ _ _ _ R0 R) as RR.
   exists gd. split;[exact Eg|].
   rewrite (DthAt_Oi (S n) _ gd _ He). unfold DthO,Fb0of. exact RR.
Qed.
Definition ggR m Fb (len:nat) (st:sst) : Z :=
 (Z.of_nat (2+clS (scE m Fb) (WcE m)+GE m Fb+len)+endGap st-3+kEB m Fb
  -21-8*Z.of_nat (Lp (qE m))-4*Z.of_nat (qE m))%Z.
End lin3f07_class.

Module lin3i05_law.
Import lin3e221_loop lin3e137_cnt lin3e705_end lin3f02_child.
Local Open Scope nat_scope.
Lemma two_left n : level n mod 4=2 -> Nat.even (S n)=false /\ leftCount (S n)=2.
Proof.
 intro H0. assert (H:(n+4) mod 4=2) by (replace (n+4) with (level n) by (unfold level;lia);exact H0).
 pose proof (Nat.div_mod_eq (n+4) 4) as D. rewrite H in D.
 set (d:=(n+4)/4) in *.
 assert (M:S n mod 4=3).
 { symmetry. apply (Nat.mod_unique _ 4 (d-1) 3);lia. }
 assert (Z:Nat.odd (S n)=true) by (apply Nat.odd_spec;exists (2*(d-1)+1);lia).
 split;[unfold Nat.odd in Z;destruct (Nat.even (S n));[discriminate|reflexivity]|].
 pose proof (left_one (S n)) as L. unfold leftCount in *.
 destruct (Nat.even (cntA (S n) false));[reflexivity|].
 destruct (proj1 L eq_refl) as [A|A];rewrite M in A;discriminate.
Qed.
End lin3i05_law.

Module lin3f10_mark.
Import lin3e35_kap lin3e83_law lin3e92_crossz lin3e92_inv lin3e134_tok lin3e36_res lin3e96_ind lin3e137_cnt lin3e478_seed lin3e705_end lin3e706_shape
 lin3e707_lead lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma last_index_odd m :
 let k:=S m+2 in let i:=i0K k+(nnL m-2) in
 Nat.even m=false -> leftCount m=1 ->
 expOK i 3 /\ (capK k<=tokJ k i 3)%Z /\
 (4*Z.of_nat i=pK k-2*Z.of_nat k-15)%Z.
Proof.
 intros k i E L. pose proof (final_exp m) as D. cbv zeta in D.
 unfold endIndex,tailSeed in D. rewrite E,L in D.
 replace (nnL m+1-1) with (nnL m) in D by lia.
 change (expOK i 3) in D. split;[assumption|].
 destruct (seed_cases m) as (_ & T).
 unfold tailSeed in T. rewrite E,L in T.
 pose proof (stack_eq m). fold k in H.
 assert (N:2<=nnL m).
 { unfold nnL. pose proof (kL_ge m). pose proof (Nat.Div0.mul_div_le (S m+2) 2).
   unfold kL,i0K in *. rewrite E. lia. }
 pose proof (align_last m i 0 ltac:(unfold i;lia)) as Z. cbv zeta in Z.
 replace (m+3) with k in T,Z by (unfold k;lia).
 split.
 - exact (price_fit k i 1 (start_at k (tailOffset m)) ltac:(unfold k;lia) ltac:(lia) D T).
 - unfold start_at,tailOffset in Z. rewrite E,L in Z. lia.
Qed.
(* The first child already has U = 256. The rounded upper bound 45815000
   on 1510059*(30+87/U) still gives 45815000*1921 <= 164*536870912. *)
Local Open Scope Z_scope.
Lemma floor_arith w U Y B X :
 0<w -> 256<=U -> 0<=Y -> Y*(U*536870912)=1510059*(87+30*U)*w ->
 0<=B<=1921*(w*w*w) -> X=16*(w*w*w*w) -> 4*(Y*B)<=41*X.
Proof.
 intros W HU HY E HB ->.
 assert (A:Y*536870912<=45815000*w).
 { apply (Z.mul_le_mono_pos_r _ _ U);[lia|]. (clear - E HU W; nia). }
 assert (C:Y*B<=Y*(1921*(w*w*w))) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (0<w*w*w) by nia.
 assert (D:Y*536870912*(w*w*w)<=45815000*w*(w*w*w)) by (apply Z.mul_le_mono_nonneg_r;lia).
 nia.
Qed.
Theorem mark_floor m :
 let k:=(S m+2)%nat in let i:=(i0K k+(nnL m-2))%nat in
 Nat.even m=false -> leftCount m=1%nat ->
 87*p4 (PK k)<=4*tokJ k i 3.
Proof.
 intros k i E L. assert (M:(1<=m)%nat) by (clear -E;destruct m;[discriminate E|lia]). destruct (last_index_odd m E L) as (X & _ & I). fold k i in X,I.
 pose proof (p_big k ltac:(unfold k;lia)) as PB.
 unfold tokJ. cbv zeta. unfold Bq,Yq. cbv zeta. rewrite !p2_pow.
 set (p:=pK k) in *.
 change (Z.of_nat (3-2)) with 1.
 replace (4*Z.of_nat i-6-8*1) with (p-2*Z.of_nat k-29) by lia.
 assert (K0:0<=p-2*Z.of_nat k-29) by (unfold expOK in X;lia).
 set (w:=2^p). assert (W:2^211<=w) by (apply Z.pow_le_mono_r;unfold p,pK in *;lia).
 assert (W0:0<w) by (unfold w;apply Z.pow_pos_nonneg;lia).
 set (U:=lin3e83_law.uK k). assert (HU:256<=U).
 { unfold U,lin3e83_law.uK. change 256 with (4^4). apply Z.pow_le_mono_r;unfold k;lia. }
 set (Y:=1479*cqK k*1021^1*2^(p-2*Z.of_nat k-29)).
 assert (EY:Y*(U*536870912)=1510059*(87+30*U)*w).
 { unfold Y,cqK. fold U. unfold w.
   replace p with ((p-2*Z.of_nat k-29)+(2*Z.of_nat k+29)) at 2 by (clear - k p; lia).
   rewrite (Z.pow_add_r 2 (p-2*Z.of_nat k-29)) by lia.
   rewrite (Z.pow_add_r 2 (2*Z.of_nat k)) by lia.
   rewrite Z.pow_mul_r by lia. change (2^2) with 4. fold (lin3e83_law.uK k). fold U.
   change (2^29) with 536870912. ring. }
 assert (Y0:0<=Y) by (unfold Y,cqK;fold U;apply Z.mul_nonneg_nonneg;[(clear - HU PB U W p w;lia)|apply Z.pow_nonneg;(clear;lia)]).
 replace (3*p+7) with (p+p+p+7) by lia. replace (2*p+5) with (p+p+5) by lia.
 replace (4*p+9) with (p+p+p+p+9) by lia.
 rewrite !Z.pow_add_r by (first [clear - PB p; lia | clear; lia | lia]). fold w.
 assert (EX:p4 (PK k)=16*(w*w*w*w)).
 { rewrite p4_eq. unfold PK. replace (Z.of_nat (2*P0K k+2)) with (p+p+2) by (unfold p,pK;lia).
   change 4 with (2^2) at 1. rewrite <-Z.pow_mul_r by lia.
   replace (2*(p+p+2)) with (p+p+p+p+4) by lia. rewrite !Z.pow_add_r by (clear - PB p;lia). fold w. lia. }
 set (B:=15*(w*w*w*2^7)+3*(w*w*2^5)-w*2^2).
 assert (HB:0<=B<=1921*(w*w*w)) by (unfold B;change  (2^7) with 128;change (2^5) with 32;change (2^2) with 4;
   assert (V:4096<=w) by (apply Z.le_trans with (2:=W);vm_compute;discriminate);clear - V;
   assert (V2:0<=w*w) by apply Z.square_nonneg;
   assert (V3:96*(w*w)<=w*(w*w)) by (apply Z.mul_le_mono_nonneg_r;lia);
   assert (V1:w*1<=w*w) by (apply Z.mul_le_mono_nonneg_l;lia);lia).
 pose proof (floor_arith w U Y B _ W0 HU Y0 EY HB EX) as F.
 assert (Q:0<=(320*U+103+Y)/5) by (apply Z.div_pos;(clear - HU PB U W Y Y0 k p w;lia)).
 change (2^9) with 512. change (2^3) with 8. rewrite EX. rewrite EX in F. revert F Q W0. generalize ((320*U+103+Y)/5). generalize (Y*B). generalize (w*w*w*w). generalize w. clear. intros;lia.
Qed.
End lin3f10_mark.

Module lin3f10_entry.
Import lin3e105_skel lin3e111_int lin3e111_marg lin3e123_tg lin3e0_fastphi lin3e35_kap lin3e35_hcr lin3e37_lean lin3e83_law lin3e92_crossz
 lin3e707_token lin3e714_reserve lin3e36_res lin3e96_ind lin3e705_end lin3e56_memo lin3e72_join lin3e111_conv lin3e109_num lin3e112_join lin3e123_ea
 lin3e84_seq lin3e72_ind lin3f10_mark lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma room_arith r c z x a U :
 0<U -> 1<=r -> 0<=x -> 0<=z -> 1024*x<=z -> c*z<=U*a -> 32*U+r*U<=32*r*c ->
 z<=r*(a-32*x).
Proof.
 intros HU R X Z0 S A C.
 apply (Z.mul_le_mono_pos_l _ _ (32*U));[lia|]. nia.
Qed.
Theorem margin_fitsA r P k q b s ca cb :
 1<=r<536870912 -> 256*p4 P<=p4 q ->
 32*UU+r*UU<=32*r*ca -> 32*UU+r*UU<=32*r*cb ->
 fitsA s ((k,1%nat,q,b),ca,cb) -> margin r (p4 P) k 1 q b s.
Proof.
 intros (R & U) S CA CB F. apply lin3xs6_rel.marginF_low;[lia|]. destruct s as [[[j Hd] p] Iv].
 destruct F as (F & K & hd & a & c & -> & H1 & (L1 & L2) & A & C).
 pose proof F as (-> & _ & -> & _).
 split;[exact F|]. exists (Z.min a c). split.
 - cbn [Mg]. split;[exact H1|]. lia.
 - cbn [zl]. unfold keep. replace (isV k) with false by (destruct k;[reflexivity|reflexivity|contradiction]).
   pose proof UU_pos as UP. pose proof (lin3e111_conv.p4_pos P) as P0.
   destruct (Z.min_spec a c) as [[_ ->]|[_ ->]].
   + apply (room_arith r ca _ _ a UU);try lia;assumption.
   + apply (room_arith r cb _ _ c UU);try lia;assumption.
Qed.
Theorem front_fitsA X k q bp s g1 g2 :
 fitsA s ((k,1%nat,q,bp),3*2^30,2^20) -> (64<=q)%nat -> p4 q=16*X -> 2^40<=X ->
 rN g1=1%nat -> rN g2=2%nat -> 87*X-8<=4*Z.of_N g1 -> Z.of_N g1<=64*X ->
 Z.of_N g2=8*X-2 ->
 exists d,vtrain s [g1;g2]=Some d /\
  fitsA d ((k,1%nat,S (S q),2%nat),2^31-2^25,399507454).
Proof.
 intros F Q E XL R1 R2 L1 U1 E2.
 pose proof (BQ_UU q Q) as B0. pose proof (BQ_UU (S q) ltac:(lia)) as B1.
 rewrite p4S',E in B1. rewrite E in B0. unfold UU in *.
 change (2^32) with 4294967296 in *. change (2^40) with 1099511627776 in XL.
 assert (M:Amks ((k,1%nat,q,bp),3*2^30,2^20)
   [(1%nat,Z.of_N g1,Z.of_N g1);(2%nat,Z.of_N g2,Z.of_N g2)]
   ((k,1%nat,S (S q),2%nat),2^31-2^25,399507454)).
 { apply (Am_cons _ _ ((k,1%nat,S q,1%nat),2^31,2^20+87*2^22-1)).
   - unfold Amk. rewrite p4S',E. unfold UU.
     change (2^32) with 4294967296. change (2^31) with 2147483648. change (2^30) with 1073741824.
     change (2^20) with 1048576. change (2^22) with 4194304.
     repeat split;try lia.
   - apply (Am_cons _ _ ((k,1%nat,S (S q),2%nat),2^31-2^25,399507454));[|apply Am_nil].
     unfold Amk. rewrite !p4S',E. unfold UU.
     change (2^32) with 4294967296. change (2^31) with 2147483648. change (2^25) with 33554432.
     change (2^20) with 1048576. change (2^22) with 4194304.
     repeat split;try lia. }
 destruct (Amks_ok _ _ _ M [g1;g2] s) as (d & V & D).
 - constructor;[split;[exact R1|lia]|]. constructor;[split;[exact R2|lia]|constructor].
 - exact F.
 - exists d. split;[|exact D]. specialize (V []). rewrite app_nil_r in V. exact V.
Qed.
Theorem child_entry m Fb :
 let k:=(S m+2)%nat in let i:=(i0K k+(nnL m-2))%nat in
 Nat.even m=false -> leftCount m=1%nat ->
 exists d,vtrain (scE m Fb) [mark k i 3;L6K k]=Some d /\
  margin 17 (p4 (PK k)) K1 1 (PK k+4) 2 d.
Proof.
 intros k i E L.
 destruct (last_index_odd m E L) as (X & T & _). fold k i in X,T.
 pose proof (mark_floor m E L) as Fl. cbv zeta in Fl. fold k i in Fl.
 assert (A:(3<=k)%nat) by (unfold k;lia).
 destruct (mark_price k i 3 A ltac:(lia) X T) as ((_ & G) & R1).
 pose proof (large_scale k A) as (Q & _ & _).
 destruct (even_S m E) as [He Hm].
 destruct (re_basic (S m) (seqL m) Hm He (memo_seq_closed m))
   as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & V & _).
 assert (EQ:(4*lp (seqL m)+11-1=PK k+2)%nat) by (unfold PK,k;lia).
 pose proof (eb_start m Fb E) as S0. rewrite EQ in S0.
 assert (XL:2^40<=p4 (PK k)).
 { rewrite p4_eq. change (2^40) with (4^20). apply Z.pow_le_mono_r;unfold PK;lia. }
 assert (cap:capK k<=tokJ k i 3) by exact T.
 unfold capK in cap. rewrite p2_pow in cap.
 assert (0<2^(4*pK k+7)) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 destruct (front_fitsA (p4 (PK k)) K1 (PK k+2) _ _ (mark k i 3) (L6K k) S0
   ltac:(unfold PK;lia)) as (d & Vd & D).
 - replace (PK k+2)%nat with (S (S (PK k))) by lia. rewrite !p4S'. ring.
 - exact XL.
 - exact R1.
 - apply six_res.
 - unfold mark. lia.
 - exact G.
 - rewrite N2Z.inj_mul,LpF_eq. pose proof (pow4_L (PK k)) as D. rewrite <-p4_eq,p4S' in D.
   change (Z.of_N 6) with 6. lia.
 - exists d. rewrite EQ. split;[exact Vd|].
   replace (PK k+4)%nat with (S (S (PK k+2))) by lia.
   apply (margin_fitsA 17 (PK k) K1 _ 2 d (2^31-2^25) 399507454);
    [lia| | | |exact D].
   + replace (S (S (PK k+2))) with (S (S (S (S (PK k))))) by lia. rewrite !p4S'.
     pose proof (lin3e111_conv.p4_pos (PK k)). lia.
   + unfold UU. change (2^32) with 4294967296. change (2^31) with 2147483648. change (2^25) with 33554432. lia.
   + unfold UU. change (2^32) with 4294967296. lia.
Qed.
End lin3f10_entry.

Module lin3i44_rear.
Import Individual62 lin3e111_conv lin3e213_train lin3e216_room lin3e727_six lin3b2_rle lin3e123_tg lin3e758_meter lin3e93_sweep lin3i03_meter.
Local Open Scope nat_scope.
Local Opaque p4.
Theorem met_releaseR r e M n P q b (R:list run) c :
 (1<=r)%Z -> q+16<=e -> (M<=p4 (e-7))%Z ->
 metAt M n (fun s=>funding r false P q b s) (den R) c ->
 exists s W G t,funding r false P q b s /\ Rep s W G /\
 c=lin3e608_fold.counted n s W G t (den R) /\
 (Z.of_nat (lin3e757_bound.span s W G t)<=p4 (e-5))%Z.
Proof.
 intros Rr L U (s & W & G & t & H & A & E & X).
 exists s,W,G,t. refine (conj H (conj A (conj E _))).
 destruct s as [[[k hd] u] I]. destruct (funded_low _ _ _ _ _ _ Rr H) as [D J]. cbn [lin3f79_pot.szS lin3f79_pot.ivS] in D,J. subst u.
 pose proof (lin3f79_pot.phi_le k hd q I (proj1 (lin3f79_pot.rep_up _ _ _ _ _ _ A))) as Ph.
 unfold meter in X. cbn [lin3f79_pot.ivS] in X.
 pose proof (compare_p4 (q+9) (e-7) ltac:(lia)) as Y. rewrite p4_addZ in Y. change (p4 9) with 262144%Z in Y.
 replace (e-5) with (S (S (e-7))) by lia. rewrite !fourS. pose proof (p4_pos q). lia.
Qed.
End lin3i44_rear.
