(* 28 former files, each a module of its old name. *)
From L3 Require lin3i22_rear.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c5_to_xv5_slot d0_to_e18_cycle e101_to_i18_meter e110_to_e766_turn e122_to_i44_rear e131_to_f79_base e134_to_i06_rear
 e137_to_e293_walk e20_to_xh4_ser e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e227_to_e373_lift e235_to_x75_room e237_to_xx0_contact
 e270_to_e615_leaf e318_to_i23_rows e331_to_e709_stage e37_to_e127_toti e39_to_w48_pow e445_to_i49_final e450_to_xw2_fold e478_to_e478_gen e478_to_f03_fits
 e494_to_h10_route e495_to_e498_short e556_to_i44_tape e573_to_e601_four e623_to_w03_size e687_to_i18_cap e702_to_xu6_ser e708_to_v21_tight e724_to_xv5_poly
 e726_to_xu2_inst e74_to_e96_ind e83_to_e105_model e84_to_e734_frozen e89_to_e493_accept e89_to_e701_range e9_to_e16_pi f01_to_xw2_walk h17_to_x17_mark
 v06_to_x47_face xm9_to_xs8_wroute.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation hold := lin3e288_reserve.hold.

Module lin3v08_full.
Import lin3e221_loop lin3r_rules lin3e35_kap lin3e699_guard lin3f01_site lin3e787_stop lin3e700_space lin3xs8_wroute.
Lemma merge_older n q : let k:=level n in 6<=k -> lastTurn k=q -> lin3v04_band.fullBand k q -> stopSpec k (20+8*(q+2)) (3+2*(q+2)) MergeTwo ->
 olderPrice n q.
Proof.
 intros k K7 Last _ Test s mm CD.
 pose proof (room_to_cross n K7) as Room. fold k in Room. rewrite Last in Room.
 destruct (turn_facts n q Room) as (_ & J & _). fold k in J.
 pose proof (lin3f16_gates.previous_gates k q K7 Last (proj1 Room)) as G.
 rewrite <-J in Test. destruct Test as (One & Two & _).
 exact (lin3v08_bill.full_price _ _ _ _ _ _ _ ltac:(exact (Nat.le_trans 3 6 k ltac:(lia) K7)) G CD One Two).
Qed.
End lin3v08_full.

Module lin3v08_fold.
Import lin3e659_bound lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e699_guard lin3e223_place lin3e35_kap lin3e504_hist lin3e712_rest lin3e93_sweep
 lin3e257_measured lin3e705_end lin3e714_train lin3e715_saved lin3i03_meter lin3i08_root.
Local Opaque wideMarker upperP lastTurn previousGaps.
Definition uT n : nat := turnsLeft (S n) (18+4*lastTurn (level n)+2).
Local Transparent upperP.
Lemma big_upper n : 128<=upperP (level n).
Proof. pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(unfold level;lia))). unfold upperP,Pnx,PK. lia. Qed.
Local Opaque upperP.
Lemma pk_low n : 422<=PK (level n).
Proof. pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(unfold level;lia))). unfold PK. lia. Qed.
(* The register in front of the gaps saved at the last turn: None: on KV, the first gap is its turn; Some b: on the entry side b (true K1, false KE).
   It leaves them on KE or K1, one larger per gap; the turn takes one gap.  For any meter and rear. *)
Definition gapS Y (s:option bool) q c := match s with None=>lin3e714_reserve.margin 9 Y KV 1 q c | Some b=>lin3i39_walk.entryR 9 Y b q c end.
Theorem read_gaps n M s c w x rear (src mid:Q*tape) : let k:=level n in let q:=lastTurn k in let j:=lin3e659_bound.wideMarker (lowD k 3)
   (lin3e504_hist.due k 0) q in
 4<=k -> 64<=w -> w+j<=limit (upperP k) -> (s=None -> 0<j) -> (c=3 \/ s<>None /\ 0<j) -> x+(match s with None=>1 | _=>0 end)=w+j ->
 src -[tm]->+ mid -> metAt M (S n) (gapS (p4 (upperP k)) s w c) (den (trailRuns (previousGaps k q) rear)) mid ->
 exists dst,src -[tm]->+ dst /\
  metAt M (S n) (lin3h97_link.frontS 9 (upperP k) (match s with None=>lin3f27_link.FE | Some b=>lin3i39_rows.entryFront b end) x) (den rear) dst.
Proof.
 intros k q j K W Lim Ne Cc X Run At. pose proof (big_upper n) as P0. fold k in P0.
 destruct (saved_gaps k q K) as (Len & Tg). cbv zeta in Len. fold j in Len. rewrite <-Len in Lim,Ne,Cc,X. set (gs:=previousGaps k q) in *.
 assert (H:exists dst,mid -[tm]->* dst /\ metAt M (S n) (lin3h97_link.frontS 9 (upperP k)
   (match s with None=>lin3f27_link.FE | Some b=>lin3i39_rows.entryFront b end) x) (den rear) dst).
 { destruct s as [b|].
   - replace x with (w+length gs) by lia. refine (lin3i47_metfront.met_entered_any M (S n) b w c gs rear mid P0 Tg W Lim _ At).
     destruct Cc as [Cc|(_ & L)];[left;exact Cc|right;intro E;rewrite E in L;cbn in L;lia].
   - destruct Cc as [->|(C & _)];[|destruct (C eq_refl)]. specialize (Ne eq_refl).
     destruct gs as [|g gs'];[cbn in Ne;lia|]. inversion Tg as [|y ys Tg1 Tg2]. subst y ys. cbn [length] in *.
     destruct (met_turn M (S n) w g gs' rear mid P0 Tg1 W ltac:(change (upperP (S (S n)+2)) with (upperP k);lia) At) as (d1 & R1 & Pa1).
     destruct (met_gaps M (S n) w gs' rear d1 P0 Tg2 W ltac:(change (upperP (S (S n)+2)) with (upperP k);lia) Pa1) as (d2 & R2 & Pa2).
     exists d2. split;[exact (evstep_trans _ _ _ _ R1 R2)|]. replace x with (w+length gs') by lia. exact Pa2. }
 destruct H as (dst & R & Mt). exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R)|exact Mt].
Qed.
End lin3v08_fold.

Module lin3w11_tests.
(* Integer powers and comparisons on the bounds used for the root. *)
Import lin3w48_pow.
Local Open Scope Z_scope.
Definition zpU (f:fl) (e:Z) : fl := match e with Zpos p => powU f p | _ => (1,0) end.
Definition zpD (f:fl) (e:Z) : fl := match e with Zpos p => powD f p | _ => (1,0) end.
Definition leS (f g:fl) : bool :=
 if snd f<=?snd g then fst f<=?fst g*2^(Z.min 2400 (snd g-snd f)) else (snd f-snd g<=?2400) && (fst f*2^(snd f-snd g)<=?fst g).
Lemma leS_leF f g : 0<=fst g -> leS f g=true -> leF f g=true.
Proof.
 unfold leS,leF. intros G. destruct (snd f<=?snd g) eqn:E;intro H.
 - apply Z.leb_le in E. apply Z.leb_le in H. apply Z.leb_le. refine (Z.le_trans _ _ _ H _).
   apply Z.mul_le_mono_nonneg_l;[exact G|]. apply Z.pow_le_mono_r;lia.
 - apply andb_prop in H. exact (proj2 H).
Qed.
Lemma leS_bounds a b f g : UB a f -> LB b g -> leS f g=true -> a<=b.
Proof. intros A B H. exact (le_bounds a b f g A B (leS_leF f g (proj1 (proj1 B)) H)). Qed.
Lemma one_ub : UB 1 (1,0). Proof. exact (UB_two 0 ltac:(lia)). Qed.
Lemma one_lb : LB 1 (1,0). Proof. exact (LB_two 0 ltac:(lia)). Qed.
Lemma zpU_ok x f e : 0<=x -> 0<=e -> UB x f -> UB (x^e) (zpU f e).
Proof. intros X0 E H. destruct e as [|p|p];cbn [zpU];[rewrite Z.pow_0_r;exact one_ub|apply powU_ok;assumption|lia]. Qed.
Lemma zpD_ok x f e : 0<=e -> LB x f -> LB (x^e) (zpD f e).
Proof. intros E H. destruct e as [|p|p];cbn [zpD];[rewrite Z.pow_0_r;exact one_lb|apply powD_ok;assumption|lia]. Qed.
End lin3w11_tests.

Module lin3w48_fast.
Import lin3w48_pow lin3w11_tests.
Local Open Scope Z_scope.
Notation "a &&& b" := (if a then b else false) (at level 40, left associativity).
Definition leZ (f g:fl) : bool :=
 if snd f<=?snd g then fst f<=?fst g*2^(Z.min 2400 (snd g-snd f)) else if snd f-snd g<=?2400 then fst f*2^(snd f-snd g)<=?fst g else false.
Lemma leZ_eq f g : leZ f g=leS f g.
Proof. unfold leZ,leS. destruct (snd f<=?snd g);[reflexivity|]. destruct (snd f-snd g<=?2400);reflexivity. Qed.
End lin3w48_fast.

Module lin3y03_num.
Import lin3e27_geo lin3e35_kap lin3e83_law lin3e697_power lin3e92_crossz lin3i04_start lin3e699_guard lin3i20_start lin3w48_pow lin3w11_tests lin3w48_fast.
Local Open Scope bool_scope. Local Open Scope Z_scope.
Local Notation measured := lin3e699_pin.measured.
Local Opaque lastTurn pK Yq.
Definition scaleT (k:nat) : Z := 23*Z.of_N (lK k)+4.
Lemma scale_ok k : pK k=scaleT k. Proof. exact (lin3e92_crossz.pK_l k). Qed.
Lemma scale_nn k : 0<=scaleT k. Proof. unfold scaleT. pose proof (N2Z.is_nonneg (lK k)). lia. Qed.
Lemma lam2_nn : 0<=lam2. Proof. vm_compute. discriminate. Qed.
Lemma leZ_bounds a b f g : UB a f -> LB b g -> leZ f g=true -> a<=b.
Proof. rewrite leZ_eq. exact (leS_bounds a b f g). Qed.
Definition powU2 (k:nat) (a:Z) : fl := mulU (upN (a,0)) (1,scaleT k).
Definition powD2 (k:nat) (a:Z) : fl := mulD (dnN (a,0)) (1,scaleT k).
Lemma powU2_ok k a : 0<=a -> UB (a*2^pK k) (powU2 k a).
Proof. intro A. rewrite (scale_ok k). exact (mulU_ok _ _ _ _ A (Z.pow_nonneg 2 _ ltac:(discriminate)) (UB_const _ A) (UB_two _ (scale_nn k))). Qed.
Lemma powD2_ok k a : 0<=a -> LB (a*2^pK k) (powD2 k a).
Proof. intro A. rewrite (scale_ok k). exact (mulD_ok _ _ _ _ (LB_const _ A) (LB_two _ (scale_nn k))). Qed.
Definition leT (k:nat) (Q c a:Z) : bool := leZ (mulU (zpU (upN (lam2,0)) (Q+2)) (upN (c*Yq k 20 5,0))) (powD2 k a).
Definition geT (k:nat) (Q c a:Z) : bool := leZ (powU2 k a) (mulD (zpD (dnN (lam2,0)) (Q+2)) (dnN (c*Yq k 20 5,0))).
Section Turn.
Variables (k:nat) (Q:Z).
Hypothesis K : (4<=k)%nat.
Hypothesis Q1 : 1<=Q.
Local Notation q := (Z.to_nat Q).
Local Notation y := (measured k q).
Lemma y_pos : 0<Yq k 20 5. Proof. exact (lin3w13_rootg.yq_pos k K). Qed.
Lemma q_val : Z.of_nat q=Q. Proof. apply Z2Nat.id. clear - Q1. lia. Qed.
Lemma meter_form c : c*y=lam2^(Q+2)*(c*Yq k 20 5).
Proof. unfold lin3e699_pin.measured. rewrite Nat2Z.inj_add,q_val. change (Z.of_nat 2) with 2. ring. Qed.
Lemma cy_nn c : 0<=c -> 0<=c*Yq k 20 5.
Proof. intro C. exact (Z.mul_nonneg_nonneg _ _ C (Z.lt_le_incl _ _ y_pos)). Qed.
Lemma ge_ok c a : 0<=c -> 0<=a -> geT k Q c a=true -> a*2^pK k<=c*y.
Proof.
 intros C A H. rewrite meter_form. refine (leZ_bounds _ _ _ _ (powU2_ok k a A) _ H).
 apply mulD_ok;[apply zpD_ok;[lia|apply LB_const;exact lam2_nn]|apply LB_const;exact (cy_nn c C)].
Qed.
End Turn.
Inductive stopKind := One | Two | Three | Four | Full.
Definition tailStop k s := lin3e787_stop.chooseStop k (lastTurn k)=s /\ lin3f01_guard.tailArith k (lastTurn k) s.
Definition stopP (k:nat) (s:stopKind) : Prop := let y:=measured k (lastTurn k) in match s with
 | One => tailStop k lin3e787_stop.CrossOne | Two => tailStop k lin3e787_stop.CrossTwo | Three => tailStop k lin3e787_stop.CrossThree | Four => tailStop k lin3e787_stop.CrossFour
 | Full => lin3v04_band.fullBand k (lastTurn k) /\ 5*y<2^pK k end.
Definition pairU (e c:Z) : fl := mulU (zpU (upN (paired,0)) e) (upN (c,0)).
Definition pairD (e c:Z) : fl := mulD (zpD (dnN (paired,0)) e) (dnN (c,0)).
Definition topL (C:Z) : Z := if Z.even C then 1 else muL lam2.
Definition massY (k:nat) : Z := Yq k 20 5*N1.
Definition lowY (k:nat) : Z := cL20*4096*Yq k 20 5.
Definition underP (k:nat) (C L f:Z) : bool := leZ (pairU (C/2) ((1000*L+1)*massY k)) (powD2 k (f*N2)).
Definition aboveP (k:nat) (C L c m:Z) : bool := leZ (powU2 k c) (pairD (C/2) (m*L*lowY k)).
Definition limitP (k:nat) (C:Z) : bool := leZ (pairU (if Z.even C then C/2-1 else C/2) ((if Z.even C then muL lam2 else 1)*massY k)) (powD2 k N2).
Section Root.
Variable (k:nat).
Hypothesis K : (4<=k)%nat.
Lemma mass_nn : 0<=massY k. Proof. apply Z.mul_nonneg_nonneg;[exact (Z.lt_le_incl _ _ (y_pos k K))|vm_compute;discriminate]. Qed.
End Root.
End lin3y03_num.

Module lin3exd_stop.
Local Open Scope Z_scope.
Notation pK := lin3e83_law.pK.
Notation Yq := lin3e83_law.Yq.
Notation measured := lin3e699_pin.measured.
Lemma LpN_three n : 3*Z.of_N (lin3b1_jump.LpN n)+1=4^(Z.of_nat n+1).
Proof.
 induction n as [|n IH];[reflexivity|]. cbn [lin3b1_jump.LpN]. rewrite N2Z.inj_add,N2Z.inj_mul. change (Z.of_N 4) with 4. change (Z.of_N 1) with 1.
 replace (Z.of_nat (S n)+1) with (Z.of_nat n+1+1) by lia. rewrite Z.pow_add_r by lia. lia.
Qed.
Theorem pK_closed k : (1<=k)%nat -> 3*pK k=23*4^Z.of_nat k-11.
Proof.
 intro K. rewrite lin3e92_crossz.pK_l. unfold lin3e35_kap.lK. pose proof (LpN_three (k-1)) as H. replace (Z.of_nat (k-1)+1) with (Z.of_nat k) in H by lia. lia.
Qed.
Theorem Yq_closed k : Yq k 20 5=2^50*(1479*1021^3*(87+30*4^Z.of_nat k)).
Proof.
 unfold Yq,lin3e83_law.cqK,lin3e83_law.uK. rewrite lin3e83_law.p2_pow. change (Z.of_nat (5-2)) with 3. change (4*Z.of_nat 20-6-8*3) with 50. ring.
Qed.
Lemma meas_pos k q : (6<=k)%nat -> 0<measured k q.
Proof. intro K. unfold measured. pose proof (lin3w13_rootg.yq_pos k (lin3r_rules.le_4_6 _ K)). apply Z.mul_pos_pos;[lia|apply Z.pow_pos_nonneg;[reflexivity|lia]]. Qed.
End lin3exd_stop.

Module lin3exf_root.
Local Open Scope Z_scope.
Notation Yq := lin3e83_law.Yq.
Notation lam2 := lin3e27_geo.lam2.
Notation mu := (lin3e27_geo.muL lin3e27_geo.lam2).
Notation paired := lin3e697_power.paired.
Definition XR (k:nat) (a:Z) : Z := paired^a*Yq k 20 5.
Lemma paired_val : paired=lam2*mu. Proof. reflexivity. Qed.
Lemma xr_pos k a : (6<=k)%nat -> 0<=a -> 0<XR k a.
Proof. intros K A. unfold XR. pose proof (lin3w13_rootg.yq_pos k (lin3r_rules.le_4_6 _ K)). apply Z.mul_pos_pos;[apply Z.pow_pos_nonneg;[reflexivity|exact A]|lia]. Qed.
Lemma xr_succ k a : 0<=a -> XR k (a+1)=paired*XR k a.
Proof. intro A. unfold XR. rewrite Z.pow_add_r by lia. ring. Qed.
Lemma find_least (f:nat->Z) B n : B<f n -> exists m,B<f m /\ (m=O \/ f (pred m)<=B).
Proof.
 induction n as [|n IH];intro H;[exists O;split;[exact H|left;reflexivity]|].
 destruct (Z_lt_ge_dec B (f n)) as [L|L];[exact (IH L)|]. exists (S n). split;[exact H|right;cbn [pred];lia].
Qed.
End lin3exf_root.

Module lin3exf_size.
Local Open Scope Z_scope.
Notation pK := lin3e83_law.pK.
Notation Yq := lin3e83_law.Yq.
Lemma four_lin k : (6<=k)%nat -> 200*Z.of_nat k+2880<=4^Z.of_nat k.
Proof.
 intro K. induction K as [|k K IH];[vm_compute;discriminate|]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
Lemma p_big k : (6<=k)%nat -> 1533*Z.of_nat k+22000<=pK k.
Proof. intro K. pose proof (lin3exd_stop.pK_closed k ltac:(lia)). pose proof (four_lin k K). lia. Qed.
Lemma y_small k : Yq k 20 5<2^(98+2*Z.of_nat k).
Proof.
 rewrite lin3exd_stop.Yq_closed. set (u:=4^Z.of_nat k). assert (U:u=2^(2*Z.of_nat k)) by (unfold u;rewrite Z.pow_mul_r by lia;reflexivity).
 rewrite Z.pow_add_r by lia. rewrite <-U.
 assert (D:87+30*u<=2^7*u) by lia. replace (2^98) with (2^91*2^7) by reflexivity.
 replace (2^50*(1479*1021^3*(87+30*u))) with ((2^50*(1479*1021^3))*(87+30*u)) by ring.
 apply Z.lt_le_trans with (2^91*(87+30*u));[apply Z.mul_lt_mono_pos_r;lia|]. rewrite <-Z.mul_assoc. apply Z.mul_le_mono_nonneg_l;[vm_compute;discriminate|exact D].
Qed.
End lin3exf_size.

Module lin3v18_slot.
Import lin3e41_tow lin3e42_fast lin3e9_unit lin3e20_zone lin3e27_merge lin3e525_tick lin3e570_row lin3e93_sweep.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation returnFields := lin3e729_caller.returnFields.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation earlyPrice := lin3e722_price.earlyPrice.
Lemma own_big P b : RegA P -> (0<=b)%Z -> (65*p4 P+4<=Z.of_N (lin3h24_two.ownOf P b))%Z.
Proof.
 intros RA Y0.
 pose proof (lin3e722_cap.og_full P RA) as O. cbv zeta in O.
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)) as Ab.
 unfold lin3h24_two.ownOf. rewrite p4_eq.
 revert Y0 O Ab.
 generalize (lin3e27_merge.OGc (S P) (KR P) true),(4^Z.of_nat P)%Z.
 intros o A Y0 O Ab. rewrite Z2N.id by nia. nia.
Qed.
Lemma pair_hold P n (G g:N) y :
 RegA P -> 128<=P -> lin3e722_place.priceA P G -> (65*p4 P+4<=Z.of_N G)%Z -> (0<=y<=AP P)%Z ->
 lin3e723_intro.priceB P g -> lin3e723_intro.residueB P g=3 ->
 lin3i42_link.botOKG P (FE,3) (n,sixGap P,Some (hold P G y),Some g) /\
 lin3i42_link.botG (FE,3) (n,sixGap P,Some (hold P G y),Some g)=(F1,3).
Proof.
 intros RA Big [[G0 G1] Gr] Lo Y Pb Rb.
 destruct (lin3v15_empty.hold_cap P G y (proj1 RA) ltac:(lia) Y) as [_ [H0 H1]].
 pose proof (lin3v15_empty.hold_res P G y (proj1 RA) ltac:(lia) Y) as Hr.
 split;[|reflexivity].
 split;[reflexivity|]. split;[reflexivity|].
 split;[|exact (conj Pb (conj (proj1 (proj2 RA)) Rb))].
 split;[lia|]. rewrite Hr. exact Gr.
Qed.
Lemma fee_hold P n (G:N) y :
 RegA P -> 128<=P -> lin3e715_saved.taggedGap (Pnx P) G -> (0<=y<=AP P)%Z ->
 lin3i42_link.botOKG P (FE,3) (n,sixGap P,Some (hold P G y),None) /\
 lin3i42_link.botG (FE,3) (n,sixGap P,Some (hold P G y),None)=(FV,3).
Proof.
 intros RA Big [[G0 G1] Gr] Y.
 pose proof (lin3e714_train.big_price P Big) as B.
 pose proof (lin3f54_fee.next_scale P) as S4.
 assert (Lo:(64*p4 P+4<=Z.of_N G)%Z) by lia.
 destruct (lin3v15_empty.hold_cap P G y (proj1 RA) Lo Y) as [_ [H0 H1]].
 pose proof (lin3v15_empty.hold_res P G y (proj1 RA) Lo Y) as Hr.
 split.
 - split;[reflexivity|]. split;[discriminate|]. split;[reflexivity|].
   unfold lin3i42_link.feeRange. lia.
 - cbn [lin3i42_link.botG fst snd]. rewrite Hr,Gr. reflexivity.
Qed.
Section Cross.
Variables (d:ldat) (r:Z) (j:nat).
Hypothesis R : RegA (dP d).
Hypothesis D4 : dP d mod 4=0.
Hypothesis L : (2<=dlam d)%Z.
Theorem cross_word y :
 (forall i,1<=i<thirdDate j+2 -> earlyPrice (dP d) (rowPrice d r i)) -> (0<=y<=AP (dP d))%Z ->
 let '(n,G,_,b):=returnFields d r (thirdDate j+2) in
 lin3i42_link.botOKG (dP d) (FE,3) (S n,sixGap (dP d),Some (hold (dP d) G y),b) /\
 lin3i42_link.botG (FE,3) (S n,sixGap (dP d),Some (hold (dP d) G y),b)=(F1,3).
Proof.
 intros Pay Y.
 destruct (lin3i49_form.slot_word d r j R D4 L Pay) as [Ok _].
 rewrite (lin3i09_fee.fields_word d r j) in Ok |- *.
 destruct Ok as (_ & _ & Ga & Pb & _ & Rb).
 assert (Eb:earlyPrice (dP d) (rowPrice d r (S (thirdDate j)))) by (apply Pay;unfold thirdDate;lia).
 assert (Big:128<=dP d) by (pose proof (proj1 (proj1 R));lia).
 exact (pair_hold (dP d) _ _ _ y R Big Ga (own_big _ _ R (proj1 Eb)) Y Pb Rb).
Qed.
Theorem cross_none y :
 (forall i,1<=i<thirdDate j -> earlyPrice (dP d) (rowPrice d r i)) -> (0<=y<=AP (dP d))%Z ->
 let '(n,G,_,b):=returnFields d r (thirdDate j) in
 lin3i42_link.botOKG (dP d) (FE,3) (S n,sixGap (dP d),Some (hold (dP d) G y),b) /\
 lin3i42_link.botG (FE,3) (S n,sixGap (dP d),Some (hold (dP d) G y),b)=(FV,3).
Proof.
 intros Pay Y.
 destruct (lin3i12_rows.none_bottom d r j R D4 L Pay) as [F T]. rewrite F.
 assert (Big:128<=dP d) by (pose proof (proj1 (proj1 R));lia).
 exact (fee_hold (dP d) _ _ y R Big T Y).
Qed.
End Cross.
Lemma odd_phase x : 9<=x -> x mod 2=1 -> exists j,x=thirdDate j \/ x=thirdDate j+2.
Proof.
 intros L O. exists ((x-9)/4). unfold lin3e565_seed.thirdDate.
 pose proof (Nat.div_mod_eq (x-9) 4) as E. pose proof (Nat.mod_upper_bound (x-9) 4 ltac:(lia)) as B.
 pose proof (Nat.div_mod_eq x 2) as E2.
 assert (H:(x-9) mod 4=0 \/ (x-9) mod 4=1 \/ (x-9) mod 4=2 \/ (x-9) mod 4=3) by lia.
 destruct H as [H|[H|[H|H]]];rewrite H in E;lia.
Qed.
End lin3v18_slot.

Module lin3w12_rowg.
Import lin3e565_seed lin3e41_tow lin3e42_fast lin3e570_row lin3f27_link lin3e729_caller lin3e722_price.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Opaque rowPrice returnFields.
Definition frontOf (s:nat) : lin3f27_link.front := match s with 0=>FE | 1=>FV | _=>F1 end.
Lemma slot_any d r j s u : RegA (dP d) -> dP d mod 4=0 -> (2<=dlam d)%Z -> s<=3 -> u=thirdDate j+s ->
 (forall i,1<=i<u -> earlyPrice (dP d) (rowPrice d r i)) ->
 lin3i42_link.botOKG (dP d) (FE,3) (returnFields d r u) /\
 lin3i42_link.botG (FE,3) (returnFields d r u)=(frontOf s,3).
Proof.
 intros R D4 L S -> Pay. destruct s as [|[|[|[|s]]]].
 - rewrite Nat.add_0_r in *. exact (lin3i49_form.slot_none d r j R D4 L Pay).
 - refine (lin3i12_fee.fee_alone d r (thirdDate j+1) R D4 L _ Pay).
   rewrite (lin3w01_ties.len_of _ j 1) by (unfold thirdDate;lia). lia.
 - exact (lin3i49_form.slot_word d r j R D4 L Pay).
 - exact (lin3i49_form.slot_pair d r j R D4 L Pay).
 - exfalso. lia.
Qed.
End lin3w12_rowg.

Module lin3x04_spent.
Import lin3e20_zone lin3e35_kap lin3e38_sz lin3e42_fast lin3e227_upper lin3e288_reserve lin3e722_price lin3e723_intro lin3e724_tok lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque p4.
Theorem saved_price2 P a b z :
 RegA P -> (P mod 4=0)%nat -> earlyPrice P a -> 0<=b<=11*4^Z.of_nat P ->
 richToken P z ->
 let g:=save P (Z.to_N z) a b in
 priceB P g /\ residueB P g=3%nat.
Proof. intros R D A B (Z0 & V). assert (N:0<=p4 (Pnx P)) by (rewrite p4_eq;apply Z.pow_nonneg;lia). assert (Z1:5*p4 (Pnx P)<=4*z<=128*p4 (Pnx P)) by (clear - Z0 N;lia). exact (lin3e724_save.save_wide P a b z R D A B (conj Z1 V)). Qed.
Lemma toll_eleven P : RegA P -> tollL P<=11*4^Z.of_nat P.
Proof.
 intro R. pose proof (proj1 R) as L. pose proof (n_A _ L). pose proof (L_A _ L). unfold tollL. rewrite (UK_R P L). lia.
Qed.
End lin3x04_spent.

Module lin3xd7_spent.
(* Halving an odd number: S y / 2 = y / 2 for even y. *)
Lemma half_evenS y : y mod 2=0 -> S y/2=y/2.
Proof. intro E. pose proof (Nat.div_mod y 2 ltac:(lia)). pose proof (Nat.div_mod (S y) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S y) 2 ltac:(lia)). lia. Qed.
End lin3xd7_spent.

Module lin3xi2_spent.
(* The row guards after row two's extra visit at a date 0 mod 4.  Row two (date S x) with one bare gap in its slot; row three with its limit raised by one. *)
Import lin3e565_tail lin3e565_seed.
Lemma date40 y : y mod 4=0 -> 12<=y -> y=thirdDate (thirdLength y)+3.
Proof. intros E L. unfold thirdDate,thirdLength. pose proof (Nat.div_mod y 4 ltac:(lia)). pose proof (Nat.div_mod (y-9) 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (y-9) 4 ltac:(lia)). lia. Qed.
End lin3xi2_spent.

Module lin3w11_size.
Import lin3e659_bound lin3e41_tow lin3e221_loop lin3e20_zone lin3e699_guard lin3e671_law lin3e223_place lin3e35_kap lin3e705_end lin3e137_cnt.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Opaque wideMarker rootDate upperP lastTurn.
Lemma turns_near m q h : 8*q+60<=cntA m false -> 18+4*q<=h<=18+4*q+4 ->
 2*turnsLeft m h+8*q+37<=cntA m false /\ cntA m false<=2*turnsLeft m h+8*q+47.
Proof.
 intros C H. unfold turnsLeft,leftCount. revert C. generalize (cntA m false). intros c C.
 destruct (Nat.even c);
  (match goal with |- context [?w/2] => pose proof (Nat.div_mod_eq w 2) as E1;
     pose proof (Nat.mod_upper_bound w 2 ltac:(lia)) as E2;revert E1 E2;generalize (w/2) (w mod 2) end);
  intros a b E1 E2;split;lia.
Qed.
(* A root visit adds four times a turn's price, less one unit.
   The last turn q cancels against the q-C root visits. *)
Lemma visits n i h :
 level n=i+6 -> let k:=level n in let F:=4^(4+i) in let C:=rootDate k in let q:=lastTurn k in
 let u:=turnsLeft (S n) h in
 18+4*q<=h<=18+4*q+4 ->
 3*P0K k+11=368*F /\ 256*(i+1)<=F /\ C<=q /\ q<=4*F /\
 F+4<=u /\ 2*F+2<=u+4*(q-C) /\ u+4*(S (S q)-C)<=3*F.
Proof.
 intros K k F C q u H. pose proof (lin3v06_coarse.level_system6 n i K) as D.
 cbv zeta in D. fold k F C q in D.
 pose proof (proj1 (lin3v06_coarse.coarse_turn6 n i K)) as Cn. fold k q in Cn.
 pose proof (turns_near (S n) q h ltac:(clear - Cn;lia) H) as V. fold u in V.
 clearbody F C q u. revert D V. generalize (P0K k),(cntA (S n) false). intros. repeat split;lia.
Qed.

Lemma cost F X T P q C i u qe :
 256*(i+1)<=F -> 2*F<=X -> P+4=4*X -> F*(X-3)<=T -> T+3<=F*X ->
 C<=q -> q<=4*F -> F+4<=u -> 2*F+2<=u+4*(q-C) -> u+4*(S (S q)-C)<=3*F ->
 u*X<=qe<=u*X+2*q+16*X+60 ->
 i+(T+39)<=qe /\ qe+q+3<=6*T /\
 2*T+2<=qe+(q-C)*(P+3) /\
 qe+((S (S q)-C)*(P+3)+S C+3*P+12)<=5*T.
Proof.
 intros Fi XF PX LT HT Cq Q U L H B.
 pose proof (Nat.mul_le_mono_r _ _ X U).
 pose proof (Nat.mul_le_mono_r _ _ X L).
 pose proof (Nat.mul_le_mono_r _ _ X H).
 pose proof (Nat.mul_le_mono_r 256 F X ltac:(lia)).
 assert (E:forall d,d*(P+3)+d=4*(d*X)) by (intros;nia).
 pose proof (E (q-C)). pose proof (E (S (S q)-C)).
 rewrite Nat.mul_sub_distr_l in LT.
 rewrite !Nat.mul_add_distr_r,<-!Nat.mul_assoc in *. clear E.
 repeat split;lia.
Qed.
Theorem front_budget n i qe h : level n=i+6 ->
 let k:=level n in let q:=lastTurn k in let C:=rootDate k in let T:=dP (profile k i) in
 let P:=upperP k in let u:=turnsLeft (S n) h in
 18+4*q<=h<=18+4*q+4 ->
 PK k+3+u*(PK k+3)<=qe ->
 qe<=lin3e456_mar.sweep_size (S n)+4*PK k+11+u*(PK k+3)+2*q+20 ->
 i+(T+39)<=qe /\ qe+q+3<=6*T /\
 2*T+2<=qe+(q-C)*(P+3) /\
 qe+((S (S q)-C)*(P+3)+S C+3*P+12)<=5*T.
Proof.
 intros K k q C T P u H L U.
 destruct (visits n i h K H) as (D & F & Cq & Q & V & Lo & Hi).
 destruct (lin3v05_band.top_price k i K) as (_ & LT & HT).
 pose proof (lin3i22_rear.sweep_length n) as B.
 cbv zeta in D,F,Cq,Q,V,Lo,Hi,LT,HT. fold k q C u T in D,F,Cq,Q,V,Lo,Hi,LT,HT,B.
 refine (cost (4^(4+i)) (PK k+3) T P q C i u qe F _ _ _ HT Cq Q V Lo Hi _).
 - unfold PK. clear - D F. lia.
 - change (Pnx (PK k)+4=4*(PK k+3)). unfold Pnx. lia.
 - rewrite Nat.add_sub. exact LT.
 - clear - L U B. unfold PK in *. lia.
Qed.
Local Transparent lin3e659_bound.wideMarker.
Lemma wide_half d r u : wideMarker d r u<=u/2.
Proof. unfold wideMarker. exact (proj1 (lin3e653_find.boundary_spec _ _)). Qed.
Local Opaque lin3e659_bound.wideMarker.
End lin3w11_size.

Module lin3v15_turn.
Import lin3e221_loop lin3r_rules lin3e699_guard lin3e705_end lin3e137_cnt.
Local Opaque lastTurn.
Lemma turns_four_any6 n z : level n=z+6 -> 4<=lin3v08_fold.uT n.
Proof.
 intro K. destruct (lin3v06_coarse.coarse_turn6 n z K) as (R4 & _ & _). cbv zeta in R4.
 pose proof (Nat.pow_nonzero 4 (4+z) ltac:(lia)) as P0.
 unfold lin3v08_fold.uT,turnsLeft,leftCount.
 revert R4 P0. generalize (4^(4+z)),(lastTurn (level n)),(cntA (S n) false). intros F q c R4 P0.
 apply Nat.div_le_lower_bound;[lia|]. destruct (Nat.even c);lia.
Qed.
Lemma turns_four_any n z : level n=z+7 -> 4<=lin3v08_fold.uT n.
Proof.
 intro K. destruct (lin3v06_coarse.coarse_turn n z K) as (R4 & _ & _). cbv zeta in R4.
 pose proof (Nat.pow_nonzero 4 (5+z) ltac:(lia)) as P0.
 unfold lin3v08_fold.uT,turnsLeft,leftCount.
 revert R4 P0. generalize (4^(5+z)),(lastTurn (level n)),(cntA (S n) false). intros F q c R4 P0.
 apply Nat.div_le_lower_bound;[lia|]. destruct (Nat.even c);lia.
Qed.
End lin3v15_turn.

Module lin3v16_four.
Import lin3e221_loop lin3r_rules lin3e699_guard lin3e705_end.
Local Opaque lastTurn.
Definition uFour n : nat := turnsLeft (S n) (18+4*lastTurn (level n)+3).
End lin3v16_four.

Module lin3v16_one.
Import lin3e221_loop lin3r_rules lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e223_cycle lin3e221_blocks lin3e368_origin lin3e36_res lin3e83_law
 lin3e35_kap lin3e224_class lin3f01_enter lin3e699_guard lin3e699_pin lin3e478_moves lin3f11_walk lin3e227_relay lin3h05_origin lin3e705_end lin3f01_site
 lin3f01_guard lin3e787_stop lin3e700_space.
Local Opaque trailIndex measured.
Theorem one_series n q g :
 let k:=level n in let m:=S n in let i:=20+8*(q+2) in let t:=3+2*(q+2) in
 let h:=18+4*q in let a:=trailIndex k h in let u:=turnsLeft m h in
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 gates k (20+8*q+8) (S (S (3+2*q))) -> ~enables k i t -> lin3f01_guard.tailArith k q lin3e787_stop.CrossOne ->
 (L6K k<=g)%N ->
 seriesW k g t (tailSeed m+1) u (trlO k (i0K k+(a-2)) t g [] (plan k (tailOffset m) (u-1))) /\
 1<=u /\ 2*t+2*u<=cntA m false+2 /\ 4<=a /\ firstIndex false h=i0K k+a /\ 2*h+4<=cntA m false.
Proof.
 intros k m i t h a u Room Count Gt Bad Ar Pay.
 destruct (turn_facts n q Room) as (K & J & E & I0 & _). fold k in K,J,E,I0.
 destruct (index_facts k (18+4*q) 0 I0) as (_ & A4 & Xa & Ei & _).
 replace (18+4*q+0) with h in A4,Xa,Ei by (unfold h;lia). fold a in A4,Xa,Ei.
 assert (Ej:nextEight (20+8*q+8)=i) by (unfold i,nextEight;lia).
 assert (Ed:twoExtra (S (S (3+2*q)))=t) by (unfold t,twoExtra;lia).
 assert (Full:(4*2^pK k<=3840*Yq k (i0K k+(a-2)) (2+t))%Z).
 { rewrite J in Ei. fold i in Ei. replace (i+2*0) with i in Ei by lia.
   unfold largeExp in E. rewrite J in E. fold i t in E.
   pose proof (lin3e134_tok.Yq_i2 k K (i0K k+(a-2)) (2+t) ltac:(unfold lin3e134_tok.expZ;(clear - A4 Ei a i k t; lia))) as B0.
   rewrite Ei in B0.
   assert (U:Yq k i (2+t)=lin3e699_pin.measured k q) by exact (lin3e699_guard.meter_formula k (q+2)).
   rewrite U in B0. cbv beta iota zeta delta [lin3f01_guard.tailArith] in Ar.
   set (y:=lin3e699_pin.measured k q) in *. clearbody y.
   set (Y1:=Yq k (i0K k+(a-2)) (2+t)) in *. clearbody Y1.
   assert (Pos:(0<2^pK k)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
   set (aa:=(2^pK k)%Z) in *. clearbody aa. clear - B0 Ar Pos. lia. }
 pose proof (lin3i39_series.series_one false n q g (proj1 Room)
   ltac:(unfold pairsO;cbn [origin];fold m;lia) Gt) as S1.
 cbv zeta in S1. change (indexO false q) with (20+8*q) in S1. change (countO false q) with (3+2*q) in S1.
 rewrite Ej,Ed in S1.
 destruct (S1 Bad Full Pay) as (Ser & U1 & Sm & _).
 split;[exact Ser|]. split;[exact U1|]. split;[exact Sm|]. split;[exact A4|]. split;[exact Xa|].
 unfold h. lia.
Qed.
End lin3v16_one.

Module lin3v16_modes.
Import lin3e221_loop lin3r_rules lin3e699_guard lin3e35_kap lin3e705_end.
Local Opaque lastTurn.
Definition uOne n : nat := turnsLeft (S n) (18+4*lastTurn (level n)).
Definition qeOneP n : nat :=
 let m:=S n in let k:=level n in let q:=lastTurn k in
 lin3e456_mar.sweep_size m+PK k+3+uOne n*(PK k+3)+(3+2*(q+2)).
Definition qeOneF n : nat :=
 let k:=level n in let q:=lastTurn k in PK k+4+uOne n*(PK k+3)+(3+2*(q+2)).
End lin3v16_modes.

Module lin3w16_fold.
(* mark_room: at the end of the last pass the register, the markers of the root's row at the last turn (or one later) and two more stay below the limit *)
Import lin3e35_kap lin3e221_loop lin3e257_measured lin3e659_bound lin3e223_place lin3e699_guard lin3e705_end.
Theorem mark_room n i qe h v : level n=i+6 -> let k:=level n in let q:=lastTurn k in let u:=turnsLeft (S n) h in
 q<=v<=S q -> 18+4*q<=h<=18+4*q+4 -> PK k+3+u*(PK k+3)<=qe -> qe<=lin3e456_mar.sweep_size (S n)+4*PK k+11+u*(PK k+3)+2*q+20 ->
 qe+wideMarker (lowD k 3) (lin3e504_hist.due k 0) v+2<=lin3e714_train.limit (upperP k).
Proof.
 intros Kz k q u Hv Hh Q1 Q2.
 destruct (lin3w11_size.front_budget n i qe h Kz Hh Q1 Q2) as (_ & B & _).
 cbv zeta in B. fold k q in B. pose proof (lin3v05_step.limit_top k i Kz) as L. change (lin3e20_zone.Pnx (PK k)) with (upperP k) in L.
 pose proof (lin3w11_size.wide_half (lowD k 3) (lin3e504_hist.due k 0) v) as Mk. clear - L B Hv Mk.
 pose proof (Nat.div_le_upper_bound v 2 v ltac:(lia) ltac:(lia)). lia.
Qed.
End lin3w16_fold.

Module lin3v15_root.
Import Individual62 lin3e223_place lin3e548_cut lin3e668_law lin3e720_land.
Theorem root_slots_three k C :
 4<=k -> lin3e548_cut.firstOver k C -> 12<=C -> C mod 4=3 ->
 lin3i42_link.botOKG (upperP k) (lin3f27_link.FE,3) (slots k C) /\
 lin3i42_link.botG (lin3f27_link.FE,3) (slots k C)=(lin3f27_link.F1,3).
Proof.
 intros K F L M.
 destruct (lin3i24_root.third_facts k C K F L M) as (_ & Pair).
 rewrite (lin3i24_root.third_slots k C ltac:(lia) L M). cbv zeta.
 split;[|reflexivity].
 split;[reflexivity|]. split;[reflexivity|exact Pair].
Qed.
Theorem root_slots_zeroG k C :
 4<=k -> lin3e548_cut.firstOver k C -> 12<=C -> C mod 4=0 ->
 lin3i42_link.botOKG (upperP k) (lin3f27_link.FE,3) (slots k C) /\
 lin3i42_link.botG (lin3f27_link.FE,3) (slots k C)=(lin3f27_link.FE,3).
Proof.
 intros K F L M. rewrite (lin3i20_kinds.slots_zero k C L M). cbv zeta.
 set (u:=S (finalCall C)).
 assert (V:4*u+7<C).
 { unfold u,finalCall. pose proof (Nat.div_mod (C-12) 4 ltac:(lia)).
   pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). lia. }
 split;[|reflexivity].
 split;[exact (lin3i20_kinds.rich_tagged _ _ (lin3e724_origin.return_price k C u K F V))|exact I].
Qed.
Theorem root_slots_any k C :
 4<=k -> lin3e548_cut.firstOver k C -> 12<=C ->
 lin3i42_link.botOKG (upperP k) (lin3f27_link.FE,3) (slots k C).
Proof.
 intros K F L.
 pose proof (Nat.mod_upper_bound C 4 ltac:(lia)) as B.
 destruct (C mod 4) as [|[|[|[|x]]]] eqn:M;[| | | |lia].
 - exact (proj1 (root_slots_zeroG k C K F L M)).
 - exact (proj1 (lin3v10_slot.root_slots_one k C K F L M)).
 - pose proof (lin3i09_slots.root_slots_two k C K F L M) as W.
   rewrite (lin3i09_slots.slots_two k C L M) in W |- *. cbv zeta in W |- *.
   destruct W as (_ & W). exact (conj eq_refl W).
 - exact (proj1 (root_slots_three k C K F L M)).
Qed.
End lin3v15_root.

Module lin3w18_pinch.
Import lin3e548_cut lin3r_rules lin3e35_kap.
Local Notation FE := lin3f27_link.FE.
Lemma root_front k C : 4<=k -> lin3e548_cut.firstOver k C -> 12<=C ->
 exists f,lin3i42_link.botG (FE,3) (lin3e720_land.slots k C)=(f,3).
Proof.
 intros K F L. pose proof (Nat.mod_upper_bound C 4 ltac:(lia)) as B.
 destruct (C mod 4) as [|[|[|[|x]]]] eqn:E;[| | | |exfalso;lia].
 - eexists. exact (proj2 (lin3v15_root.root_slots_zeroG k C K F L E)).
 - eexists. exact (proj2 (lin3v10_slot.root_slots_one k C K F L E)).
 - rewrite (lin3i09_slots.slots_two k C L E). cbv zeta. eexists. reflexivity.
 - eexists. exact (proj2 (lin3v15_root.root_slots_three k C K F L E)).
Qed.
End lin3w18_pinch.

Module lin3w23_pinch1.
Import lin3e221_loop lin3r_rules lin3e699_guard lin3e705_end lin3e137_cnt.
Local Notation uOne := lin3v16_modes.uOne.
Local Opaque lastTurn.
Lemma one_count n : lin3v08_fold.uT n<=uOne n<=2+lin3v08_fold.uT n.
Proof.
 unfold uOne,lin3v16_modes.uOne,lin3v08_fold.uT,lin3e705_end.turnsLeft. cbv zeta. generalize (lastTurn (level n)) (cntA (S n) false) (lin3e705_end.leftCount (S n)). intros q c l.
 split.
 - apply Nat.Div0.div_le_mono. lia.
 - pose proof (Nat.Div0.div_mod (c-2*(18+4*q)-l) 2) as A. pose proof (Nat.Div0.div_mod (c-2*(18+4*q+2)-l) 2) as B.
   pose proof (Nat.mod_upper_bound (c-2*(18+4*q)-l) 2). pose proof (Nat.mod_upper_bound (c-2*(18+4*q+2)-l) 2). lia.
Qed.
Lemma one_turns n z : level n=z+7 -> 4<=uOne n.
Proof. intro K. pose proof (lin3v15_turn.turns_four_any n z K). pose proof (one_count n). lia. Qed.
End lin3w23_pinch1.

Module lin3w24_fold.
Import lin3e221_loop lin3r_rules lin3e699_guard lin3e35_kap lin3e705_end lin3e137_cnt.
Local Notation uFour := lin3v16_four.uFour.
Local Opaque lastTurn.
Theorem turns_four36 n z : level n=z+6 -> 4<=uFour n.
Proof.
 intros Kz0. unfold uFour. set (k:=level n) in *. set (q:=lastTurn k) in *. set (m:=S n) in *.
 assert (N:n=z+2) by (unfold k,level in Kz0;lia).
 destruct (lin3v05_front.cnt_closed m) as [C1 _].
 pose proof (lin3v06_coarse.dates_digits6 n z Kz0) as D4. cbv zeta in D4. fold k in D4. fold q in D4.
 pose proof (lin3v06_coarse.level_system6 n z Kz0) as (_ & FZ & _). cbv zeta in FZ.
 replace (m+2) with (S (4+z)) in C1 by (unfold m;lia). rewrite Nat.pow_succ_r' in C1.
 assert (Em:m=z+3) by (unfold m;lia).
 destruct (lin3w11_size.turns_near m q (18+4*q+3)) as (_ & T2).
 - revert C1 D4 FZ Em. generalize (4^(4+z)) (cntA m false). clear. intros. lia.
 - clear. lia.
 - revert C1 D4 FZ Em T2. generalize (4^(4+z)) (cntA m false) (turnsLeft m (18+4*q+3)). clear. intros. lia.
Qed.
Theorem turns_four3 n z : level n=z+7 -> 4<=uFour n.
Proof.
 intros Kz0. unfold uFour. set (k:=level n) in *. set (q:=lastTurn k) in *. set (m:=S n) in *.
 assert (N:n=z+3) by (unfold k,level in Kz0;lia).
 destruct (lin3v05_front.cnt_closed m) as [C1 _].
 pose proof (lin3v06_coarse.dates_digits n z Kz0) as (_ & _ & _ & D4). cbv zeta in D4. fold k in D4. fold q in D4.
 pose proof (lin3v06_coarse.level_system n z Kz0) as (_ & FZ & _). cbv zeta in FZ.
 replace (m+2) with (S (5+z)) in C1 by (unfold m;lia). rewrite Nat.pow_succ_r' in C1.
 assert (Em:m=z+4) by (unfold m;lia).
 destruct (lin3w11_size.turns_near m q (18+4*q+3)) as (_ & T2).
 - revert C1 D4 FZ Em. generalize (4^(5+z)) (cntA m false). clear. intros. lia.
 - clear. lia.
 - revert C1 D4 FZ Em T2. generalize (4^(5+z)) (cntA m false) (turnsLeft m (18+4*q+3)). clear. intros. lia.
Qed.
End lin3w24_fold.

Module lin3x05_merge.
Import lin3r_rules lin3e671_law lin3e223_place lin3e35_kap.
Local Notation rootDate := lin3e671_law.rootDate.
Local Opaque rootDate upperP.
Lemma odd_one m : m mod 4=1 -> m mod 2=1.
Proof. intro M. pose proof (Nat.div_mod_eq m 4). pose proof (Nat.div_mod_eq m 2). pose proof (Nat.mod_upper_bound m 2 ltac:(lia)). lia. Qed.
Lemma odd_three m : m mod 4=3 -> m mod 2=1.
Proof. intro M. pose proof (Nat.div_mod_eq m 4). pose proof (Nat.div_mod_eq m 2). pose proof (Nat.mod_upper_bound m 2 ltac:(lia)). lia. Qed.
(* The price at the root's first date over the limit *)
Theorem edge_root k : 4<=k -> rootDate k mod 2=1 -> (15*(12*Z.of_nat (upperP k)+16+4*lin3x05_guard.contact k)<=352*4^Z.of_nat (upperP k))%Z -> lin3x05_three.mergePrice k (rootDate k).
Proof.
 intros K Odd Hi. destruct (lin3x05_three.root_digit k _ K (lin3e671_law.root_date k K) Odd) as [D X].
 rewrite <-(lin3i08_join.root_scale k) in Hi. split;[exact Odd|]. exact (lin3x05_three.edge_at k _ K D X Hi).
Qed.
End lin3x05_merge.

Module lin3ex4_pass.
Import lin3e659_bound lin3e257_measured lin3e221_loop lin3r_rules lin3b2_rle lin3e699_guard lin3e223_place lin3e35_kap lin3e705_end lin3e504_hist
 lin3e91_chain.
Local Notation tailSite := lin3f01_site.tailSite.
Local Notation FV := lin3f27_link.FV.
Local Opaque wideMarker upperP lastTurn.
Definition readR n mode (M:Z) (fr:lin3f27_link.front) (qe:nat) : Prop :=
 let k:=level n in let q:=lastTurn k in
 forall rear (c:Q*tape),tailSite n q rear mode c ->
  exists mid,c -[tm]->+ mid /\
   lin3i03_meter.metAt M (S n) (lin3h97_link.frontS 9 (upperP k) fr (qe+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q)) (den rear) mid.
Definition sizeAt n i (M:Z) (fr:lin3f27_link.front) (qe h:nat) : Prop :=
 let k:=level n in let q:=lastTurn k in let u:=turnsLeft (S n) h in
 fr<>FV /\ 18+4*q<=h<=18+4*q+4 /\
 (PK k+3+u*(PK k+3)<=qe /\ qe<=lin3e456_mar.sweep_size (S n)+4*PK k+11+u*(PK k+3)+2*q+20) /\
 lin3v14_face.capF n i M.
Definition sizeP n z := sizeAt n (S z).
Local Notation mP n := (lin3i08_pass.startMeter (S n) (Fb1R (S n))).
Local Notation mF n := (lin3e395_band.initial_width (S n) (Fb1R (S n))).
Lemma size_of n i M fr qe x : let k:=level n in let q:=lastTurn k in let u:=turnsLeft (S n) (18+4*q+x) in
 x<=3 -> fr<>FV -> PK k+3+u*(PK k+3)<=qe ->
 qe<=lin3e456_mar.sweep_size (S n)+4*PK k+11+u*(PK k+3)+2*q+20 ->
 lin3v14_face.capF n i M -> sizeAt n i M fr qe (18+4*q+x).
Proof. intros k q u X Nf L H Cap. unfold sizeAt. cbv zeta. fold k q u. split;[exact Nf|]. split;[clear - X;lia|]. exact (conj (conj L H) Cap). Qed.
Lemma cap_pinch n0 i : let n:=S n0 in level n mod 4=2 -> 2<=n -> lin3v14_face.capF n i (mP n).
Proof.
 intros n K4 N4. refine (lin3i18_cap.start_cap_level (S n) _ (S i) _). apply lin3v05_step.odd_two.
 replace (n+4) with (level n) by (unfold level;lia). exact K4.
Qed.
Lemma cap_fold n0 i : let n:=S n0 in level n mod 4=3 -> 2<=n -> lin3v14_face.capF n i (mF n).
Proof.
 intros n K4 N4. refine (lin3i18_cap.width_cap_level (S n) _ (S i) _).
 apply Nat.even_spec. unfold n,level in K4. exists (2*((S (S (S n0))+2)/4)).
 pose proof (Nat.div_mod (S (S (S n0))+2) 4 ltac:(lia)) as D1. clear - K4 D1. unfold n. lia.
Qed.
End lin3ex4_pass.

Module lin3w36_row.
Import lin3e657_gap lin3e41_tow lin3e9_unit lin3e39_inst lin3e525_tick lin3e257_budget lin3e729_slots lin3e93_sweep lin3e20_zone lin3e570_row lin3e729_caller.
Local Notation gapAt := lin3e657_gap.gapAt.
Local Opaque rowPrice returnFields.
Definition crossOf d r x : lin3e257_budget.fields :=
 let '(n,G,_,b):=returnFields d r x in (S n,sixGap (dP d),Some (hold (dP d) G (rowPrice d r x)),b).
Local Transparent lin3e570_row.rowPrice.
Lemma cross_shape d r x b U :
 let P:=dP d in let y:=rowPrice d r x in (y<=AP P)%Z -> forall n G,
 lin3e766_turn.spareRear d y G (runsB P b U)=
 trailRuns [gapAt d r (S x) (x/2)] (lin3e729_slots.slotRuns P (S n,sixGap P,Some (hold P G y),b) U).
Proof.
 intros P y Cap n G. subst P y. unfold lin3e766_turn.spareRear. cbv zeta. rewrite (proj2 (Z.leb_le _ _) Cap).
 unfold lin3e766_place.crossedRear,lin3e766_place.crossed,lin3e729_slots.slotRuns,hold,lin3e288_reserve.hold. cbv zeta.
 cbn [runsZ]. rewrite (lin3v18_second.price_gap d r x). reflexivity.
Qed.
Local Opaque lin3e570_row.rowPrice.
End lin3w36_row.

Module lin3xp0_room.
Import lin3e221_loop lin3e699_guard lin3e134_tok lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e35_kap lin3e92_crossz lin3e787_stop lin3e93_sweep
 lin3e220_choice.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lastTurn.
Section Room.
Variable n : nat.
Let k := level n.
Let q := lastTurn k.
Let j := firstIndex false (18+4*q).
Let d := (3+2*(q+2))%nat.
Hypothesis K7 : (6<=k)%nat.
Hypothesis Stop : lin3e787_stop.chooseStop k q=lin3e787_stop.CrossThree.
Let g := N.of_nat (countM k (j+2) (S (2+d))+3).
Theorem room_three : lin3v09_head.exactRoom k (j+2) (S d) g /\ p4 (P0K k)<=Z.of_N (lin3v21_three.leanGap k (j+2) (S d) g).
Proof.
 destruct (lin3w26_lean.three_low n K7 Stop) as (Lo & Up). destruct (lin3w26_lean.three_prices n K7) as (_ & Y2 & _ & Ex & Vh & _). cbv zeta in Y2.
 fold k q j d in Lo,Up,Y2,Ex,Vh. assert (K:(3<=k)%nat) by lia. unfold g. change (S (2+d)) with (2+S d)%nat.
 assert (Cap:capK k<=tokJ k (j+2) (2+S d)).
 { apply (proj2 (lin3e134_tok.cross_Y k K (j+2) (2+S d) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;unfold expOK in Ex;lia))). rewrite Y2.
   pose proof (lin3w02_s16gen.measured_pos k q). lia. }
 exact (lin3xt6_gap.room_any k (j+2) (S d) K Vh Cap ltac:(lia) ltac:(rewrite Y2;lia)).
Qed.
End Room.
End lin3xp0_room.

Module lin3xp0_read.
(* The band of CrossThree with a lean head, 15/4 < R <= 5 (R = X/(256*1021 y), X = 2^pK, y = measured k q); the reading: lin3xs4_more.lean_stop. leanBandX
   asks for the room in CrossThree's own closing gap (lin3f01_site.threeRoom); lean_strip derives it from the stop and R > 15/4 alone. *)
Import lin3e221_loop lin3r_rules lin3e699_guard lin3e220_choice lin3e368_origin lin3e36_res lin3e35_kap lin3e787_stop lin3f01_enter lin3e93_sweep.
Local Notation CrossThree := lin3e787_stop.CrossThree.
Local Opaque lastTurn trailIndex.
Definition leanBandX n : Prop :=
 let k:=level n in let q:=lastTurn k in let d:=3+2*(q+2) in let h:=18+4*q+2 in
 lin3f01_site.threeRoom n q /\ lin3v21_three.leanHead n h (S d) /\
 (p4 (P0K k)<=Z.of_N (lin3v21_three.leanGap k (i0K k+(trailIndex k h-2)) (S d)
    (N.of_nat (countM k (firstIndex false (18+4*q)+2) (S (2+d))+3))))%Z.
Theorem lean_strip n : let k:=level n in let q:=lastTurn k in
 6<=k -> lin3e787_stop.chooseStop k q=CrossThree -> (15*256*1021*lin3e699_pin.measured k q<4*2^lin3e83_law.pK k)%Z -> leanBandX n.
Proof.
 intros k q K7 Stop Edge.
 destruct (lin3xp0_room.room_three n K7 Stop) as (Ex & Lg).
 pose proof (lin3w26_lean.lean_head n K7 Stop Edge) as Lh.
 destruct (lin3w26_lean.three_prices n K7) as (_ & _ & _ & _ & _ & Ix).
 fold k q in Ex,Lg,Lh,Ix.
 assert (Ei:i0K k+(trailIndex k (18+4*q+2)-2)=firstIndex false (18+4*q)+2) by (clear - Ix;lia).
 unfold leanBandX. fold k q. cbv zeta. rewrite Ei.
 split;[|split;[exact Lh|exact Lg]].
 unfold lin3f01_site.threeRoom. cbv zeta. fold k. right.
 replace (S (S (18+4*q))) with (18+4*q+2) by (clear;lia). rewrite Ei. exact Ex.
Qed.
End lin3xp0_read.
