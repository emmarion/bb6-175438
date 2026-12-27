(* 2 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import b2_to_e25_far2 e110_to_h08_path e138_to_e758_atom e17_to_f74_low e184_to_e227_upper e185_to_e650_third e197_to_e213_contact
 e202_to_i05_turn e239_to_e506_start e246_to_i25_sizes e259_to_i38_budget e289_to_f80_f31_ten e30_to_e40_chk e318_to_e675_turn e319_to_zh1_entry
 e343_to_e695_law e39_to_e365_tight e39_to_w08_pow e409_to_h50_bridge e426_to_f44_endv e445_to_i49_final e476_to_e683_wake e491_to_e706_join
 e522_to_e566_weight e547_to_h17_limit e558_to_h89_step e565_to_exv_law e570_to_e617_path e585_to_e684_depth e586_to_e762_edge e601_to_zh2_arm
 e619_to_zh0_arrive e645_to_e665_all e648_to_x93_return e650_to_xv4_visit e687_to_x04_spent e714_to_x04_gap e734_to_i48_rear e734_to_x03_tape
 e735_to_xv5_poly e736_to_x05_slot e741_to_v11_wordall e742_to_v05_band e74_to_e84_seq e786_to_v10_fold f17_to_h93_rows i02_to_v14_face
 i03_to_zf0_contact x12_to_yb7_date xs7_to_xw4_visit xy4_to_zh5_dates xz1_to_zf0_level.
From L3 Require lin3zh3_start lin3zh7_word.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3zh6_ten.
(* Level 6: from the contact row paid at visit three to visit ten (lin3f47_edge.initial_row_v at the row profile k 0): row three's turn, with what the contact row holds *)
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e221_loop lin3e41_tow lin3e42_fast lin3e550_first lin3e570_row lin3e583_four lin3e584_plan lin3e584_row
 lin3e606_gate lin3e617_path lin3e619_join lin3e626_kind lin3e628_ratio lin3e636_base lin3e638_origin lin3e640_stop lin3e643_chain lin3e738_exact
 lin3e514_deficit lin3e555_age lin3e762_edge.
Local Opaque altitude profile amount firstPrice lin3e642_pay.visits_left dP Pnx.
Definition tenHold k (w:list lev) : Prop := exists s p v,stableSize s p (S (Pnx (dP (profile k 0)))) /\ payBand p (S (Pnx (dP (profile k 0)))) v /\
 atTen (profile k 0) (amount k 0) 3 v w /\ exactTen (profile k 0) (amount k 0) 3 w /\ lastPrices (profile k 0) (amount k 0) 3.
Lemma frame6 k : 6<=k -> length (lin3e650_pair.prefix2 k)=2 /\ named (lin3e650_pair.prefix2 k) (upstairs k) (ageBase k) /\
 due (lin3e650_pair.prefix2 k) 10 /\ exists x,firstPrice k x /\ clockAt (lin3e650_pair.prefix2 k) 10<=x.
Proof.
 intro K. pose proof (lin3e653_start.computed_second k K) as X. pose proof (lin3e653_start.computed_third k K) as Y.
 set (x:=lin3e653_start.horizonX k) in *. set (y:=lin3e653_start.horizonY k) in *.
 pose proof (proj2 (lin3e641_early.third_room6 k (k-6) x y ltac:(lia) X Y)) as V. change (lin3e642_pay.visits_left (k-6)<=lin3e565_tail.thirdLength y) in V.
 pose proof (lin3e642_pay.left_enough (k-6)) as L.
 assert (Y9:9<=y) by (unfold lin3e565_tail.thirdLength in V;pose proof (Nat.Div0.mul_div_le (y-9) 4);lia).
 pose proof (lin3e565_tail.third_tail y Y9) as Ty. pose proof (proj1 (proj2 Y)) as Yx.
 assert (X9:9<=x) by (unfold lin3e565_tail.thirdLength in Yx;pose proof (Nat.Div0.mul_div_le (x-9) 4);lia).
 pose proof (lin3e565_tail.third_tail x X9) as Tx.
 pose proof (lin3e601_four.first_links k x y (lin3e573_guard.nextHeight k+3) K X Y (le_n _)) as A.
 split;[reflexivity|]. split;[destruct (lin3e643_named.frame_named k K) as (N1 & N2 & N3 & N4 & N5 & N6 & _);exact (conj N1 (conj N2 (conj N3 (conj N4 (conj N5 (conj N6 I))))))|]. split.
 - split.
   + intros i H. change (i<=lin3e565_seed.thirdDate 10) in H. apply (lin3e642_call.link_paid _ _ _ (A 0 ltac:(lia))). change (i<=lin3e565_tail.thirdLength x). unfold lin3e565_seed.thirdDate in *. lia.
   + split;[|exact I]. intros i H. change (i<=10) in H. apply (lin3e642_call.link_paid _ _ _ (A 1 ltac:(lia))). change (i<=lin3e565_tail.thirdLength y). lia.
 - exists x. split;[exact X|]. change (lin3e565_seed.thirdDate (lin3e565_seed.thirdDate 10)<=x). unfold lin3e565_seed.thirdDate in *. lia.
Qed.
Lemma prices6 k : 6<=k -> lastPrices (profile k 0) (amount k 0) 3.
Proof.
 intro K. pose proof (lin3e648_initial.fourth_facts6 k (k-6) ltac:(lia)) as Fs.
 pose proof (lin3e648_rules.profile_rules k 0 _ _ _ 3 K ltac:(lia) Fs (fun _=>eq_refl)) as Rules.
 pose proof (lin3e644_transfer.provision_bounds k _ _ _ K (proj1 Fs) (proj1 Rules)) as G.
 pose proof (lin3e642_pay.left_enough (k-6)) as L. change (10<=S (lin3e641_seed.bound_age (k-6))) in L.
 assert (F:forall i,i<10 -> rowFund (profile k 0) (amount k 0) i).
 { intros i I. apply (proj1 (proj2 (proj2 Rules))). refine (Z.le_trans _ _ _ _ (proj2 G)).
   exact (lin3xw7_link.price_mono k 2 i (lin3e641_seed.bound_age (k-6)) K ltac:(lia) ltac:(lia)). }
 split;[|intros i I;exact (F i ltac:(lia))].
 exact (proj1 (proj2 (proj2 (proj2 Rules))) 0 (fun i I=>F i ltac:(lia))).
Qed.
Theorem ten6 n bare q rho c : let k:=level n in 6<=k -> lin3e565_tail.thirdLength (lin3e653_start.horizonY k)=10 -> lin3zh3_start.atPaid6 n bare q rho c ->
 exists w R digit dst,c -[tm]->+ dst /\ tenHold k w /\
  lin3e767_four.thirdStart n (runsZ (dP (profile k 0)) w R) dst /\ digit<4 /\
  let s:=nextKind (Swept bare) rho in let p:=nextSize (Swept bare) q (lin3zh0_arrive.e6 k) rho in let o:=S (Pnx (dP (profile k 0))) in
  stableSize s p o /\ suffix (nextKind s digit) (nextSize s p o digit)=den R 0inf.
Proof.
 intros k K H10 (D & digit & Len & Due & Size & Low & R & v & t & Tail & Pay & Slots & State). fold k in Size,Tail,Pay,Slots,State.
 destruct (frame6 k K) as (Ln & Nm & Du & x & X & Hx).
 pose proof (identify_pending _ _ _ _ _ _ _ _ _ (lin3e650_pair.prefix2 k) State (eq_trans Len (eq_sym Ln)) Nm (paid_prefix _ 3 10 ltac:(lia) Du)) as St2.
 destruct (lin3f47_edge.initial_row_v n (lin3e650_pair.prefix2 k) (profile k 0) (amount k 0) _ _ digit (k-1) c x K X Hx Du (regA_PL k 4 ltac:(lia)) (regA_PL k 5 ltac:(lia)) (prices6 k K)
   (conj Size (conj Low (ex_intro _ R (ex_intro _ v (ex_intro _ t (conj Tail (conj Pay (conj Slots St2)))))))))
  as (v1 & R1 & dst & w & Band & Sf & Run & End & Ten & Ex).
 exists w,R1,digit,dst. split;[exact Run|]. split;[do 3 eexists;exact (conj (proj1 Size) (conj Band (conj Ten (conj Ex (prices6 k K)))))|].
 split;[|exact (conj Low (conj (proj1 Size) Sf))].
 unfold lin3e767_four.thirdStart,lin3e650_root.callerState. fold k. rewrite H10.
 exact (lin3e666_tail.clock_flexible _ _ _ _ R1 10 w dst _ [] End eq_refl).
Qed.
End lin3zh6_ten.

Module lin3zh8_top.
(* Level 6, the end of the step: the contact row profile 6 0 met by the lower rows' front (F1 or FE) leaves level 7's entry at route zero (lin3v05_end.entW 2 0).
     Level 6's reserve is known: q6, bare false, digit 1, so the tail at the contact row is DeathTrain and after it PlainB whatever the last digit is: no frozen exit. *)
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e42_fast lin3e221_loop lin3e35_kap lin3e38_lvl lin3e570_row lin3e584_plan lin3e584_row
 lin3e626_kind lin3e628_ratio lin3e93_sweep lin3e714_train lin3e740_train lin3e740_test lin3e741_train lin3e687_row.
Local Opaque altitude profile amount P0K p4 lin3e714_train.limit.
Lemma pow6 : 3*P0K 6+11=23*4096.
Proof. exact (lin3v05_band.p0_pow 6 ltac:(lia)). Qed.
Lemma pl4 k : PL k 4=512*P0K k+1192. Proof. cbn [PL]. unfold Pnx,PK. lia. Qed.
Lemma pl5 k : PL k 5=2048*P0K k+4776. Proof. cbn [PL]. unfold Pnx,PK. lia. Qed.
Lemma sizes6 : exists p0 T, 3*p0+11=23*4096 /\ P0K 6=p0 /\ dP (profile 6 0)=T /\ T=512*p0+1192 /\ altitude 6 0+3*p0=2*T+1 /\
 P0K 7=4*p0+11 /\ dbAt 7 0+3*P0K 7+2=2048*P0K 7+4776 /\ altitude 7 1+3*P0K 7=2*(2048*P0K 7+4776)+2 /\ altitude 7 0+3*P0K 7=2*(512*P0K 7+1192)+1.
Proof.
 exists (P0K 6),(dP (profile 6 0)). split;[exact pow6|]. split;[reflexivity|]. split;[reflexivity|].
 split;[rewrite lin3e684_depth.price_at;exact (pl4 6)|]. split;[pose proof (lin3v05_band.alt_here 6 0) as D;lia|].
 split;[exact (lin3e212_short.next_scale 6 ltac:(lia))|].
 pose proof (lin3v05_band.db_closed 7 0) as A. pose proof (lin3v05_band.alt_closed 7 0) as B. pose proof (lin3v05_band.alt_here 7 0) as C.
 rewrite lin3e684_depth.price_at in A,B,C. change (4+1) with 5 in A,B. change (4+0) with 4 in C. rewrite pl5 in A,B. rewrite pl4 in C. lia.
Qed.
(* The contact row: lin3i48_rear.top_fullT and lin3zf0_top.top_fullE at the row profile k 0 *)
Lemma hold_row k w : 6<=k -> lin3zh6_ten.tenHold k w ->
 let P:=dP (profile k 0) in let C:=Pnx P in
 exists gs yy g u, w=(List.app gs [lin3e525_tick.sixGap P],Some yy,Some g)::lin3e572_start.singleton C u /\ 128<=P /\ lin3i13_top.topFacts P gs yy g /\
  lin3e737_ramp.smallFee P yy /\ lin3e723_intro.priceB P g /\ lin3e723_intro.residueB P g=3 /\ Forall (lin3h100_zone.between P P) gs /\
  lin3e739_pay.looseBand C (Z.to_N (u-lin3e227_upper.tollL C)).
Proof.
 intros K (s & p & v & St & Band & Ten & Ex & LP) P C.
 destruct (lin3f59_rows.profile_basic k 0 0 K ltac:(lia)) as (_ & R & A & M & _).
 assert (L:128<=dP (profile k 0)) by (pose proof (proj1 (proj1 R));lia).
 destruct (lin3i13_top.top_pin _ _ s p v w R A M L St Band Ten Ex LP) as (Ew & TF & LB).
 pose proof (lin3e735_train.original_prices _ _ 10 A ltac:(lia) (lin3e735_read.marker_room _ R M) (proj2 LP 9 ltac:(lia))) as Tg.
 pose proof (lin3f50_ten.ten_window _ _ A M LP) as Pay. pose proof (proj1 (proj2 A)) as M4.
 destruct (lin3e734_prices.from_previous _ _ 3 R M4 Pay) as ((FA & FR) & Pb & Rb). change (3+4) with 7 in FA,FR,Pb,Rb.
 pose proof (lin3e737_size.small_charge _ _ _ R M4 (Pay 8 ltac:(lia)) (Pay 9 ltac:(lia))) as SC.
 do 4 eexists. split;[exact Ew|]. split;[exact L|]. split;[exact TF|]. split;[split;[split;[exact (proj1 FA)|exact SC]|exact FR]|]. split;[exact Pb|]. split;[exact Rb|]. split;[|exact LB].
 exact (Forall_impl _ (fun g H=>lin3h100_tail.tagged_between _ g H) (proj2 Tg)).
Qed.
Lemma rear_hold (r:Z) M n k w (R:list run) q b fl (c:Q*tape) : let T:=dP (profile k 0) in let Cc:=Pnx T in
 6<=k -> (1<=r<=1000)%Z -> lin3zh6_ten.tenHold k w -> fl<>lin3f27_link.FV -> 2*T+1<=q<=16*T ->
 lin3i44_tape.atGM M (S n) r T (fl,b) q (runsZ T w R) c ->
 exists dst bb q1,q<=q1+1 /\ q1<=q /\ c -[tm]->* dst /\
  lin3i03_meter.metAt M (S n) (fun s=>lin3e727_six.funding (r+3) false (PEof Cc) (q1+5+3*T+9+Cc+3) bb s) (den R) dst.
Proof.
 intros T Cc K Rr H Nf Q At. destruct (hold_row k w K H) as (gs & yy & g & uu & Ew & L128 & TF & Yb & Pb & Rb & Gs & LB).
 fold T in Ew,L128,TF,Yb,Pb,Rb,Gs,LB. fold Cc in Ew,LB. subst w. destruct TF as (Len & _ & Yb1 & Yr & Chk & Wb & Wr).
 assert (T5:1001<=T) by (unfold T;rewrite lin3e684_depth.price_at;change (4+0) with 4;rewrite pl4;pose proof (lin3v05_band.p0_pow k ltac:(lia)) as P1;pose proof (Nat.pow_le_mono_r 4 6 k ltac:(lia) K) as P2;change (4^6) with 4096 in P2;lia).
 assert (Ro:forall q1,2*T<=q1<=16*T -> q1+5+3*T+12<=lin3e714_train.limit T /\ lin3v11_loose.looseRoomG (r+2) Cc (q1+5+3*T+9)).
 { intros q1 Q1. pose proof (lin3v05_end.limit_lin T 2 ltac:(lia)) as L1. pose proof (lin3v05_end.limit_lin (Pnx T) 1 ltac:(unfold Pnx;clear;lia)) as L2.
   unfold lin3v11_loose.looseRoomG,Cc. unfold Pnx in *. repeat split;lia. }
 destruct fl;[| |exfalso;exact (Nf eq_refl)].
 - destruct q as [|q];[exfalso;lia|]. destruct (Ro q ltac:(lia)) as (U & Room).
   assert (Ch:lin3e39_sz.ChSz T) by (unfold T;rewrite lin3e684_depth.price_at;apply lin3e39_sz.chPL;lia).
   destruct (lin3zf0_contact.met_top_rearE M (S n) r T gs yy g uu R c (S q) b ltac:(lia) ltac:(lia) L128 Ch Gs Yb Pb Rb ltac:(lia)
     ltac:(rewrite Len;unfold lin3e737_ramp.halfP;lia) ltac:(rewrite Len;lia) ltac:(rewrite Len;replace (S q+5+3*T+8) with (q+5+3*T+9) by lia;exact Room) LB At) as (dst & Run & Rear).
   cbv zeta in Rear. rewrite Len in Rear. fold Cc in Rear. replace (r+2+1)%Z with (r+3)%Z in Rear by lia. replace (S q+5+3*T+8) with (q+5+3*T+9) in Rear by lia.
   exists dst. eexists. exists q. split;[lia|]. split;[lia|]. exact (conj Run Rear).
 - destruct (Ro q ltac:(lia)) as (U & Room).
   assert (R0:lin3f10_guard.rOK r) by (unfold lin3f10_guard.rOK;lia). assert (R2:lin3f10_guard.rOK (r+2)) by (unfold lin3f10_guard.rOK;lia).
   destruct (lin3v11_zone.met_top_rearG M (S n) r T gs yy g uu R c q b R0 R2 L128 Gs Yb1 (or_introl Yr) Chk Wb Wr ltac:(lia)
     ltac:(rewrite Len;lia) ltac:(rewrite Len;exact U) ltac:(rewrite Len;exact Room) LB At) as (dst & Run & Rear).
   cbv zeta in Rear. rewrite Len in Rear. fold Cc in Rear. replace (r+2+1)%Z with (r+3)%Z in Rear by lia.
   exists dst. eexists. exists q. split;[lia|]. split;[lia|]. exact (conj Run Rear).
Qed.
Local Notation q6 := lin3zh1_entry.q6.
Definition topOK6 n (X:list run) : Prop := forall M q b fl (e:Q*tape),fl<>lin3f27_link.FV -> 2*dP (profile 6 0)+1<=q<=16*dP (profile 6 0) -> (M<=p4 (altitude 7 1-7))%Z -> c0 -[tm]->+ e ->
 lin3i44_tape.atGM M (S n) 12 (dP (profile 6 0)) (fl,b) q X e -> exists dst,e -[tm]->+ dst /\ lin3v05_end.entW n 0 dst.
Lemma credit3 e : 8*P0K 7+20+10+16<=e -> paidEnd 3 e.
Proof.
 intro H. unfold paidEnd. rewrite lin3e93_sweep.p4_eq.
 pose proof lin3e742_level.eighth_top as E4. pose proof (lin3e84_seq.lp_S 3) as E3. pose proof lin3e742_level.eighth_scale as P8. rewrite (lin3e212_short.next_scale 7 ltac:(lia)) in P8.
 refine (Z.le_trans _ _ _ (lin3e742_level.credit_limit 3 (Z.of_nat (8*P0K 7+20)) _ _ _) _);change (S (S 3)+2) with 7;[lia|lia|lia|].
 clear - H. apply Z.pow_le_mono_r;lia.
Qed.
Lemma holds7 u : altitude 7 0+20<=u -> lin3zh7_word.holds 3 u.
Proof.
 intro H. change (altitude 7 0) with (lin3e573_guard.nextHeight 7) in H. destruct (lin3e596_reserve.reserve_prices 7) as [A B].
 pose proof (lin3e373_cost.jump_formula 7) as J. fold (lin3e476_step.jump_at 7) in J. pose proof (lin3e371_tower.tower_formula 7) as Tw.
 assert (P:23<=P0K 7) by (rewrite (lin3e212_short.next_scale 6 ltac:(lia));pose proof pow6;lia).
 unfold lin3zh7_word.holds,lin3e502_close.reserve_fits,lin3e476_step.reserve_at. change (level 3) with 7. repeat split;lia.
Qed.
Lemma top_arith (p0 T p1 d7 a7 h7 a6 u q1 qf pp:nat) : 3*p0+11=23*4096 -> T=512*p0+1192 -> a6+3*p0=2*T+1 -> p1=4*p0+11 -> d7+3*p1+2=2048*p1+4776 -> a7+3*p1=2*(2048*p1+4776)+2 -> h7+3*p1=2*(512*p1+1192)+1 ->
 (Z.of_nat u=16411559)%Z -> pp=u+a6+(4*T+8)+2 -> 2*T<=q1<=16*T -> qf=q1+7*T+25 ->
 qf+16<=a7 /\ 128<=pp /\ pp+2<=2*(4*T+8)+4 /\ 64<=qf /\ qf+pp+5<=16*(4*pp) /\ 8*p1+46<=qf+pp+4 /\ h7+20<=qf+pp+4 /\ 2*(4*T+8)+4+8<=a7 /\ qf+pp+4+5<=a7 /\ d7+20<=qf+pp+4.
Proof. intros. repeat split;lia. Qed.
Theorem top6 n w (R:list run) digit : level n=6 -> lin3zh6_ten.tenHold 6 w ->
 suffix (nextKind (nextKind (Swept false) 1) digit) (nextSize (nextKind (Swept false) 1) (nextSize (Swept false) q6 (lin3zh0_arrive.e6 6) 1) (S (Pnx (dP (profile 6 0)))) digit)=den R 0inf ->
 topOK6 n (runsZ (dP (profile 6 0)) w R).
Proof.
 intros Hn H Sf M q b fl e Nf Q Cap Start At. assert (N2:n=2) by (unfold level in Hn;lia). subst n.
 destruct (rear_hold 12 M 2 6 w R q b fl e (le_n _) ltac:(lia) H Nf Q At) as (mid & bb & q1 & Q1 & Q1' & Run & Rear).
 change (nextKind (nextKind (Swept false) 1) digit) with PlainB in Sf.
 change (lin3zh0_arrive.e6 6) with (altitude 6 0) in Sf.
 set (pp:=nextSize (nextKind (Swept false) 1) (nextSize (Swept false) q6 (altitude 6 0) 1) (S (Pnx (dP (profile 6 0)))) digit) in Sf.
 pose proof lin3zh1_entry.width6 as W6.
 assert (Ep:pp+2=3+(S (q6-2+altitude 6 0)+S (S (Pnx (dP (profile 6 0)))))) by (unfold pp;cbn [lin3e476_step.far_plain nextKind nextSize Nat.eqb lin3e605_split.farSize];unfold lin3e366_train.sizeD,lin3e233_train.z3;lia).
 clearbody pp. destruct sizes6 as (p0 & T & S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9).
 assert (Ep2:pp=q6+altitude 6 0+(4*T+8)+2) by (rewrite S3 in Ep;unfold Pnx in Ep;clear - Ep W6;lia). clear Ep.
 rewrite S3 in Rear,Q. set (qf:=q1+5+3*T+9+Pnx T+3) in Rear. assert (Eq:qf=q1+7*T+25) by (unfold qf,Pnx;clear;lia). clearbody qf.
 destruct (top_arith p0 T _ _ _ _ _ _ q1 qf pp S1 S4 S5 S6 S7 S8 S9 W6 Ep2 ltac:(clear - Q Q1 Q1';lia) Eq) as (E7 & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9).
 pose proof (lin3v05_end.limit_lin pp 4 ltac:(clear - A1;lia)) as Lim.
 pose proof (lin3i44_rear.met_releaseR (12+3) _ M 3 (PEof (Pnx T)) qf bb R mid ltac:(clear;lia) E7 Cap Rear) as MR.
 assert (Af:lin3e690_price.affordable 7 0 true (bareEnd qf pp)) by (apply lin3v05_band.inner_closed;unfold bareEnd;clear - A8 A9;lia).
 destruct (lin3zh7_word.word_zero (12+3) 3 (PEof (Pnx T)) qf pp bb R mid ltac:(clear;lia) (le_n _)) as (dst & T0 & I & Run2 & W).
 - unfold trainRoom,PEof,Pnx. clear - A1 A2 A3 A4 Lim. repeat split;lia.
 - apply credit3. unfold bareEnd. clear - A5. lia.
 - apply holds7. unfold bareEnd. exact A6.
 - exact (progress_evstep_trans _ _ _ _ Start Run).
 - exact Sf.
 - exact (le_n _).
 - unfold PEof,Pnx. exact A7.
 - exact A8.
 - exact Af.
 - exact MR.
 - exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run Run2)|]. left. do 4 eexists. split;[|exact W]. exact Af.
Qed.
End lin3zh8_top.
