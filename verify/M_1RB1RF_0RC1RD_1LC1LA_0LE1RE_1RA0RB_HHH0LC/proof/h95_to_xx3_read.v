(* 33 former files, each a module of its old name. *)
From L3 Require lin3v04_pass.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require TM.
From L3 Require Import b2_to_s3_walk c5_to_xv5_slot d0_to_e18_cycle d25_to_s5_absorb e108_to_xv8_fall e111_conv_to_int e121_to_e202_path e122_to_i44_rear
 e131_to_f79_base e134_to_i06_rear e137_to_e293_walk e15_to_e17_bval e17_to_e54_endl e206_to_e482_bill e206_to_e618_low e20_to_xh4_ser e210_to_e690_price
 e21_to_e196_balance e221_to_e308_gate e225_to_e226_exit e227_to_e373_lift e235_to_x75_room e237_to_xx0_contact e242_to_f44_endv e270_to_e615_leaf
 e27_to_e38_up e306_to_e534_residue e311_to_e525_entry e318_to_i23_rows e326_to_e326_convert e331_to_e709_stage e33_to_e509_amount e35_to_e702_origin
 e37_to_e127_toti e38_to_e239_charge e38_to_e38_fin e39_to_w48_pow e415_to_e415_join e445_to_i49_final e448_to_e450_trail e450_to_xw2_fold e478_to_e478_gen
 e488_to_e607_rise e494_to_h10_route e495_to_e498_short e556_to_i44_tape e573_to_e601_four e702_to_xd9_head e702_to_xu6_ser e708_to_v21_tight e724_to_xv5_poly
 e726_to_xu2_inst e74_to_e96_ind e83_to_e105_model e84_to_e734_frozen e89_to_e493_accept e89_to_e701_range e9_to_e16_pi ex4_to_xp0_read exi_to_xt2_walk
 exi_to_xx3_fit exv_to_exv_law exv_to_zg_exit f01_to_xw2_walk f10_to_f10_stage f80_to_xv9_deep h90_to_h90_root h96_to_xt6_three i38_to_x03_budget r_to_t_count
 v06_to_x47_face xm9_to_xs8_wroute.
From L3 Require lin3i43_mass.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation APz := lin3e9_unit.AP.

Module lin3x07_four.
Import Znumtheory Zpow_facts lin3e35_kap lin3e221_loop lin3e227_relay lin3h05_origin lin3e137_cnt.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Section Four.
Variable (n:nat).
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation kk := (lin3h05_origin.pairsO true QL).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true QL)))).
Local Notation hh := (S (S (S (S kk)))).
Local Notation u4 := (lin3h94_tail.turnsLeftO true (S n) (S (S (S (S kk))))).
Definition qeLift : nat := PK ka+4+u4*(PK ka+3)+S (S dd).
Lemma turns_four : ka mod 4=1 -> 9<=ka -> 4<=u4.
Proof.
 intros Irr K9.
 destruct (lin3v20_room.stop_room n Irr ltac:(lia)) as (_ & Lc & _ & Room2 & _).
 destruct (lin3v20_room.line_room n Irr ltac:(lia)) as (R1 & _). cbv zeta in R1.
 destruct (lin3v20_room.left_irr n Irr) as (Ev & _).
 assert (Cn:cntA (S n) true=lin3e137_cnt.kL (S n)-1) by (unfold cntA;rewrite Ev;reflexivity).
 assert (Ek:kk=16+4*QL) by (unfold lin3h05_origin.pairsO;cbn [lin3e368_origin.origin];clear;lia).
 destruct (lin3h94_tail.turns_specO true (S n) hh ltac:(clear - Room2;lia)) as (_ & E). rewrite Lc in E.
 clear - E R1 Cn Ek. lia.
Qed.
End Four.
End lin3x07_four.

Module lin3x28_fsite.
Import lin3xh4_ser lin3r_rules lin3b2_rle lin3e93_sweep lin3h05_origin lin3e787_stop lin3e787_after lin3e221_loop lin3e223_place lin3e223_token lin3e227_relay
 lin3h94_tail lin3f01_enter lin3e137_cnt lin3e35_kap lin3e83_law lin3e36_res lin3e36_resK lin3e96_ind lin3e368_origin lin3e37_lean lin3e220_choice.
Local Opaque upperP.
Definition fullBandO n o Q :=
 let ka:=level n in let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 (15*lin3e701_range.deficit ka (j+2) (2+S d)<=352*4^Z.of_nat (PK ka))%Z.
Definition fullPrice ka (g cr:N) :=
 let p:=2*PK ka+3 in
 lin3e105_skel.rN g=3 /\ (Z.of_N g<=64*p4 (upperP ka))%Z /\ lin3e51_wakef.bchk p cr=true /\
 (p4 (upperP ka)<=Z.of_N (cr-lin3e51_wakef.bneed p)<=64*p4 (upperP ka))%Z /\
 lin3e105_skel.rN (cr-lin3e51_wakef.bneed p)=3.
Theorem tail_fullO o n Fb Q (Rr:list run) c :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S k) in let a:=trailIndexO ka o h in
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA (S n) o -> 2*k+12<=cntA (S n) o ->
 fitsK ka (pairBase ka o k+10) ->
 stopSpec ka j d MergeTwo -> fullBandO n o Q ->
 lin3i39_tail.beforeShiftO o n Fb Q (den Rr 0inf) c ->
 exists g cr Rt dst,c -[tm]->+ dst /\
  (L6K ka<=g)%N /\ den Rt 0inf=lin3e136_foldv.itemV (lin3e731_render.Bword (PK ka) cr) (den Rr 0inf) /\
  tailAtO o n (Lres (S n) Fb) h a (S d) g Rt dst /\ fullPrice ka g cr.
Proof.
 intros ka k j d h a L Count Room2 F Test Band Bf.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (lin3v20_arrive.stop_arrival o n Fb Q Rr MergeTwo c L Room2 F Test (proj1 Test) Bf) as (A & s & x & mid2 & Path0 & C & Bound & After & Ej).
 fold ka k j d in A,C,Bound,After,Ej. set (w:=lowerGap ka j d (bigToken s x)) in *.
 cbv beta iota zeta delta [afterFirst] in After. fold ka in After. rewrite Ej in After. fold j w in After.
 destruct After as (Data & ->). destruct Test as (One & Two & NoPay).
 destruct (merge_series o n Q false L Room2 Two NoPay) as ((A4 & X & Ex & P2 & Ei) & (V2 & _) & _).
 cbv beta iota zeta delta [mergeHead mergeAge mergeIndex] in A4,X,Ex,P2,Ei,V2.
 fold ka k j d in A4,X,Ex,P2,Ei,V2. fold h in A4,X,Ex,P2,Ei. fold a in A4,X,Ex,P2,Ei.
 assert (Ea:a<=pairBase ka o k+10) by (unfold pairBase;rewrite Ej;lia).
 destruct (lin3e450_trail.full_truncated ka (pairBase ka o k+10) a (j+2) (S d) w
   (restAt ka o (cntA (S n) o) (S (S k)) (Lres (S n) Fb)) Rr K F ltac:(clear - A4 Ea a k ka;lia) ltac:(clear - A4 Ei a j ka;lia) ltac:(clear - d;lia)
   V2 Two (lin3v04_base.base_merge ka (j+2) (S d) K V2 Data Band) Data Bound) as (Pay & _ & Rt & H & Path & Start).
 assert (N:2*h+4<=cntA (S n) o) by (unfold h;lia).
 assert (Pos:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;(clear - ka;lia)).
 assert (Price:(2^pK ka<=1280*Yq ka (i0K ka+(a-2)) (2+S d))%Z) by (clear - A4 P2 Pos a d ka;lia).
 pose proof (lin3h96_stop.stop_fits o n h (S d) A4 X N ltac:(clear;lia) Ex P2) as Fits.
 destruct (lin3v09_head.cross_core o n (Lres (S n) Fb) h a (S d) _ Rt _ A4 ltac:(lia) X N Ex Price (or_introl Fits) Pay Start)
   as (dst & Run & End).
 pose proof (lin3v08_bill.full_price _ _ _ _ _ _ _ K A C One Two) as Prices.
 exists (N.of_nat (countM ka (j+2) (2+S d)+3)),(N.of_nat (residueM ka (j+2) (2+S d) w)),Rt,dst.
 split.
 { exact (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ Path0 Path) Run). }
 split;[exact Pay|]. split.
 { rewrite <-H. rewrite <-lin3f15_child.older_item,lin3f01_enter.older_runs. reflexivity. }
 split;[exact End|].
 exact Prices.
Qed.
End lin3x28_fsite.

Module lin3x28_ftrail.
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e368_origin lin3e36_res lin3e35_kap lin3e96_ind lin3f10_guard
 lin3f11_walk lin3e707_token lin3e223_place lin3e93_sweep lin3i03_meter lin3h94_tail lin3h94_fold lin3e731_render lin3e136_foldv lin3e51_wakef.
Local Notation rN := lin3e105_skel.rN.
Theorem full_exitO o n Fb h a t g cr R (Rr:list run) src :
 let k:=level n in let m:=S n in let u:=turnsLeftO o m h in let b:=Nat.even u in let p:=2*PK k+3 in
 Nat.even m=true -> leftCountO o m=1 -> 3<=k ->
 firstIndex o h=i0K k+a -> 2*h+4<=cntA m o ->
 seriesW k g t (tailSeedO o m+1) u (trlO k (i0K k+(a-2)) t g [] (finalPlanO o n h)) ->
 2*t+2*u<=cntA m o+2 -> 4<=u ->
 (L6K k<=g)%N -> rN g=3 -> (Z.of_N g<=64*p4 (upperP k))%Z ->
 bchk p cr=true -> (p4 (upperP k)<=Z.of_N (cr-bneed p)<=64*p4 (upperP k))%Z -> rN (cr-bneed p)=3 ->
 den R 0inf=itemV (Bword (PK k) cr) (den Rr 0inf) ->
 tailAtO o n (Lres m Fb) h a t g R src ->
 exists dst,src -[tm]->+ dst /\
  metAt (lin3e395_band.initial_width m Fb) m
   (lin3v04_pass.mergedR (p4 (upperP k)) b (3*PK k+10+u*(PK k+3)+t) 3) (den Rr) dst.
Proof.
 intros k m u b p Ev One K Xa N0 Ser Sm U4 Pay Rg Cg Bc (Clo & Chi) Rs H At.
 pose proof (lin3h96_series.count_smallO o n) as Cs. fold m k in Cs.
 assert (Ts:tailSeedO o m=2) by (unfold tailSeedO;rewrite Ev,One;reflexivity).
 rewrite Ts in Ser. pose proof (proj1 (proj1 (last_gap k K))) as Glo.
 destruct (large_scale k K) as (Big & _).
 refine (lin3x07_ffold.fold_openO o n Ev One Fb h a t g R _ Rr Xa N0 _ src At).
 intros d0 D0.
 destruct (lin3xs8_wcore.wide_olderX 8 k 1 false (PK k+7) (2+1) u t g cr _ d0
   (le_n 1) ltac:(discriminate) ltac:(unfold rOK;lia) ltac:(unfold rOK;lia)
   K Ser ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold PK;lia) ltac:(lia) Rg Bc (conj Clo Chi) D0)
   as (obj & len & e & Step & M & Eq).
 exists obj,len,e. split;[exact Step|]. split;[|exact (Eq R Rr H)].
 fold p in M. rewrite Rs in M. change (lin3e709_walk.lastSide false u) with b in M.
 replace (3*PK k+10+u*(PK k+3)+t) with (PK k+7+u*(PK k+3)+t-(2+1)+p+3+(if b then 1-1 else 0))
   by (unfold p;destruct b;lia). exact M.
Qed.
End lin3x28_ftrail.

Module lin3x28_full.
Import lin3xh4_ser lin3e83_law Znumtheory Zpow_facts lin3e92_inv lin3e35_kap lin3e221_loop lin3e227_relay lin3h05_origin lin3e137_cnt.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
Section Full.
Variable (n:nat).
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation kk := (lin3h05_origin.pairsO true QL).
Local Notation jj := (lin3e227_relay.nextEight (lin3h05_origin.indexO true QL+8)).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true QL)))).
Local Notation hh := (S (S kk)).
Local Notation u2 := (lin3h94_tail.turnsLeftO true (S n) (S (S kk))).
Definition frontFull : lin3f27_link.front := if Nat.even u2 then lin3f27_link.FV else lin3f27_link.F1.
Definition qeFull : nat := 3*PK ka+9+u2*(PK ka+3)+S dd+(if Nat.even u2 then 0 else 1).
Definition twoFull : Prop :=
 lin3e221_blocks.enables ka jj dd /\ lin3e221_blocks.enables ka (jj+2) (S dd) /\
 (75*Yq ka (jj+2) (2+S dd)<11*2^pK ka)%Z /\ (2^pK ka<=160*Yq ka (jj+2) (2+S dd))%Z.
Lemma raw_full : qeFull+lin3x03_tape.slack frontFull=3*PK ka+10+u2*(PK ka+3)+S dd.
Proof. unfold qeFull,frontFull. destruct (Nat.even u2);cbn [lin3x03_tape.slack];generalize (u2*(PK ka+3));clear;intro;lia. Qed.
Lemma full_bandO : 7<=ka -> lin3h05_origin.first_dateO true ka<=QL -> twoFull -> lin3x28_fsite.fullBandO n true QL.
Proof.
 intros K FD (_ & _ & Lo & _). unfold lin3x28_fsite.fullBandO. cbv zeta.
 pose proof (lin3e308_test.four_valid _ _ _ (lin3v20_tail4.large_line true n QL FD) (jj+2) (S dd) ltac:(clear;lia)) as V.
 pose proof (lin3e92_inv.valOKh_exp ka ltac:(clear - K;lia) _ _ V) as E.
 exact (proj2 (lin3e134_tok.Price.full_or_short ka (jj+2) (2+S dd) ltac:(clear - K;lia) ltac:(clear;lia) E) Lo).
Qed.
Lemma full_spec : 7<=ka -> lin3h05_origin.first_dateO true ka<=QL -> twoFull ->
 lin3e787_stop.stopSpec ka jj dd lin3e787_stop.MergeTwo.
Proof.
 intros K FD (A & B & _ & Hi). cbv beta iota zeta delta [lin3e787_stop.stopSpec].
 split;[exact A|]. split;[exact B|]. intro M.
 pose proof (lin3e308_test.four_valid _ _ _ (lin3v20_tail4.large_line true n QL FD) (jj+2) (S dd) ltac:(clear;lia)) as V.
 pose proof (proj1 (lin3e308_gate.merge_amount ka (jj+2) (S dd) ltac:(clear - K;lia) V) M) as P.
 unfold lin3e308_gate.amount in P. clear - P Hi. lia.
Qed.
Theorem pass_fullF : ka mod 4=1 -> 9<=ka -> lin3h05_origin.first_dateO true ka<=QL -> twoFull ->
 lin3x07_site.passF n (wid n) frontFull qeFull.
Proof.
 intros Irr K9 FD B FbN Rr c Bs.
 assert (K:7<=ka) by (clear - K9;lia).
 destruct (lin3v20_room.stop_room n Irr ltac:(lia)) as (Ev & Lc & Count & Room2 & Fit & U4 & _).
 pose proof (full_spec K FD B) as Test.
 destruct (lin3x28_fsite.tail_fullO true n FbN QL Rr c FD Count Room2 Fit Test (full_bandO K FD B) Bs)
   as (g & cr & Rt & mid & Run & Pay & H & At & (Rg & Cg & Bc & Cr & Rs)).
 pose proof (proj1 (proj2 Test)) as Two.
 pose proof (proj2 (proj2 Test)) as NoPay.
 destruct (merge_series true n QL false FD Room2 Two NoPay) as ((_ & Xa & _) & _ & Trail).
 destruct (Trail g Pay) as (Ser & Sm).
 assert (N0:2*hh+4<=cntA (S n) true) by (clear - Room2;lia).
 assert (U2:4<=u2).
 { destruct (lin3h94_tail.turns_specO true (S n) hh N0) as (_ & L2).
   destruct (lin3h94_tail.turns_specO true (S n) (S hh) ltac:(clear - Room2;lia)) as (_ & L3).
   rewrite Lc in L2,L3. clear - L2 L3 U4. lia. }
 destruct (lin3x28_ftrail.full_exitO true n FbN hh _ (S dd) g cr Rt Rr mid Ev Lc ltac:(clear - K;lia) Xa N0 Ser
   Sm U2 Pay Rg Cg Bc Cr Rs H At) as (dst & Run2 & Md).
 exists dst. exists 3. split;[exact (progress_trans _ _ _ _ Run Run2)|]. split;[left;reflexivity|].
 rewrite raw_full. unfold frontFull. revert Md. unfold lin3v04_pass.mergedR.
 destruct (Nat.even u2);intro Md;exact Md.
Qed.
End Full.
End lin3x28_full.

Module lin3x31_line.
(* The full exit and the front of an empty root. *)
Import Individual62.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation qeShort := lin3x07_short.qeShort.
Lemma qe_near n : qeShort n<=lin3x28_full.qeFull n<=qeShort n+8.
Proof. unfold lin3x07_short.qeShort,lin3x28_full.qeFull. destruct (Nat.even _);lia. Qed.
Definition emptyFront (t0:nat) : lin3f27_link.front := if t0=?0 then FV else F1.
End lin3x31_line.

Module lin3h98_mass.
Import lin3e9_unit lin3e27_geo lin3e35_kap lin3e38_k2 lin3e38_fin lin3e83_law lin3e223_place lin3e257_measured lin3e259_index lin3e309_factors
 lin3e547_product lin3e555_order lin3e573_order lin3e697_mass lin3h15_base lin3h15_e504_hist lin3h68_root.
Local Open Scope Z_scope.
Local Notation dueL b k Q := (@lin3h15_e504_hist.due b k Q).
Local Notation rootVal b k u j := (lin3e573_order.valueAt (lowD k 3) (dueL b k 0%nat) u j).
Local Opaque lin3e573_order.valueAt lin3h15_e504_hist.due Z.of_nat N.of_nat lin3e27_geo.vL lin3e27_geo.lam2 lin3e223_place.upperP.
Lemma root_mass (b:Line) k u j : (5<=k)%nat -> (j<=u)%nat ->
 vL lam2 (kap2K k) (rootVal b k u j)=gainAt lam2 u j*startMassL b k.
Proof.
 intros K J. destruct (lin3h70_root.bottom_readyL b k (ltac:(lia))) as [V _].
 pose proof (lin3e573_order.mass_mark (lowD k 3) (dueL b k 0%nat) u j (proj1 V) J) as H.
 unfold lin3e573_order.capital in H. unfold startMassL. exact H.
Qed.
Local Transparent Z.of_nat N.of_nat lin3e27_geo.vL lin3e27_geo.lam2 lin3e223_place.upperP.
Lemma vl_le kap x y : vL lam2 kap x<=vL lam2 kap y -> x<=y.
Proof. unfold vL,lam2. lia. Qed.
Theorem limit_under (b:Line) k Q j : (5<=k)%nat -> limitL b k Q -> (j<=markerAt 2 Q)%nat ->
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
 destruct (lin3h70_root.bottom_readyL b k (ltac:(lia))) as [_ (_ & _ & _ & D & _)].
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
 unfold seedLo,seedHi,unit0. cbv zeta. rewrite (lin3h78_sharp.start_form ka (lin3r_rules.le_4_6 _ K)).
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
Local Opaque Yq.
Lemma below_arith G sL s U w khi C6 :
 0<=G -> 0<=U -> s=16336*sL -> s<=khi*U -> G*khi<=C6*16336*w -> G*sL<=C6*(U*w).
Proof.
 intros PG PU ES S1 B. subst s.
 assert (A1:G*(16336*sL)<=G*(khi*U)) by (apply Z.mul_le_mono_nonneg_l;assumption).
 assert (A2:G*khi*U<=C6*16336*w*U) by (apply Z.mul_le_mono_nonneg_r;assumption).
 lia.
Qed.
End lin3h98_mass.

Module lin3x14_root.
Import lin3e27_geo lin3e38_sz lin3e38_lvl lin3e38_k2 lin3e223_place lin3e257_measured lin3e305_room lin3e309_factors lin3e547_product lin3e555_order
 lin3e573_order lin3h15_e504_hist lin3h68_root.
Local Open Scope Z_scope.
Local Notation dueL := (@lin3h15_e504_hist.due true).
Local Notation valueAt := lin3e573_order.valueAt.
Local Opaque startMass.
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
 apply (lin3h98_mass.vl_le (kap2K k)). rewrite (lin3h98_mass.root_mass true k u 0 ltac:(lia) (Nat.le_0_l _)).
 assert (G:gainAt lam2 u 0=lam2^Z.of_nat u).
 { unfold gainAt. rewrite Nat.sub_0_r. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r. apply Z.mul_1_l. }
 rewrite G. clear G. apply (close_sharp k _ K6).
 pose proof (mass_scale true k (lin3r_rules.le_4_6 _ K6)) as ES. unfold seedFactor in ES.
 pose proof (proj2 (lin3h98_mass.start_bracket k K6 B9)) as S1.
 pose proof (lin3h98_mass.unit0_nonneg k) as PU.
 assert (PG:0<=lam2^Z.of_nat u) by (apply Z.pow_nonneg;exact lin3i43_mass.lam_pos).
 revert ES S1 Bk PU PG.
 generalize (lin3h98_mass.unit0 k) (base_power k) (startMass k) (startMassL true k) (lin3h98_mass.seedHi k) (lam2^Z.of_nat u).
 intros U w s sL khi G1 ES S1 Bk PU PG.
 exact (lin3h98_mass.below_arith G1 sL s U w khi ((lam2-1)*8283750) PG PU ES S1 Bk).
Qed.
End lin3x14_root.

Module lin3xb4_cap.
Import lin3e20_zone lin3e699_pin lin3e27_geo lin3e35_kap lin3e38_sz lin3e38_k2 lin3e39_inst lin3e41_tow lin3e83_law lin3e223_place lin3e227_upper
 lin3e257_measured lin3e555_order lin3e573_order lin3e93_sweep lin3i04_start lin3e547_product lin3e309_factors lin3w13_rootg.
Local Open Scope Z_scope.
Local Opaque limitMass base_power kap2K pK N1 N2 lin3h15_e504_hist.due upperP vL lowD tollL.
Local Notation dueL k := (@lin3h15_e504_hist.due true k 0%nat).
Lemma plain_rootL k : (5<=k)%nat -> lin3e725_tag.plainRow (lowD k 3) (dueL k).
Proof.
 intro K. destruct (lin3h70_root.bottom_readyL true k K) as [V A].
 split;[exact V|]. split.
 - change (dP (lowD k 3)) with (Pnx (PK k)). apply Nat.mod_divide;[lia|]. exists (PK k+2)%nat. unfold Pnx. lia.
 - intro x. change (dlam (lowD k 3)) with (lamT 0). change (dkap (lowD k 3)) with (kapT k 0).
   exact (lin3e735_plain.tier_residue k 0 (PeanoNat.Nat.lt_le_incl 4 _ K) x).
Qed.
Definition fee_okL (e:Z) : bool := (lam2+256*16336)*lin3i04_start.N1<=?(256*16336)*(lin3i04_start.N2*(e*lam2))*lam2.
Lemma fee_constL : fee_okL 40960=true. Proof. vm_compute. reflexivity. Qed.
Lemma fee_algc c l y n1 n2 e g b : 0<c -> 0<l -> 0<=y -> 0<=n1 -> 0<=n2 -> 0<=e -> l<=g -> (l+c)*n1<=c*(n2*(e*l))*l -> e*(l*g*y)<=b -> (g+c)*y*n1<=c*(n2*b).
Proof.
 intros C L Y A B E G H T.
 assert (S2:l*((g+c)*n1)<=g*((l+c)*n1)) by nia.
 assert (S3:g*((l+c)*n1)<=g*(c*(n2*(e*l))*l)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (S4:(g+c)*n1<=c*(n2*(e*l))*g).
 { apply (Z.mul_le_mono_pos_l _ _ l L). refine (Z.le_trans _ _ _ S2 (Z.le_trans _ _ _ S3 _)). apply Z.eq_le_incl. ring. }
 refine (Z.le_trans _ (c*(n2*(e*(l*g*y))) ) _ _ _).
 - replace ((g+c)*y*n1) with (y*((g+c)*n1)) by ring. replace (c*(n2*(e*(l*g*y)))) with (y*(c*(n2*(e*l))*g)) by ring.
   apply Z.mul_le_mono_nonneg_l;assumption.
 - apply Z.mul_le_mono_nonneg_l;[lia|]. apply Z.mul_le_mono_nonneg_l;assumption.
Qed.
Local Transparent tollL vL.
Theorem fee_capL k (Q:nat) : (7<=k)%nat -> 64<=pK k -> 40960*lin3e699_pin.measured k Q<=2^pK k ->
 valueAt (lowD k 3) (dueL k) (S Q) 0-tollL (upperP k)<=64*p4 (upperP k).
Proof.
 intros K P B.
 assert (H:(1*gainAt lam2 (S Q) 0+256*16336)*Yq k 20 5*N1<=(256*16336)*(N2*base_power k)).
 { rewrite bp_form,Z.mul_1_l.
   unfold lin3e555_order.gainAt. rewrite Nat.sub_0_r. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r,Z.mul_1_l.
   assert (L0:0<lam2) by (vm_compute;reflexivity).
   assert (Yp:0<Yq k 20 5) by exact (yq_pos k (lin3r_rules.le_4_6 _ (PeanoNat.Nat.lt_le_incl _ _ K))).
   assert (G:lam2<=lam2^Z.of_nat (S Q)).
   { rewrite <-(Z.pow_1_r lam2) at 1. apply Z.pow_le_mono_r;[exact L0|lia]. }
   assert (E:lam2^Z.of_nat (Q+2)=lam2*lam2^Z.of_nat (S Q)).
   { replace (Z.of_nat (Q+2)) with (Z.succ (Z.of_nat (S Q))) by lia. apply Z.pow_succ_r. lia. }
   unfold lin3e699_pin.measured in B. rewrite E in B.
   apply (fee_algc (256*16336) lam2 (Yq k 20 5) N1 N2 40960 _ _ ltac:(lia) L0 (Z.lt_le_incl _ _ Yp) ltac:(vm_compute;discriminate) ltac:(vm_compute;discriminate) ltac:(discriminate) G).
   - apply Z.leb_le. exact fee_constL.
   - refine (Z.le_trans _ _ _ (Z.eq_le_incl _ _ _) B). ring. }
 pose proof (lin3w22_mid.part_mass k _ 1 (256*16336) ((lin3r_rules.le_4_6 _ (PeanoNat.Nat.lt_le_incl _ _ K))) P (lin3w22_mid.gain_nn _ _) ltac:(lia) ltac:(lia) H) as M. rewrite Z.mul_1_l in M.
 pose proof (lin3h68_root.mass_scale true k ltac:(lia)) as ES. unfold lin3h68_root.seedFactor in ES. rewrite ES in M.
 assert (M2:gainAt lam2 (S Q) 0*lin3h68_root.startMassL true k<=256*limitMass k) by nia. clear M ES H.
 pose proof (lin3h98_mass.root_mass true k (S Q) 0 ltac:(lia) (Nat.le_0_l _)) as E. rewrite <-E in M2. clear E.
 rename M2 into M. unfold lin3e27_geo.vL,lin3e27_geo.lam2 in M.
 pose proof (kap_tiny k ((lin3r_rules.le_4_6 _ (PeanoNat.Nat.lt_le_incl _ _ K)))) as A. rewrite limit_form in A,M. pose proof (kap_nn k ((lin3r_rules.le_4_6 _ (PeanoNat.Nat.lt_le_incl _ _ K)))) as Kn.
 pose proof (lin3w22_mid.upper_big k ((lin3r_rules.le_4_6 _ (PeanoNat.Nat.lt_le_incl _ _ K)))) as Big. pose proof (Nat2Z.is_nonneg (upperP k)) as Na.
 change (2^20) with 1048576 in Big. rewrite m2_form in A,M.
 pose proof (Z.mul_div_le (4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16)) 4 ltac:(lia)) as Dv.
 pose proof (reg_row k ((lin3r_rules.le_4_6 _ (PeanoNat.Nat.lt_le_incl _ _ K)))) as Rg.
 assert (Tl:3*tollL (upperP k)=32*4^Z.of_nat (upperP k)-9*Z.of_nat (upperP k)-20).
 { unfold tollL. rewrite (lin3e38_sz.UK_R _ Rg). pose proof (lin3e38_sz.L_A _ Rg) as LA. lia. }
 rewrite p4_eq.
 revert A Kn M Dv Big Na Tl. generalize ((4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16))/4) (4^Z.of_nat (upperP k)) (kap2K k) (Z.of_nat (upperP k))
  (valueAt (lowD k 3) (dueL k) (S Q) 0) (tollL (upperP k)). clear. intros. lia.
Qed.
End lin3xb4_cap.

Module lin3x28_turn.
Import lin3e27_geo lin3e83_law lin3e227_relay lin3e308_gate lin3e308_test lin3e221_loop lin3e368_origin lin3e787_stop lin3h05_origin lin3h92_meter.
Local Open Scope Z_scope.
Local Opaque pK Yq lastTurnL.
Theorem line_two_fullN n :
 let k:=level n in let Q:=lastTurnL k in let y:=measuredL k Q in
 (7<=k)%nat -> (first_dateO true k<=Q)%nat ->
 0<y -> 75*(1021*y)<11*2^pK k -> 2^pK k<=160*(1021*y) -> lin3x28_full.twoFull n.
Proof.
 intros k Q y K FD Y A B. unfold lin3x28_full.twoFull. fold k. fold Q.
 pose proof (lin3v20_tail4.large_line true n Q FD) as Lg. fold k in Lg.
 set (i:=nextEight (indexO true Q+8)) in *. set (t:=twoExtra (S (S (countO true Q)))) in *.
 assert (Ei:i=(17+8*(Q+2))%nat) by (unfold i,nextEight,indexO;cbn [origin];clear;lia).
 assert (Et:t=(2+2*(Q+2))%nat) by (unfold t,twoExtra,countO;cbn [origin];clear;lia).
 pose proof (four_valid _ _ _ Lg) as Vd.
 destruct (lin3e308_factor.four_amounts k i t ltac:(clear - K;lia) Lg) as (B1 & _).
 assert (U:amount k i t=y) by (rewrite Ei,Et;exact (meter_formulaL k (Q+2))).
 split;[|split;[|]].
 - rewrite crossing_amount by (try (clear - K;lia);apply Vd;clear;lia). rewrite U. clear - Y A. generalize dependent (2^pK k). intros. lia.
 - rewrite crossing_amount by (try (clear - K;lia);apply Vd;clear;lia). rewrite B1,U. clear - Y A. generalize dependent (2^pK k). intros. lia.
 - assert (Yf:Yq k (i+2) (2+S t)=1021^1*2^0*(Yq k 17 4*lam2^Z.of_nat (Q+2))).
   { rewrite Ei,Et. apply lin3w08_flag.yq_line;clear;lia. }
   rewrite Yf. fold (measuredL k Q). fold y. change (1021^1*2^0) with 1021. split;[exact A|exact B].
Qed.
Local Transparent pK Yq lastTurnL.
End lin3x28_turn.

Module lin3y01g_num.
Import lin3e35_kap lin3e38_lvl lin3e83_law lin3e309_factors lin3e92_crossz.
Local Open Scope bool_scope. Local Open Scope Z_scope.
Local Opaque pK.
Local Notation "a &&& b" := (if a then b else false) (at level 40, left associativity, only parsing) : bool_scope.
Definition scaleZ (k:nat) : Z := 23*Z.of_N (lK k)+4.
Lemma scale_ok k : pK k=scaleZ k. Proof. exact (lin3e92_crossz.pK_l k). Qed.
Lemma base_form k : base_power k=2^scaleZ k. Proof. unfold base_power. rewrite scale_ok. reflexivity. Qed.
Lemma turns_at n h : (2*h+3<=lin3e137_cnt.cntA (S n) true)%nat ->
 (2*lin3h94_tail.turnsLeftO true (S n) h+2*h+1<=lin3e137_cnt.cntA (S n) true<=2*lin3h94_tail.turnsLeftO true (S n) h+2*h+2)%nat.
Proof.
 intro H. unfold lin3h94_tail.turnsLeftO,lin3h94_tail.leftCountO. revert H. generalize (lin3e137_cnt.cntA (S n) true). clear. intros c H.
 destruct (Nat.even c) eqn:E.
 - apply Nat.even_spec in E. destruct E as (a & ->). replace (2*a-2*h-2)%nat with ((a-h-1)*2)%nat by lia. rewrite Nat.div_mul by discriminate. lia.
 - assert (O:Nat.odd c=true) by (rewrite <-Nat.negb_even,E;reflexivity). apply Nat.odd_spec in O. destruct O as (a & ->).
   replace (2*a+1-2*h-1)%nat with ((a-h)*2)%nat by lia. rewrite Nat.div_mul by discriminate. lia.
Qed.
End lin3y01g_num.

Module lin3xs8_band.
(* the MergeFour stop for crossing ratios from 75/11 to 160. *)
Import Individual62 lin3e223_place lin3e92_inv lin3e710_exact lin3e83_law lin3e308_gate lin3e308_test lin3e308_factor lin3e525_relay lin3e699_bound
 lin3e699_space lin3e224_class lin3e699_guard lin3e699_pin lin3e93_sweep lin3xs8_full lin3xs8_cap.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition fullFour k q := let x:=1021*256*1021*measured k q in 75*x<11*2^pK k /\ 2^pK k<=160*x.
Lemma full_multiplier k q : fullFour k q -> fourthBand k q.
Proof. unfold fullFour,fourthBand. cbv zeta. lia. Qed.
Lemma full_stop k q : fullFour k q -> lin3e787_stop.chooseStop k q=lin3e787_stop.MergeFour.
Proof.
 unfold fullFour,lin3e787_stop.chooseStop. cbv zeta. intros [A B].
 assert (0<measured k q) by lia.
 repeat match goal with |- context [(?x <=? ?y)%Z] => destruct (Z.leb_spec x y);[lia|] end.
 reflexivity.
Qed.
Theorem chooses_full k q : (6<=k)%nat -> fullFour k q -> mergeFull k (20+8*(q+2)) (3+2*(q+2)).
Proof.
 intros K H. pose proof (fourth_date k q K (full_multiplier _ _ H)) as E.
 pose proof (proj1 (turn_spec k K)). pose proof (mature_room k K).
 set (i:=(20+8*(q+2))%nat). set (t:=(3+2*(q+2))%nat).
 assert (A:largeExp k i t) by (apply current_range;lia).
 pose proof (four_valid _ _ _ A (i+6)%nat (S (S t)) ltac:(clear;lia)) as V.
 split;[exact (fourth_break k q K (full_multiplier _ _ H))|]. split;[exact V|].
 destruct (four_amounts k i t ltac:(clear -K;lia) A) as (_ & _ & D & _).
 assert (U:amount k i t=measured k q) by apply meter_formula. rewrite U in D.
 pose proof (lin3e92_inv.valOKh_exp k ltac:(clear - K;lia) _ _ V) as Ex.
 apply (proj2 (lin3e134_tok.Price.full_or_short k (i+6) (2+S (S t)) ltac:(clear - K;lia) ltac:(clear;lia) Ex)).
 unfold amount in D. rewrite D. exact (proj1 H).
Qed.
Theorem fullcap k q :
 (3<=k)%nat -> mergeFull k (20+8*(q+2)) (3+2*(q+2)) ->
 Z.of_N (externalGap k q)<=64*p4 (upperP k).
Proof.
 intros K H.
 pose proof (full_ceiling k _ _ K H) as X. cbv zeta in X.
 replace (20+8*(q+2))%nat with (20+8*S q+8)%nat in X by lia.
 replace (3+2*(q+2))%nat with (S (S (3+2*S q))) in X by lia.
 unfold externalGap. fold (tokenPrice k q) in X.
 assert (P:0<=p4 (upperP k)) by (rewrite p4_eq;apply Z.pow_nonneg;lia).
 lia.
Qed.
End lin3xs8_band.

Module lin3xs8_lband.
(* Line route, the band 75/11 < R <= 160 of the full MergeFour merge: price, valuation, computed test over the line meter. *)
Import lin3e83_law Znumtheory Zpow_facts lin3e92_inv lin3e35_kap lin3e221_loop lin3e227_relay lin3h05_origin.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Section Four.
Variable n : nat.
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation jj := (lin3e227_relay.nextEight (lin3h05_origin.indexO true QL+8)).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true QL)))).
Definition fullLine : Prop := lin3xs8_full.mergeFull ka jj dd.
Definition fullPrice : Prop :=
 lin3e221_full.mergeOK ka jj dd /\ lin3e221_full.mergeOK ka (jj+2) (S dd) /\ lin3e221_blocks.enables ka (jj+4) (S dd) /\
 lin3e221_blocks.enables ka (jj+6) (S (S dd)) /\
 (75*Yq ka (jj+6) (2+S (S dd))<11*2^pK ka /\ 2^pK ka<=160*Yq ka (jj+6) (2+S (S dd)))%Z.
Lemma full_of_price : 7<=ka -> lin3h05_origin.first_dateO true ka<=QL -> fullPrice -> fullLine.
Proof.
 intros K0 FD (A & B & C & D & Lo & Hi).
 pose proof (lin3e308_test.four_valid _ _ _ (lin3v20_tail4.large_line true n QL FD) (jj+6) (S (S dd)) ltac:(clear;lia)) as V.
 pose proof (lin3e92_inv.valOKh_exp ka ltac:(clear - K0;lia) _ _ V) as E.
 assert (P0:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;clear;lia).
 split;[|split;[exact V|]].
 - split;[exact A|]. split;[exact B|]. split;[exact C|]. split;[exact D|]. intro M.
   pose proof (proj1 (lin3e308_gate.merge_amount ka (jj+6) (S (S dd)) ltac:(clear - K0;lia) V) M) as P.
   unfold lin3e308_gate.amount in P. clear - P Hi P0. lia.
 - exact (proj2 (lin3e134_tok.Price.full_or_short ka (jj+6) (2+S (S dd)) ltac:(clear - K0;lia) ltac:(clear;lia) E) Lo).
Qed.
End Four.
Import lin3e27_geo lin3e308_gate lin3e308_test lin3e368_origin lin3e787_stop lin3h92_meter.
Local Open Scope Z_scope.
Theorem line_full_price n :
 let k:=level n in let Q:=lastTurnL k in let y:=measuredL k Q in
 (7<=k)%nat -> (first_dateO true k<=Q)%nat ->
 0<y -> 75*(266864896*y)<11*2^pK k -> 2^pK k<=160*(266864896*y) -> fullPrice n.
Proof.
 intros k Q y K FD Y A B. unfold fullPrice. fold k. fold Q. change (1021^2*256) with 266864896 in *.
 pose proof (lin3v20_tail4.large_line true n Q FD) as Lg. fold k in Lg.
 set (i:=nextEight (indexO true Q+8)) in *. set (t:=twoExtra (S (S (countO true Q)))) in *.
 assert (Ei:i=(17+8*(Q+2))%nat) by (unfold i,nextEight,indexO;cbn [origin];clear;lia).
 assert (Et:t=(2+2*(Q+2))%nat) by (unfold t,twoExtra,countO;cbn [origin];clear;lia).
 pose proof (four_valid _ _ _ Lg) as Vd.
 destruct (lin3e308_factor.four_amounts k i t ltac:(clear - K;lia) Lg) as (B1 & C1 & D1 & _).
 assert (U:amount k i t=y) by (rewrite Ei,Et;exact (meter_formulaL k (Q+2))).
 split;[|split;[|split;[|split]]].
 - rewrite merge_amount by (try (clear - K;lia);apply Vd;clear;lia). rewrite U. clear - Y A. generalize dependent (2^pK k). intros. lia.
 - rewrite merge_amount by (try (clear - K;lia);apply Vd;clear;lia). rewrite B1,U. clear - Y A. generalize dependent (2^pK k). intros. lia.
 - rewrite crossing_amount by (try (clear - K;lia);apply Vd;clear;lia). rewrite C1,U. clear - Y A. generalize dependent (2^pK k). intros. lia.
 - rewrite crossing_amount by (try (clear - K;lia);apply Vd;clear;lia). rewrite D1,U. clear - Y A. generalize dependent (2^pK k). intros. lia.
 - assert (Yf:Yq k (i+6) (2+S (S t))=1021^2*2^8*(Yq k 17 4*lam2^Z.of_nat (Q+2))).
   { rewrite Ei,Et. apply lin3w08_flag.yq_line;clear;lia. }
   rewrite Yf. fold (measuredL k Q). fold y. change (1021^2*2^8) with 266864896. split;[exact A|exact B].
Qed.
Local Open Scope bool_scope. Local Open Scope nat_scope.
End lin3xs8_lband.

Module lin3ya7_exit.
(* A line reaches its last turn by any supported root. An immediate pass
   takes one last visit. A late pass always takes two. *)
Import Individual62 lin3xh4_ser lin3r_rules lin3b2_rle lin3e35_kap lin3e221_loop lin3e93_sweep lin3e223_place lin3h05_origin lin3e137_cnt lin3h15_e504_hist
 lin3h15_e525_plan lin3e41_tow lin3e20_zone.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation rearAfter := lin3e716_iter.rearAfter.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation qeLift := lin3x07_four.qeLift.
Local Notation u4 n := (lin3h94_tail.turnsLeftO true (S n) (S (S (S (S (lin3h05_origin.pairsO true (lastTurnL (level n)))))))).
Definition readyAt := lin3x03_root.readyAt.
Definition refusedAt := lin3x03_root.refusedAt.
Definition savedAt (n CR h mm:nat) : nat := savedCount (d0 n) (r0 n) CR h (mm-CR).
Definition rearAt (n CR h mm:nat) (B:list run) : list run := rearAfter (d0 n) (r0 n) CR h (mm-CR) B.
(* The exit supplies a bound for the last price. This also covers a zero
   marker, in which case the first row accepts the unmodified residue. *)
Definition exitPrice n L :=
 let d:=d0 n in let r:=r0 n in
 (lin3e573_order.valueAt d r L 0<=lin3e9_unit.AP (upperP (level n)))%Z \/
 lin3exv_edge.spentMark d r L.
Definition lineExit n L (fr:lin3f27_link.front) qe : Prop :=
 exitPrice n L /\ forall CR h B,readyAt n CR h -> 2*(8*level n+64)<=CR ->
 let count:=savedAt n CR h (S L) in
 lin3e725_tag.pricesFit (d0 n) (r0 n) (S L) count -> 64<=qe ->
 qe+1+count<=lin3e714_train.limit (upperP (level n)) ->
 forall FbN c,refusedAt n CR h B FbN c -> exists dst,c -[tm]->+ dst /\
  lin3i03_meter.metAt (wid n FbN) (S n) (lin3i47_metfront.frontR 9 (upperP (level n)) fr (qe+count))
    (den (rearAt n CR h (S L) B)) dst.
(* the stop's own part of a late ending: the register walks two root visits in one move *)
Definition latePass (n:nat) : Prop := let ka:=level n in let up:=upperP (level n) in let QL:=lastTurnL ka in
 forall (FbN:N) T1 post1 Y pre T2 post2 mid,lin3h05_origin.first_dateO true ka<=QL ->
 lin3i39_tail.beforeShiftO true n FbN QL (denZ up post1 T1) mid -> runsZ up post1 T1=runsZ up pre Y ->
 lin3e672_lean.walks up (lin3h05_origin.atDateO true ka (S QL)) pre Y post2 T2 ->
 exists dst c',mid -[tm]->+ dst /\ 64<=qeLift n /\ lin3i44_pass.enteredM (wid n FbN) (S n) (Nat.even (u4 n)) (qeLift n) c' (runsZ up post2 T2) dst.
Section Stops.
Variable n : nat.
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation QL := (lastTurnL ka).
Hypothesis K : 5<=ka.
Lemma big_up : 128<=up.
Proof. pose proof (proj1 (lin3e707_token.large_scale ka ltac:(clear - K;lia))) as S1. revert S1. unfold upperP,Pnx,PK. generalize (P0K ka). clear. intros. lia. Qed.
Section Root.
Variables (CR h:nat) (B:list run).
Hypothesis RR : readyAt n CR h.
Lemma saved_next i : CR<=i -> savedAt n CR h (S i)=wideMarker (d0 n) (r0 n) i.
Proof. intro L. unfold savedAt. replace (S i-CR) with (S (i-CR)) by (clear - L;lia). cbn [lin3e716_iter.savedCount]. f_equal. clear - L. lia. Qed.
(* A last or penultimate root visit follows exactly the ordinary row law. *)
Local Notation keptAt i T post :=
 (lin3e716_rear.kept (d0 n) (r0 n) i (savedAt n CR h i) T post (rearAt n CR h i B)).
Lemma rear_next i : CR<=i ->
 rearAt n CR h (S i) B=
 lin3e716_rear.putRear (d0 n) (r0 n) i (savedAt n CR h i) (rearAt n CR h i B).
Proof.
 intro L. unfold rearAt,savedAt. replace (S i-CR) with (S (i-CR)) by lia.
 cbn [lin3e716_iter.rearAfter]. replace (CR+(i-CR)) with i by lia. reflexivity.
Qed.
Lemma next_root i T post : CR<=i -> keptAt i T post ->
 exists Y pre T1 post1, runsZ up post T=runsZ up pre Y /\
  lin3e672_lean.walks up (lin3h05_origin.atDateO true ka i) pre Y post1 T1 /\
  keptAt (S i) T1 post1.
Proof.
 intros L Old. destruct (lin3h70_root.bottom_readyL true ka K) as [V Rap].
 pose proof (proj1 (proj2 RR) (i-CR)) as Ck. replace (CR+(i-CR)) with i in Ck by lia.
 destruct Ck as (M & J & F & D & P).
 destruct (lin3e716_turn.turn_kept _ _ _ _ _ _ _ V Rap
   (lin3e695_base.root_lined ka (PeanoNat.Nat.lt_le_incl _ _ K)) P Old M J F D)
   as (Y & pre & T1 & post1 & Eq & Act & End).
 rewrite lin3h70_root.bottom_cashL in Act by (clear - K;lia).
 rewrite (@lin3h15_e525_plan.amount_at true) in Act.
 exists Y,pre,T1,post1. rewrite (saved_next i L),(rear_next i L).
 exact (conj Eq (conj Act End)).
Qed.
Theorem shift_any (FbN:N) (c:Q*tape) : refusedAt n CR h B FbN c ->
 exists T1 post1 dst,c -[tm]->+ dst /\ keptAt (S QL) T1 post1 /\
  lin3i39_tail.beforeShiftO true n FbN QL (denZ up post1 T1) dst.
Proof.
 intros (T & post & Far & Old). pose proof (proj2 (proj2 RR)) as Late.
 destruct (next_root QL T post (Nat.lt_le_incl _ _ Late) Old)
   as (Y & pre & T1 & post1 & Eq & Act & End).
 pose proof (lin3x03_site.free_split n FbN T QL post c Y pre Far Eq) as Far1.
 pose proof (Nat.lt_le_incl _ _ (Nat.le_lt_trans _ _ _ (proj1 RR) Late)) as FD.
 destruct (lin3i39_tail.shift_first true n FbN Y QL pre c T1 post1 FD Far1 Act) as (dst & Run & Bs).
 exists T1,post1,dst. exact (conj Run (conj End Bs)).
Qed.
End Root.
Theorem exit_pass fr0 qe :
 (lin3e573_order.valueAt (d0 n) (r0 n) QL 0<=lin3e9_unit.AP up)%Z ->
 lin3x07_site.passF n (wid n) fr0 qe -> lineExit n QL (lin3x03_tape.settle fr0) qe.
Proof.
 intros Zero Pa. split;[left;exact Zero|].
 intros CR h B RR Big count Pf Q0 Lm FbN c H. unfold count in *.
 assert (Pos:0<savedAt n CR h (S QL)).
 { pose proof (proj2 (proj2 RR)) as Lt. rewrite saved_next by lia.
   apply lin3i43_root.pos_wide;[clear - Big Lt;lia|exact Zero]. }
 destruct (shift_any CR h B RR FbN c H) as (T1 & post1 & mid & Run1 & [_ W1] & Bs).
 unfold lin3e20_zone.denZ in Bs.
 destruct (Pa FbN (runsZ up post1 T1) mid Bs) as (mid2 & c' & Run2 & Cc & En).
 destruct (lin3x03_tape.met_entered_frontF (wid n FbN) (S n) fr0 qe c' (d0 n) (r0 n) (S QL) (savedAt n CR h (S QL)) _ T1 post1 mid2
   eq_refl big_up Pf Cc Pos Q0
   ltac:(change (upperP (S (S n)+2)) with up;revert Lm;clear;destruct fr0;cbn [lin3x03_tape.slack];intros;lia) W1 En) as (dst & Run3 & At).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ Run1 Run2) Run3)|].
 refine (lin3i03_meter.met_weaken _ _ _ _ _ _ _ At). intros s E. exists 3. exact E.
Qed.
Theorem exit_late : latePass n ->
 (lin3e573_order.valueAt (d0 n) (r0 n) (S QL) 0-lin3e227_upper.tollL up<=64*p4 up)%Z ->
 lineExit n (S QL) (lin3i39_rows.entryFront (Nat.even (u4 n))) (qeLift n).
Proof.
 intros LP Fee. split.
 { destruct (Z_lt_le_dec (lin3e9_unit.AP up) (lin3e573_order.valueAt (d0 n) (r0 n) (S QL) 0)) as [Sp|Kept].
   - right. exact (conj Sp Fee).
   - left. exact Kept. }
 intros CR h B RR _ count (Len & Tg) Q0 Lm FbN c H. unfold count in *.
 destruct (shift_any CR h B RR FbN c H) as (T1 & post1 & mid & Run1 & Kept & Bs).
 destruct (next_root CR h B RR (S QL) T1 post1 ltac:(pose proof (proj2 (proj2 RR));lia) Kept)
   as (Y & pre & T2 & post2 & Eq & Act & _ & W2).
 destruct (LP FbN T1 post1 Y pre T2 post2 mid (Nat.lt_le_incl _ _ (Nat.le_lt_trans _ _ _ (proj1 RR) (proj2 (proj2 RR)))) Bs Eq Act)
   as (mid2 & b & Run2 & _ & En).
 change (dP (d0 n)) with up in W2,Tg. rewrite W2 in En.
 destruct (lin3i47_metfront.met_entered_free (wid n FbN) (S n) (Nat.even (u4 n)) (qeLift n) b _ _ mid2 big_up Tg Q0
   ltac:(rewrite Len;change (upperP (S (S n)+2)) with up;clear - Lm;lia) En) as (dst & Run3 & At).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ Run1 Run2) Run3)|].
 rewrite Len in At. exact At.
Qed.
Section Bands.
Hypothesis Irr : ka mod 4=1.
Hypothesis K9 : 9<=ka.
Theorem late_full : lin3xs8_lband.fullLine n -> latePass n.
Proof.
 intro Bd. unfold latePass. cbv zeta. intros FbN T1 post1 Y pre T2 post2 mid FD Bs Eq Act.
 pose proof (lin3x07_four.turns_four n Irr K9) as U4. destruct (lin3v20_room.stop_room n Irr ltac:(clear - K9;lia)) as (Ev & Lc & _ & Room2 & Fit & _).
 unfold lin3e20_zone.denZ in Bs.
 destruct (lin3xs8_ftail.tail_fullO true n FbN QL (runsZ up post1 T1) Y T2 pre post2 mid FD Room2 Fit Bd Bs
   ltac:(unfold lin3e20_zone.denZ;rewrite Eq;reflexivity) Act) as (g & mid2 & Run2 & Pay & Cap & Tl).
 pose proof Bd as ((_ & _ & _ & En & NoPay) & _).
 destruct (merge_series true n QL true FD Room2 En NoPay) as ((A4 & Xa & _) & _ & Trail).
 destruct (Trail g Pay) as (Ser & Sm). cbn [mergeHead mergeAge] in A4,Xa,Ser,Sm.
 assert (N0:2*S (S (S (S (lin3h05_origin.pairsO true QL))))+4<=cntA (S n) true) by (clear - Room2;lia).
 destruct (lin3xs8_wroute.even_entered true n FbN _ _ _ g _ mid2 Ev Lc A4 ltac:(apply Nat.lt_0_succ) Ser Sm Xa N0 U4 Pay Cap Tl)
   as (mid3 & qe & c' & Run3 & Sz & Q64 & _ & Et).
 assert (Eq2:qe=qeLift n) by (unfold lin3x07_four.qeLift;clear - Sz;lia). rewrite Eq2 in Et,Q64.
 exists mid3,c'. split;[exact (progress_trans _ _ _ _ Run2 Run3)|exact (conj Q64 Et)].
Qed.
End Bands.
End Stops.
End lin3ya7_exit.

Module lin3ya4_miss1.
(* Both head digits read the same older word and paid train.
   The slot may consist of a marker alone, a train, or either followed
   by the older word. The same rule also reads a paid root's last slot. *)
Import Individual62 lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e105_skel lin3e111_marg lin3e525_tick lin3e714_reserve lin3e714_step lin3e714_train
 lin3e718_object lin3e93_sweep lin3f10_guard lin3f23_read lin3f27_link lin3h97_link lin3i03_meter lin3i42_link.
Local Opaque p4 BQ.
Section Read.
Variables (x P:nat).
Hypothesis X01 : x<=1.
Theorem older_word (sv:N) mg q s : lin3e39_sz.ChSz P -> lin3e723_intro.priceB P sv -> lin3e723_intro.residueB P sv=3 -> rOK mg -> 65<=q -> lin3e723_train.wideEnough P q ->
 margin mg (p4 (Pnx P)) KV x q 1 s ->
 exists o l e,StepM s o l e /\ margin mg (p4 (Pnx P)) K1 (1-x) (q+(2*P+3+x)) 3 e /\ forall T,den (runsB P (Some sv) T) 0inf=o (den T 0inf).
Proof.
 intros Ch Pb Rb O1 Q WE M.
 destruct (lin3e734_frozen.word_V mg mg P (Pnx P) x q s sv X01
   (proj1 O1) (proj1 O1) Ch WE ltac:(lia) Pb ltac:(unfold Pnx;lia) M (fun _ H=>H))
   as (e & X & K). rewrite Rb in K.
 do 2 eexists. exists e. split;[exact (lin3f79_base.vobjXC_okL _ _ _ X)|].
 split;[replace (q+(2*P+3+x)) with (q+x-1+(2*P+2)+2) by lia;exact K|].
 intro T. rewrite frozen_view. reflexivity.
Qed.
End Read.
(* What stands behind a root: a gap, a paid train, a gap with the older word or a train with the older word (lin3i42_link.botOKG), read at either head digit x,
   from KE or from KV one size later. slotG : the growth. paid_near : the same behind the paid train of a full root. *)
Import lin3e131_foldw lin3e136_foldv lin3e331_unit lin3e707_cost lin3f23_bottom lin3e729_slots.
Definition slotG x P (v:lin3e257_budget.fields) : nat := let '(_,_,a,b):=v in match a,b with None,None => 1 | Some _,None => P+4 | None,Some _ => 2*P+6+x | Some _,Some _ => 3*P+7+x end.
Theorem slot_near x mg P v f : x<=1 -> rOK mg -> rOK (mg+1) -> 128<=P -> botOKG P (FE,3) v -> botG (FE,3) v=(f,3) ->
 forall y s,Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+3*P+10<=limit P -> lin3xu3_core.frontX x mg P y s ->
 exists o l e,StepM s o l e /\ margin (mg+1) (p4 (Pnx P)) (fK f) (lin3xu3_core.digit f x) (y+slotG x P v) 3 e /\ forall X,den (slotRuns P v X) 0inf=o (den X 0inf).
Proof.
 intros X01 R0 R1 L Bg Fr y s Y Lim En. pose proof (eq_refl:Pnx P=4*P+8) as Nx. pose proof (fun j J=>small_cost P j ltac:(lia) J) as Co.
 assert (Y1:(BQ y<=p4 P)%Z) by (apply Co;unfold limit in *;lia). assert (Y2:(BQ (S y)<=p4 P)%Z) by (apply Co;unfold limit in *;lia).
 pose proof (lin3x11_debris.p4_mono P (Pnx P) ltac:(lia)) as Mono.
 assert (Mark:forall g,(p4 P<=Z.of_N g<=64*p4 (Pnx P))%Z -> exists a,vmk s g=Some a /\ margin (mg+1) (p4 (Pnx P)) KE x (S y) (rN g) a) by exact (fun g G=>lin3exi_bottom.mark_first x mg P (p4 P) g y s R0 ltac:(lia) Y Y1 Y2 (Z.le_refl _) G En).
 assert (Train:forall r,(p4 P<=Z.of_N r<=64*p4 (Pnx P))%Z -> exists e,vobj s (OA (sixGap P::dtsN P) r)=Some e /\ margin (mg+1) (p4 (Pnx P)) KV x (y+(P+4)) (rN r) e).
 { intros r [Low High].
   destruct (six_arrive mg P x y s R0 L ltac:(lia) ltac:(lia) En) as (a & Tr & Va).
   exact (unit_end mg P (Pnx P) KE x (y+P+1) KV x (y+(P+4)) a r s R0 L
     ltac:(lia) ltac:(lia) ltac:(lia) ltac:(discriminate) (or_introl Low) High
     ltac:(replace (y+(P+4)) with (3+(y+P+1)) by lia;reflexivity) Tr Va). }
 destruct v as [[[n G0] a] b]. unfold botOKG,botG,slotG,slotRuns in *. destruct a as [g|],b as [gf|].
 - destruct Bg as (_ & -> & (((Ya & Yb) & Yr) & Pb & Ch & Rb)). injection Fr as <-. destruct (Train g ltac:(lia)) as (d & O & M). rewrite Yr in M.
   destruct (older_word x P X01 gf (mg+1) (y+(P+4)) d Ch Pb Rb R1 ltac:(lia) (lin3e723_train.wider P (y+(P+4)) ltac:(lia) ltac:(lia) ltac:(lia)) M) as (o & l & e & S2 & M2 & D2).
   do 2 eexists. exists e. split;[exact (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ O) S2)|]. split;[cbn [fK lin3xu3_core.digit];replace (y+(3*P+7+x)) with (y+(P+4)+(2*P+3+x)) by lia;exact M2|].
   intro X. rewrite (view_unit [sixGap P] P g _ ltac:(lia)). rewrite D2. reflexivity.
 - destruct Bg as (_ & _ & -> & Fe). injection Fr as <- Rg. destruct (Train g Fe) as (d & O & M). rewrite Rg in M. do 2 eexists. exists d. split;[exact (fullM_motion _ _ _ _ O)|]. split;[exact M|].
   intro X. rewrite (view_unit [sixGap P] P g _ ltac:(lia)). reflexivity.
 - destruct Bg as (_ & M4 & ((Ga & Gb) & Gr) & Pb & Ch & Rb). injection Fr as <-. destruct (Mark G0 ltac:(lia)) as (d & O & M). rewrite Gr in M.
   destruct (lin3v23_word.word_from_E x (mg+1) P gf (S y) d X01 R1 ltac:(lia) M4 Pb Ch Rb ltac:(lia) ltac:(lia) M) as (e & It & End).
   assert (Mk':vitemV s (VW (WM G0))=Some d) by exact O. do 2 eexists. exists e. split;[exact (StepM_trans _ _ _ _ _ _ _ (vitemVM_ok _ _ _ Mk') (vitemVM_ok _ _ _ It))|].
   split;[cbn [fK lin3xu3_core.digit];replace (y+(2*P+6+x)) with (S y+2*P+5+x) by lia;exact End|]. intro X. cbn [runsA]. rewrite trailRuns_den,frozen_rear. reflexivity.
 - destruct Bg as (((Ga & Gb) & Gr) & _). injection Fr as <-. destruct (Mark G0 ltac:(lia)) as (d & O & M). rewrite Gr in M.
   assert (Mk':vitemV s (VW (WM G0))=Some d) by exact O. do 2 eexists. exists d. split;[exact (vitemVM_ok _ _ _ Mk')|]. split;[replace (y+1) with (S y) by lia;exact M|].
   intro X. cbn [runsA]. rewrite trailRuns_den,markers. reflexivity.
Qed.
Lemma slotG_le x P v : 1<=slotG x P v<=3*P+7+x.
Proof. destruct v as [[[m G] [?|]] [?|]];unfold slotG;lia. Qed.
Lemma slotG_ge x P v f : botG (FE,3) v=(f,3) -> f<>FE -> P+4<=slotG x P v.
Proof. destruct v as [[[m G] [?|]] [?|]];unfold slotG;try lia. intros E N. injection E as <-. contradiction. Qed.
Theorem paid_near x mg P v g f : x<=1 -> rOK mg -> rOK (mg+1) -> 128<=P -> botOKG P (FE,3) v -> botG (FE,3) v=(f,3) -> (forall y,y<=limit P -> lin3e717_paid.endBounds P y g) ->
 forall y s,Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> lin3xu3_core.frontX x mg P y s ->
 exists o l e,StepM s o l e /\ margin (mg+1) (p4 (Pnx P)) (fK f) (lin3xu3_core.digit f x) (y+(P+3+slotG x P v)) 3 e /\ forall X,den (lin3x47_face.paidBase P g v X) 0inf=o (den X 0inf).
Proof.
 intros X01 R0 R1 L Bg Fr EB y s Y Lim En. pose proof (eq_refl:Pnx P=4*P+8) as Nx. destruct (EB (y+P+1) ltac:(lia)) as ([A B] & Rs).
 destruct (lin3f23_read.six_arrive mg P x y s R0 ltac:(lia) ltac:(lia) ltac:(lia) En) as (a & E & F).
 destruct (bank_end mg (p4 P) KE x (y+P+1) a g KV x (3+(y+P+1)) (proj1 R0) (small_cost P (y+P+1) ltac:(lia) ltac:(change (y+P+1<=limit P);lia)) (big_price P ltac:(lia)) ltac:(lia) ltac:(discriminate) F A B eq_refl) as (u & V & M). rewrite Rs in M.
 assert (O:vobj s (OA (sixGap P::dtsN P) g)=Some u) by (cbn [vobj];rewrite E;exact V).
 destruct (slot_near x mg P v f X01 R0 R1 L Bg Fr (y+P+3) u ltac:(lia) ltac:(lia)) as (o & l & e & S2 & M2 & D2).
 { right. replace (S (y+P+3)) with (3+(y+P+1)) by lia. exact M. }
 do 2 eexists. exists e. split;[exact (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ O) S2)|]. split;[replace (y+(P+3+slotG x P v)) with (y+P+3+slotG x P v) by lia;exact M2|].
 intro T. unfold lin3x47_face.paidBase. rewrite (view_unit [sixGap P] P g _ ltac:(lia)). rewrite D2. reflexivity.
Qed.
End lin3ya4_miss1.

Module lin3h95_root.
Import Znumtheory Zpow_facts lin3e35_kap lin3e41_tow lin3e20_zone.
Local Open Scope nat_scope.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Lemma root_size k w : dP (lin3e257_measured.lowD k w)=Pnx (PK k).
Proof. reflexivity. Qed.
Lemma root_lam k w : dlam (lin3e257_measured.lowD k w)=lamT 0.
Proof. reflexivity. Qed.
Lemma root_kap k w : dkap (lin3e257_measured.lowD k w)=kapT k 0.
Proof. reflexivity. Qed.
End lin3h95_root.

Module lin3h99_nine.
Import Znumtheory Zpow_facts lin3e223_place lin3e512_turn lin3h15_e504_hist lin3e288_reserve lin3h15_e505_step.
Local Open Scope nat_scope.
Section Mass.
Context {LINE_ : lin3h15_base.Line}.
Lemma two_adv ka (Q1 Q2 d:nat) (G:N) :
 @advance LINE_ ka Q2 (@advance LINE_ ka Q1 (startRow d G))=
 (S d,lin3e735_fee.middleFee (upperP ka) (lin3e257_gate.outR (lin3e257_measured.lowD ka 3) (@due LINE_ ka Q2) (S d)),None,
  Some (lin3e288_reserve.save (upperP ka) G (lin3e257_gate.outR (lin3e257_measured.lowD ka 3) (@due LINE_ ka Q1) d)
    (lin3e257_gate.outR (lin3e257_measured.lowD ka 3) (@due LINE_ ka Q2) (S d)))).
Proof. reflexivity. Qed.
End Mass.
End lin3h99_nine.

Module lin3h99_price.
Import Znumtheory Zpow_facts lin3e27_geo lin3e38_k2 lin3e38_fin lin3e35_kap lin3e223_place lin3h15_e504_hist lin3e20_zone lin3e42_fast
 lin3h15_e505_pay lin3h17_e512_turn lin3h17_e546_gate.
Local Open Scope nat_scope.
Section Mass.
Context {LINE_ : lin3h15_base.Line}.
Lemma early_gen (k v:nat) :
 5<=k -> 2<=v -> @lin3h17_e546_gate.rootLimit LINE_ k v ->
 lin3e722_price.earlyPrice (upperP k)
   (lin3e257_gate.outR (lin3e257_measured.lowD k 3) (@due LINE_ k v) (lin3e259_index.markerAt 2 v)).
Proof.
 intros K7 L U. assert (K6:5<=k) by lia.
 set (m:=lin3e259_index.markerAt 2 v).
 assert (J:m<v) by (unfold m,lin3e259_index.markerAt;pose proof (Nat.Div0.mul_div_le (v+1) 2);lia).
 assert (E:lin3e257_gate.outR (lin3e257_measured.lowD k 3) (@due LINE_ k v) m=
   lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due LINE_ k 0) v m).
 { rewrite (lin3h70_root.bottom_priceL LINE_ k v m K6). symmetry. exact (@lin3h15_e505_pay.mark_out LINE_ k v m (PeanoNat.Nat.lt_le_incl 4 _ K6)). }
 rewrite E. clear E.
 destruct (lin3h70_root.bottom_readyL LINE_ k (ltac:(lia))) as (Vi & Ra).
 split.
 { pose proof (lin3e669_align.floor_value _ _ v m Vi ltac:(lia)) as H.
   change (lin3e38_fin.lo2K k<=lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due LINE_ k 0) v m)%Z in H.
   unfold lin3e38_fin.lo2K in H. lia. }
 split.
 - pose proof (proj1 (@lin3h17_e546_gate.limit_iff LINE_ k v (PeanoNat.Nat.lt_le_incl 4 _ K6)) U) as H.
   unfold lin3h17_e546_band.fitsLast in H. fold m in H.
   rewrite (eq_trans (lin3h70_root.bottom_priceL LINE_ k v m ltac:(lia))
     (@lin3h15_e504_hist.written_value LINE_ k (S v) m (PeanoNat.Nat.lt_le_incl 4 _ K6) ltac:(lia))).
   unfold lin3e38_fin.M2K in H. unfold upperP.
   revert H. generalize (@lin3h15_e504_hist.old LINE_ k (S v) m). generalize (Pnx (PK k)). clear. intros P x H.
   pose proof (Z.mul_div_le (4^Z.of_nat P-(12*Z.of_nat P+16)) 4 ltac:(lia)). lia.
 - destruct v as [|v];[lia|].
   pose proof (lin3e714_digit.payment_digit k ltac:(lia)) as B.
   rewrite (lin3e665_align.aged_mark _ _ v m (proj1 Vi) ltac:(lia)).
   change ((lam2*lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due LINE_ k 0) v m+kap2K k) mod 4=3)%Z.
   revert B. generalize (lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due LINE_ k 0) v m) (kap2K k). unfold lam2. clear. intros. lia.
Qed.
Lemma back_token (P:nat) (t:Z) : lin3e724_tok.richToken P (t-2) -> lin3e724_tok.richToken P (Z.of_N (Z.to_N t-2)).
Proof.
 intro H. destruct H as ((A & B) & C).
 assert (E:Z.of_N (Z.to_N t-2)=(t-2)%Z) by lia. rewrite E. exact (conj (conj A B) C).
Qed.
Lemma tops (d:nat) :
 S d=lin3e259_index.markerAt 2 (2*d+1) /\ S d=lin3e259_index.markerAt 2 (2*d+2) /\
 S (S d)=lin3e259_index.markerAt 2 (2*d+3) /\ d+2=lin3e259_index.markerAt 2 (2*(d+2)) /\
 S (d+2)=lin3e259_index.markerAt 2 (2*d+5).
Proof.
 unfold lin3e259_index.markerAt.
 repeat split;match goal with |- _=_+?a/2 =>
   pose proof (Nat.div_mod a 2 ltac:(lia));pose proof (Nat.mod_upper_bound a 2 ltac:(lia));lia end.
Qed.
Lemma refund_gen (k d:nat) :
 lin3e42_fast.RegA (upperP k) -> upperP k mod 4=0 ->
 lin3e722_price.earlyPrice (upperP k) (lin3e257_gate.outR (lin3e257_measured.lowD k 3) (@due LINE_ k (2*d+1)) (S d)) ->
 lin3e722_price.earlyPrice (upperP k) (lin3e257_gate.outR (lin3e257_measured.lowD k 3) (@due LINE_ k (2*d+2)) (S d)) ->
 lin3e722_price.earlyPrice (upperP k) (lin3e257_gate.outR (lin3e257_measured.lowD k 3) (@due LINE_ k (2*d+3)) (S (S d))) ->
 lin3e724_tok.richToken (upperP k) (Z.of_N (@lin3h17_e512_turn.refund LINE_ k d)).
Proof.
 intros R D A B C. apply back_token. exact (lin3e724_tok.returned_band (upperP k) _ _ _ R D A B C).
Qed.
End Mass.
End lin3h99_price.

Module lin3i43_rslot.
Import Znumtheory Zpow_facts lin3e35_kap lin3e223_place lin3e512_turn lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e42_fast lin3h15_e505_step
 lin3h17_e512_turn lin3h17_e546_gate.
Local Open Scope nat_scope.
Section Mass.
Context {LINE_ : lin3h15_base.Line}.
Local Notation FE := lin3f27_link.FE.
Local Notation RLt := (@lin3h17_e546_gate.rootLimit LINE_).
Section RootSlot.
Variables k m : nat.
Hypothesis K : 5<=k.
Local Notation DL := (2*m+4).
Hypothesis Lim : forall Q, Q<=2*DL+5 -> RLt k Q.
Local Notation rfd D := (@lin3h17_e512_turn.refund LINE_ k D).
Local Notation rootRow := (@advance LINE_ k (2*DL+5) (@advance LINE_ k (2*(DL+2)) (startRow (DL+2) (rfd DL)))).
Local Notation d0 := (lin3e257_measured.lowD k 3).
Local Notation P0 := (upperP k).
Lemma reg_rootG : lin3e42_fast.RegA P0.
Proof. exact (lin3e42_fast.regA_PL k 1 ltac:(clear - K;lia)). Qed.
Lemma four_rootG : P0 mod 4=0.
Proof. assert (E:P0=(PK k+2)*4) by (unfold upperP,Pnx;clear;lia). rewrite E. apply Nat.Div0.mod_mul. Qed.
Lemma early_at (v j:nat) : 2<=v -> v<=2*DL+5 -> j=lin3e259_index.markerAt 2 v ->
 lin3e722_price.earlyPrice P0 (lin3e257_gate.outR d0 (@due LINE_ k v) j).
Proof. intros L U ->. exact (lin3h99_price.early_gen k v K L (Lim v U)). Qed.
Theorem root_slotG : lin3i42_link.botOKG (dP d0) (FE,3) rootRow.
Proof.
 destruct (lin3h99_price.tops DL) as (T1 & T2 & T3 & T4 & T5).
 pose proof (lin3h99_price.refund_gen k DL reg_rootG four_rootG
   (early_at (2*DL+1) (S DL) ltac:(clear;lia) ltac:(clear;lia) T1)
   (early_at (2*DL+2) (S DL) ltac:(clear;lia) ltac:(clear;lia) T2)
   (early_at (2*DL+3) (S (S DL)) ltac:(clear;lia) ltac:(clear;lia) T3)) as Zr.
 pose proof (lin3i09_slots.word_guard P0 (S (DL+2)) (rfd DL) _ _ reg_rootG four_rootG
   (early_at (2*(DL+2)) (DL+2) ltac:(clear;lia) ltac:(clear;lia) T4)
   (early_at (2*DL+5) (S (DL+2)) ltac:(clear;lia) ltac:(clear;lia) T5) Zr) as G.
 rewrite (lin3h99_nine.two_adv k (2*(DL+2)) (2*DL+5) (DL+2) (rfd DL)).
 destruct G as (_ & G). exact (conj eq_refl G).
Qed.
End RootSlot.
End Mass.
End lin3i43_rslot.

Module lin3x14_rootg.
Import Znumtheory Zpow_facts lin3e221_loop lin3e512_turn lin3e41_tow lin3h15_e505_step lin3h17_e512_turn lin3h17_e546_gate.
Local Open Scope nat_scope.
Section Mass.
Context {LINE_ : lin3h15_base.Line}.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation RLt := (@lin3h17_e546_gate.rootLimit LINE_).
Section Line.
Variables (n m:nat).
Local Notation ka := (level n).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation C := (4*m+13).
Hypothesis K : 5<=ka.
Hypothesis Lim : forall Q, Q<=C -> RLt ka Q.
Lemma root_form : lin3x03_quiet.cutRow n m 2=@advance LINE_ ka (2*(2*m+4)+5) (@advance LINE_ ka (2*((2*m+4)+2)) (startRow ((2*m+4)+2) (@lin3h17_e512_turn.refund LINE_ ka (2*m+4)))).
Proof. replace (2*(2*m+4)+5) with (S (2*((2*m+4)+2))) by (clear;lia). reflexivity. Qed.
Theorem root_slot : lin3i42_link.botOKG (dP d0) (FE,3) (lin3x03_quiet.cutRow n m 2) /\ lin3x07_lend.frontV (lin3x03_quiet.cutRow n m 2)=(F1,3).
Proof.
 assert (H:forall Q,Q<=2*(2*m+4)+5 -> RLt ka Q) by (intros Q HQ;apply Lim;clear - HQ;lia).
 rewrite root_form. split;[exact (lin3i43_rslot.root_slotG ka m K H)|].
 rewrite (lin3h99_nine.two_adv ka (2*((2*m+4)+2)) (2*(2*m+4)+5) ((2*m+4)+2)). reflexivity.
Qed.
End Line.
End Mass.
End lin3x14_rootg.

Module lin3x15_rootz.
Import Znumtheory Zpow_facts lin3e35_kap lin3e221_loop lin3e223_place lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e42_fast lin3h17_e546_gate.
Local Open Scope nat_scope.
Section Mass.
Context {LINE_ : lin3h15_base.Line}.
Local Notation FE := lin3f27_link.FE.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation RLt := (@lin3h17_e546_gate.rootLimit LINE_).
Section Line.
Variables (n m:nat).
Local Notation ka := (level n).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation C := (4*m+11).
Hypothesis K : 5<=ka.
Hypothesis Lim : forall Q, Q<=C -> RLt ka Q.
Theorem root_slot : lin3i42_link.botOKG (dP d0) (FE,3) (lin3x03_quiet.cutRow n m 0) /\ lin3x07_lend.frontV (lin3x03_quiet.cutRow n m 0)=(FE,3).
Proof.
 assert (H:forall Q,Q<=2*(2*m+4)+3 -> RLt ka Q) by (intros Q HQ;apply Lim;clear - HQ;lia).
 split;[|reflexivity]. split;[|exact I].
 assert (R:lin3e42_fast.RegA (upperP ka)) by exact (lin3e42_fast.regA_PL ka 1 ltac:(clear - K;lia)).
 assert (D:upperP ka mod 4=0) by (replace (upperP ka) with ((PK ka+2)*4) by (unfold upperP,Pnx;clear;lia);apply Nat.Div0.mod_mul).
 assert (Ea:forall v j,2<=v -> v<=2*(2*m+4)+3 -> j=markerAt 2 v ->
   lin3e722_price.earlyPrice (upperP ka) (lin3e257_gate.outR d0 (@lin3h15_e504_hist.due LINE_ ka v) j)).
 { intros v j L1 U ->. exact (lin3h99_price.early_gen ka v K L1 (H v U)). }
 destruct (lin3h99_price.tops (2*m+4)) as (T1 & T2 & T3 & _).
 pose proof (lin3h99_price.refund_gen ka (2*m+4) R D (Ea (2*(2*m+4)+1) (S (2*m+4)) ltac:(clear;lia) ltac:(clear;lia) T1)
   (Ea (2*(2*m+4)+2) (S (2*m+4)) ltac:(clear;lia) ltac:(clear;lia) T2) (Ea (2*(2*m+4)+3) (S (S (2*m+4))) ltac:(clear;lia) ltac:(clear;lia) T3)) as Zr.
 pose proof (lin3i20_kinds.rich_tagged _ _ Zr) as G. rewrite N2Z.id in G. exact G.
Qed.
End Line.
End Mass.
End lin3x15_rootz.

Module lin3x17_rootq.
Import Znumtheory Zpow_facts lin3e35_kap lin3e221_loop lin3e223_place lin3e512_turn lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e288_reserve lin3e42_fast
 lin3e525_tick lin3h15_e505_step lin3h17_e512_turn lin3h17_e546_gate.
Local Open Scope nat_scope.
Section Mass.
Context {LINE_ : lin3h15_base.Line}.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation RLt := (@lin3h17_e546_gate.rootLimit LINE_).
Section Line.
Variables (n m:nat).
Local Notation ka := (level n).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation C := (4*m+14).
Hypothesis K : 5<=ka.
Hypothesis Lim : forall Q, Q<=C -> RLt ka Q.
Lemma three_adv Q1 Q2 Q3 (d:nat) (G:N) :
 @advance LINE_ ka Q3 (@advance LINE_ ka Q2 (@advance LINE_ ka Q1 (startRow d G)))=
 (S (S d),lin3e525_tick.sixGap (upperP ka),
  Some (lin3e271_full.train_cost (upperP ka) (lin3e257_gate.outR d0 (@lin3h15_e504_hist.due LINE_ ka Q2) (S d)) (lin3e257_gate.outR d0 (@lin3h15_e504_hist.due LINE_ ka Q3) (S d))),
  Some (lin3e288_reserve.save (upperP ka) G (lin3e257_gate.outR d0 (@lin3h15_e504_hist.due LINE_ ka Q1) d) (lin3e257_gate.outR d0 (@lin3h15_e504_hist.due LINE_ ka Q2) (S d)))).
Proof. rewrite lin3h99_nine.two_adv. reflexivity. Qed.
Theorem root_slot : lin3i42_link.botOKG (dP d0) (FE,3) (lin3x03_quiet.cutRow n m 3) /\ lin3x07_lend.frontV (lin3x03_quiet.cutRow n m 3)=(F1,3).
Proof.
 assert (E:lin3x03_quiet.cutRow n m 3=@advance LINE_ ka (S (S (2*((2*m+4)+2)))) (@advance LINE_ ka (S (2*((2*m+4)+2))) (@advance LINE_ ka (2*((2*m+4)+2))
   (startRow ((2*m+4)+2) (@lin3h17_e512_turn.refund LINE_ ka (2*m+4)))))) by reflexivity.
 rewrite three_adv in E. rewrite E. clear E.
 assert (H:forall Q,Q<=2*(2*m+4)+6 -> RLt ka Q) by (intros Q HQ;apply Lim;clear - HQ;lia).
 split;[|reflexivity].
 assert (R:lin3e42_fast.RegA (upperP ka)) by exact (lin3e42_fast.regA_PL ka 1 ltac:(clear - K;lia)).
 assert (D:upperP ka mod 4=0) by (replace (upperP ka) with ((PK ka+2)*4) by (unfold upperP,Pnx;clear;lia);apply Nat.Div0.mod_mul).
 assert (Ea:forall v j,2<=v -> v<=2*(2*m+4)+6 -> j=markerAt 2 v ->
   lin3e722_price.earlyPrice (upperP ka) (lin3e257_gate.outR d0 (@lin3h15_e504_hist.due LINE_ ka v) j)).
 { intros v j L1 U ->. exact (lin3h99_price.early_gen ka v K L1 (H v U)). }
 destruct (lin3h99_price.tops (2*m+4)) as (T1 & T2 & T3 & T4 & T5).
 destruct (lin3h99_price.tops ((2*m+4)+2)) as (_ & T6 & _).
 pose proof (lin3h99_price.refund_gen ka (2*m+4) R D (Ea (2*(2*m+4)+1) (S (2*m+4)) ltac:(clear;lia) ltac:(clear;lia) T1)
   (Ea (2*(2*m+4)+2) (S (2*m+4)) ltac:(clear;lia) ltac:(clear;lia) T2) (Ea (2*(2*m+4)+3) (S (S (2*m+4))) ltac:(clear;lia) ltac:(clear;lia) T3)) as Zr.
 pose proof (Ea (2*((2*m+4)+2)) ((2*m+4)+2) ltac:(clear;lia) ltac:(clear;lia) T4) as Pa.
 pose proof (Ea (S (2*((2*m+4)+2))) (S ((2*m+4)+2)) ltac:(clear;lia) ltac:(clear;lia) ltac:(rewrite T5;f_equal;clear;lia)) as Pb.
 pose proof (Ea (S (S (2*((2*m+4)+2)))) (S ((2*m+4)+2)) ltac:(clear;lia) ltac:(clear;lia) ltac:(rewrite T6;f_equal;clear;lia)) as Pc.
 pose proof (lin3e724_save.saved_price (upperP ka) _ _ _ R D Pa Pb Zr) as S0. cbv zeta in S0. rewrite N2Z.id in S0.
 split;[reflexivity|]. split;[reflexivity|]. change (dP d0) with (upperP ka).
 split;[exact (lin3e722_place.good_fee (upperP ka) _ _ R D Pb Pc)|].
 split;[exact (proj1 S0)|]. split;[exact (proj1 (proj2 R))|exact (proj2 S0)].
Qed.
End Line.
End Mass.
End lin3x17_rootq.

Module lin3x32_rootp.
Import Znumtheory Zpow_facts lin3e35_kap lin3e221_loop lin3e223_place lin3e512_turn lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e288_reserve lin3e42_fast
 lin3e525_tick lin3h15_e505_step lin3h17_e512_turn lin3h17_e546_gate.
Local Open Scope nat_scope.
Section Mass.
Context {LINE_ : lin3h15_base.Line}.
Local Notation hold := lin3e288_reserve.hold.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation RLt := (@lin3h17_e546_gate.rootLimit LINE_).
Section Line.
Variables (n m:nat).
Local Notation ka := (level n).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation C := (4*m+12).
Hypothesis K : 5<=ka.
Hypothesis Lim : forall Q, Q<=C -> RLt ka Q.
Lemma one_adv Q (d:nat) (G:N) :
 @advance LINE_ ka Q (startRow d G)=
 (S d,lin3e525_tick.sixGap (upperP ka),Some (hold (upperP ka) G (lin3e257_gate.outR d0 (@lin3h15_e504_hist.due LINE_ ka Q) d)),None).
Proof. reflexivity. Qed.
Theorem root_slot : lin3i42_link.botOKG (dP d0) (FE,3) (lin3x03_quiet.cutRow n m 1) /\ lin3x07_lend.frontV (lin3x03_quiet.cutRow n m 1)=(FV,3).
Proof.
 assert (E:lin3x03_quiet.cutRow n m 1=@advance LINE_ ka (2*((2*m+4)+2)) (startRow ((2*m+4)+2) (@lin3h17_e512_turn.refund LINE_ ka (2*m+4)))) by reflexivity.
 rewrite one_adv in E. rewrite E. clear E.
 assert (H:forall Q,Q<=2*(2*m+4)+4 -> RLt ka Q) by (intros Q HQ;apply Lim;clear - HQ;lia).
 assert (R:lin3e42_fast.RegA (upperP ka)) by exact (lin3e42_fast.regA_PL ka 1 ltac:(clear - K;lia)).
 assert (D:upperP ka mod 4=0) by (replace (upperP ka) with ((PK ka+2)*4) by (unfold upperP,Pnx;clear;lia);apply Nat.Div0.mod_mul).
 assert (Ea:forall v j,2<=v -> v<=2*(2*m+4)+4 -> j=markerAt 2 v ->
   lin3e722_price.earlyPrice (upperP ka) (lin3e257_gate.outR d0 (@lin3h15_e504_hist.due LINE_ ka v) j)).
 { intros v j L1 U ->. exact (lin3h99_price.early_gen ka v K L1 (H v U)). }
 destruct (lin3h99_price.tops (2*m+4)) as (T1 & T2 & T3 & T4 & T5).
 pose proof (lin3h99_price.refund_gen ka (2*m+4) R D (Ea (2*(2*m+4)+1) (S (2*m+4)) ltac:(clear;lia) ltac:(clear;lia) T1)
   (Ea (2*(2*m+4)+2) (S (2*m+4)) ltac:(clear;lia) ltac:(clear;lia) T2) (Ea (2*(2*m+4)+3) (S (S (2*m+4))) ltac:(clear;lia) ltac:(clear;lia) T3)) as Zr.
 pose proof (Ea (2*((2*m+4)+2)) ((2*m+4)+2) ltac:(clear;lia) ltac:(clear;lia) T4) as (X0 & X1 & _).
 pose proof (lin3i20_kinds.rich_tagged _ _ Zr) as T. rewrite N2Z.id in T.
 change (dP d0) with (upperP ka).
 exact (lin3f54_fee.held_slot (upperP ka) _ _ _ (proj1 R) T X0 X1).
Qed.
End Line.
End Mass.
End lin3x32_rootp.

Module lin3xt6_lser.
Import lin3e221_loop lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e308_test lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e787_stop lin3f01_enter
 lin3f11_walk lin3h94_tail lin3h94_fold lin3h05_origin lin3e227_relay lin3v21_tight.
Theorem facts_threeL o n Q :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S k) in let t:=S d in
 let a:=trailIndexO ka o h in let u:=turnsLeftO o m h in
 let i:=i0K ka+(a-2) in
 first_dateO o ka<=Q -> 2*k+12<=cntA m o ->
 lin3e787_stop.stopSpec ka j d lin3e787_stop.CrossThree ->
 (4<=a /\ firstIndex o h=i0K ka+a /\ expOK i (2+t) /\ (2^pK ka<=1280*Yq ka i (2+t))%Z) /\ valOKh ka (j+2) (2+t).
Proof.
 cbv zeta. intros L _ (_ & _ & Bad). set (d:=twoExtra _) in *. set (j:=nextEight _) in *.
 destruct (lin3h96_stop.stop_index o n Q 2 (S (S (pairsO o Q))) (S d) L ltac:(lia) ltac:(fold d;lia) ltac:(fold d;lia)) as (K & A4 & X & Ei & _ & Lg & Ex).
 fold j d in Lg,Ei. change (2*2) with 4 in Ei. rewrite <-Ei in Bad.
 refine (conj (conj A4 (conj X (conj Ex (lin3f01_enter.cross_fail _ _ _ K _ Ex Bad)))) _);apply (lin3e308_test.four_valid _ _ _ Lg);lia.
Qed.
(* The trail series of CrossThree for either origin. The exact room of the closing gap replaces the price of a full or slack head: the head is slack or
   full (seriesW) or a lean unit (seriesT). *)
Theorem series_threeL o n Q g :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S k) in let t:=S d in
 let a:=trailIndexO ka o h in let u:=turnsLeftO o m h in
 let i:=i0K ka+(a-2) in
 first_dateO o ka<=Q -> 2*k+12<=cntA m o ->
 lin3e787_stop.stopSpec ka j d lin3e787_stop.CrossThree ->
 lin3v09_head.exactRoom ka i t g -> (L6K ka<=g)%N ->
 ((seriesW ka g t (tailSeedO o m+1) u (trlO ka i t g [] (finalPlanO o n h)) \/
   seriesT ka (lin3v21_three.leanGap ka i t g) t (tailSeedO o m+1) u (trlO ka i t g [] (finalPlanO o n h)) /\ (14<tokJ ka (i+2) (t+2))%Z) /\
  1<=u /\ 2*t+2*u<=cntA m o+2 /\ i=j+2) /\
 (4<=a /\ firstIndex o h=i0K ka+a /\ expOK i (2+t) /\ (2^pK ka<=1280*Yq ka i (2+t))%Z) /\ valOKh ka (j+2) (2+t).
Proof.
 cbv zeta. intros L Room Test Ar Pay. pose proof (facts_threeL o n Q L Room Test) as F. cbv zeta in F.
 pose proof F as ((A4 & X & Ex & P) & _). destruct Test as (_ & (En & _) & _). set (d:=twoExtra _) in *.
 destruct (lin3h96_stop.stop_index o n Q 2 (S (S (pairsO o Q))) (S d) L ltac:(lia) ltac:(fold d;lia) ltac:(fold d;lia)) as (K & _ & _ & Ei & Td & _).
 replace (_+2*2) with (nextEight (indexO o Q+8)+2+2) in Ei by lia. apply Nat.add_cancel_r in Ei. rewrite <-Ei in En.
 destruct (lin3v21_stop.stop_series_room o n _ (S d) g A4 X ltac:(lia) ltac:(lia) Ex P Ar (proj2 (lin3e221_blocks.enable_down _ _ _ (S d+1) K En ltac:(lia))) Pay)
  as (S1 & S2 & S3).
 exact (conj (conj S1 (conj S2 (conj (S3 Td) Ei))) F).
Qed.
End lin3xt6_lser.

Module lin3x38_tsite.
Import lin3r_rules lin3b2_rle lin3e221_place lin3e221_loop lin3h94_tail lin3e108_l1s lin3e137_cnt lin3e326_tokens lin3e92_inv lin3e36_res lin3e36_resK
 lin3e368_origin lin3e326_convert lin3e37_lean.
Theorem returned_trailO o n h t m l Rr c nn :
 let ka:=level n in let a:=trailIndexO ka o h in let i:=i0K ka+(a-2) in
 i0K ka+4<=firstIndex o h -> fitsK ka nn -> a<=nn -> 1<=t -> valOKh ka i (t+1) ->
 lin3e368_origin.slot n o h t (Returned m) l (den Rr 0inf) c ->
 (L6K ka<=N.of_nat (m+3))%N /\
 lin3e108_l1s.TrL ka a t (N.of_nat (m+3)) [] Rr (restAt ka o (cntA (S n) o) h l) c.
Proof.
 intros ka a i I F A T V (_ & _ & (Floor & M & ->)).
 fold ka. assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (slot_indexO ka o h I) as (A4 & _ & E & _). fold a in A4,E. fold i in E.
 split;[exact (lin3e326_convert.ample_trail _ _ K M)|].
 unfold walking. rewrite E.
 replace (N.of_nat (5+m)) with (N.of_nat (m+3)+2)%N by lia.
 apply (truncated_walk ka nn a t _ _ _ K F (conj A4 A) T V).
 fold i. rewrite <-E. apply (proj2 Floor). lia.
Qed.
End lin3x38_tsite.

Module lin3xt6_lsite.
(* From the shift to the finished trail for CrossThree, for either origin, with the exact room of CrossThree's own closing gap (lin3xt6_gap.room_any) for
   the full or slack head. *)
Import lin3r_rules lin3b2_rle lin3h05_origin lin3e787_stop lin3e787_after lin3e221_loop lin3e223_place lin3e223_token lin3e227_relay lin3h94_tail
 lin3f01_enter lin3e108_l1s lin3e137_cnt lin3e35_kap lin3e308_test lin3e92_inv lin3e36_res lin3e36_resK lin3e96_ind lin3e368_origin lin3e37_lean
 lin3e220_choice.
Local Notation returned_trailO := lin3x38_tsite.returned_trailO.
Theorem tail_threeL o n Fb Q (Rr:list run) c :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S k) in let a:=trailIndexO ka o h in let i:=i0K ka+(a-2) in
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA (S n) o -> 2*k+12<=cntA (S n) o ->
 fitsK ka (pairBase ka o k+10) ->
 stopSpec ka j d CrossThree -> lin3x28_fsite.fullBandO n o Q ->
 lin3i39_tail.beforeShiftO o n Fb Q (den Rr 0inf) c ->
 exists g cr Rt dst,c -[tm]->+ dst /\
  (L6K ka<=g)%N /\ den Rt 0inf=lin3e136_foldv.itemV (lin3e731_render.Bword (PK ka) cr) (den Rr 0inf) /\
  tailAtO o n (Lres (S n) Fb) h a (S d) g Rt dst /\ lin3x28_fsite.fullPrice ka g cr /\
  lin3v09_head.exactRoom ka i (S d) g /\ (lin3e93_sweep.p4 (P0K ka)<=Z.of_N (lin3v21_three.leanGap ka i (S d) g))%Z /\
  g=N.of_nat (countM ka (j+2) (2+S d)+3).
Proof.
 intros ka k j d h a i L Count Room2 F Test Band Bf.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (lin3v20_arrive.stop_arrival o n Fb Q Rr CrossThree c L Room2 F Test (proj1 Test) Bf) as (A & s & x & mid2 & Path0 & C & Bound & After & Ej).
 fold ka k j d in A,C,Bound,After,Ej. set (w:=lowerGap ka j d (bigToken s x)) in *.
 cbv beta iota zeta delta [afterFirst] in After. fold ka in After. rewrite Ej in After. fold j w in After.
 pose proof Test as (One & (Two & _) & _).
 destruct After as (_ & After). rewrite <-lin3f01_enter.older_runs in After.
 destruct (lin3xt6_lser.facts_threeL o n Q L Room2 Test) as ((A4 & X & Ex & P2) & V2).
 cbv zeta in A4,X,Ex,P2,V2. fold ka k j d in A4,X,Ex,P2,V2. fold h in A4,X,Ex,P2. fold a in A4,X,Ex,P2. fold i in Ex,P2.
 destruct (lin3h96_stop.stop_index o n Q 2 h (S d) L ltac:(unfold h;fold k;lia) ltac:(fold d;lia) ltac:(fold d;lia)) as (_ & _ & _ & Ei2 & _ & Lg & _).
 fold ka a j d i in Ei2,Lg. assert (Ei:i=j+2) by (clear - Ei2;lia).
 assert (Facts:a<=pairBase ka o k+10 /\ i0K ka+4<=firstIndex o h) by (unfold pairBase;rewrite Ej;unfold i in Ei;clear - A4 X Ei;lia).
 destruct Facts as (Ea & I1).
 assert (N:2*h+4<=cntA (S n) o) by (unfold h;(clear - Room2 k; lia)).
 assert (V1:valOKh ka i (S d+1)) by (rewrite Ei;replace (S d+1) with (2+d) by lia;apply (lin3e308_test.four_valid _ _ _ Lg);clear;lia).
 destruct (returned_trailO o n h (S d) _ (Lres (S n) Fb) _ mid2 (pairBase ka o k+10) I1 F Ea ltac:(lia) V1 After) as (Pay & Start).
 fold ka a in Pay,Start.
 assert (Rm:lin3v09_head.exactRoom ka i (S d) (N.of_nat (countM ka i (2+S d)+3)) /\
   (lin3e93_sweep.p4 (P0K ka)<=Z.of_N (lin3v21_three.leanGap ka i (S d) (N.of_nat (countM ka i (2+S d)+3))))%Z).
 { refine (lin3xt6_gap.room_any ka i (S d) K _ _ ltac:(clear;lia) P2);rewrite Ei;[exact V2|exact (proj2 Two)]. }
 match type of Pay with (_ <= ?g0)%N => assert (Rg:lin3v09_head.exactRoom ka i (S d) g0 /\ (lin3e93_sweep.p4 (P0K ka)<=Z.of_N (lin3v21_three.leanGap ka i (S d) g0))%Z)
   by (rewrite Ei;rewrite Ei in Rm;exact Rm) end.
 destruct (lin3v09_head.cross_core o n (Lres (S n) Fb) h a (S d) _ _ mid2 A4 ltac:(clear - d;lia) X N Ex P2 (or_intror (proj1 Rg)) Pay Start)
   as (dst & Run & End).
 pose proof (lin3v08_bill.full_price _ _ _ _ _ _ _ K A C One Two) as Prices.
 eexists. exists (N.of_nat (residueM ka (j+2) (2+S d) w)). eexists. exists dst.
 split.
 { exact (progress_evstep_trans _ _ _ _ Path0 Run). }
 split;[exact Pay|]. split;[exact (lin3f15_child.older_item ka _ Rr)|]. split;[exact End|].
 split;[exact Prices|]. split;[exact (proj1 Rg)|split;[exact (proj2 Rg)|reflexivity]].
Qed.
End lin3xt6_lsite.

Module lin3xt6_line.
(* The line's stop CrossThree for every R up to 5: the pass of the last turn (pass_three_any). *)
Import lin3e83_law Znumtheory Zpow_facts lin3e92_inv lin3e36_res lin3e221_loop lin3e227_relay lin3h05_origin lin3e137_cnt.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
Local Notation PK := lin3e35_kap.PK.
Local Notation P0K := lin3e35_kap.P0K.
Section Three.
Variable (n:nat).
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation kk := (lin3h05_origin.pairsO true QL).
Local Notation jj := (lin3e227_relay.nextEight (lin3h05_origin.indexO true QL+8)).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true QL)))).
Local Notation hh := (S (S kk)).
Local Notation ii := (lin3e36_res.i0K ka+(lin3h94_tail.trailIndexO ka true hh-2)).
Local Notation u2 := (lin3h94_tail.turnsLeftO true (S n) (S (S kk))).
Local Notation frontFull := (lin3x28_full.frontFull n).
Local Notation qeFull := (lin3x28_full.qeFull n).
Lemma three_bandL : 5<=ka -> lin3h05_origin.first_dateO true ka<=QL -> lin3e787_stop.stopSpec ka jj dd lin3e787_stop.CrossThree -> lin3x28_fsite.fullBandO n true QL.
Proof.
 intros K FD (_ & M & _). unfold lin3x28_fsite.fullBandO. cbv zeta.
 pose proof (lin3e308_test.four_valid _ _ _ (lin3v20_tail4.large_line true n QL FD) (jj+2) (S dd) ltac:(clear;lia)) as V.
 pose proof (proj1 (lin3e308_gate.merge_amount ka (jj+2) (S dd) ltac:(clear - K;lia) V) M) as P.
 unfold lin3e308_gate.amount in P.
 pose proof (lin3e92_inv.valOKh_exp ka ltac:(clear - K;lia) _ _ V) as E.
 apply (proj2 (lin3e134_tok.Price.full_or_short ka (jj+2) (2+S dd) ltac:(clear - K;lia) ltac:(clear;lia) E)).
 clear - P K. pose proof (Z.pow_pos_nonneg 2 (pK ka) ltac:(lia) ltac:(unfold pK;lia)). lia.
Qed.
Lemma outL Ev Lc u t : lin3xt6_three.outW (lin3xt6_route.route_even true n Ev Lc) u t=3*PK ka+10+u*(PK ka+3)+t.
Proof. unfold lin3xt6_three.outW,lin3xt6_route.route_even. cbn [lin3xt6_route.rt_w]. unfold lin3h94_tail.tailSeedO. rewrite Ev,Lc. clear. lia. Qed.
Theorem pass_three_any : ka mod 4=1 -> 5<=ka -> lin3h05_origin.first_dateO true ka<=QL -> lin3e787_stop.stopSpec ka jj dd lin3e787_stop.CrossThree ->
 lin3x07_site.passF n (wid n) lin3f27_link.F1 (qeFull+lin3x03_tape.slack frontFull) \/ lin3x07_site.passF n (wid n) frontFull qeFull.
Proof.
 intros Irr K FD Test.
 destruct (lin3v20_room.stop_room n Irr K) as (Ev & Lc & Count & Room2 & Fit & U4 & _).
 assert (N0:2*hh+4<=cntA (S n) true) by (clear - Room2;lia).
 assert (U2:4<=u2).
 { destruct (lin3h94_tail.turns_specO true (S n) hh N0) as (_ & L2).
   destruct (lin3h94_tail.turns_specO true (S n) (S hh) ltac:(clear - Room2;lia)) as (_ & L3).
   rewrite Lc in L2,L3. clear - L2 L3 U4. lia. }
 destruct (lin3xt6_lser.facts_threeL true n QL FD Room2 Test) as ((A4 & Xa & _ & P2) & V2).
 assert (Ei:ii=jj+2).
 { pose proof FD as L. apply lin3h05_origin.correct_dateO in L. unfold lin3h94_tail.trailIndexO,lin3e368_origin.pairBase,lin3e368_origin.firstIndex,lin3h05_origin.pairsO,lin3e227_relay.nextEight,lin3h05_origin.indexO,lin3e36_res.i0K in *.
   pose proof (Nat.Div0.mul_div_le ka 2) as H. clear - L H K. cbn [lin3e368_origin.origin] in *. lia. }
 pose proof Test as (_ & (Two & _) & _).
 set (g0:=N.of_nat (lin3e220_choice.countM ka (jj+2) (2+S dd)+3)).
 assert (Rm:lin3v09_head.exactRoom ka ii (S dd) g0 /\ (lin3e93_sweep.p4 (P0K ka)<=Z.of_N (lin3v21_three.leanGap ka ii (S dd) g0))%Z /\ (lin3e37_lean.L6K ka<=g0)%N).
 { cbv zeta in P2. unfold g0. rewrite Ei in P2 |- *.
   assert (K3:3<=ka) by lia.
   destruct (lin3xt6_gap.room_any ka (jj+2) (S dd) K3 V2 (proj2 Two) ltac:(clear;lia) P2) as (U & V).
   split;[exact U|]. split;[exact V|]. exact (lin3xt6_gap.pay_any ka (jj+2) (S dd) K3 V2 (proj2 Two)). }
 destruct Rm as (Rm & Lr & Pay).
 destruct (lin3xt6_lser.series_threeL true n QL g0 FD Room2 Test Rm Pay) as (([Ser|(Ser & T14)] & U1 & Sm & _) & _ & _).
 - right. intros FbN Rr c Bs.
   destruct (lin3xt6_lsite.tail_threeL true n FbN QL Rr c FD Count Room2 Fit Test (three_bandL K FD Test) Bs)
     as (g & cr & Rt & mid & Run & Pg & H & At & (Rg & Cg & Bc & Cr & Rs) & _ & _ & Eg).
   change (g=g0) in Eg. subst g.
   destruct (lin3x28_ftrail.full_exitO true n FbN hh _ (S dd) g0 cr Rt Rr mid Ev Lc ltac:(clear - K;lia) Xa N0 Ser
     Sm U2 Pay Rg Cg Bc Cr Rs H At) as (dst & Run2 & Md).
   exists dst. exists 3. split;[exact (progress_trans _ _ _ _ Run Run2)|]. split;[left;reflexivity|].
   rewrite lin3x28_full.raw_full. unfold lin3x28_full.frontFull. revert Md. unfold lin3v04_pass.mergedR.
   destruct (Nat.even u2);intro Md;exact Md.
 - left. intros FbN Rr c Bs.
   destruct (lin3xt6_lsite.tail_threeL true n FbN QL Rr c FD Count Room2 Fit Test (three_bandL K FD Test) Bs)
     as (g & cr & Rt & mid & Run & Pg & H & At & (Rg & Cg & Bc & Cr & Rs) & _ & _ & Eg).
   change (g=g0) in Eg. subst g.
   destruct (lin3xt6_three.lean_route true n (lin3xt6_route.route_even true n Ev Lc) FbN hh _ (S dd) g0 cr Rt Rr
     A4 Xa N0 ltac:(clear;lia) Sm U2 Ser T14 Cg Rg Lr Bc Cr H mid At) as (dst & Run2 & Md).
   exists dst. exists 3. split;[exact (progress_trans _ _ _ _ Run Run2)|]. split;[left;reflexivity|].
   rewrite Rs in Md. unfold lin3xt6_three.outP in Md. rewrite outL in Md. cbn [lin3x03_tape.slack]. rewrite Nat.add_0_r,lin3x28_full.raw_full. exact Md.
Qed.
End Three.
End lin3xt6_line.

Module lin3xt6_lnum.
(* The line's stop CrossThree by its number test, 160*1021 y < X <= 1280*1021 y (5/8 < R <= 5), with no condition on the head. The exit size is within 8
   of qeShort. *)
Import Znumtheory Zpow_facts lin3r_rules lin3e35_kap lin3e83_law lin3e227_relay lin3e308_gate lin3e308_test lin3e221_loop lin3e368_origin lin3e787_stop
 lin3h05_origin lin3h92_meter lin3e308_factor.
Local Open Scope nat_scope. Local Open Scope bool_scope. Local Open Scope Z_scope.
Local Opaque pK lin3h92_meter.lastTurnL.
Theorem line_three_spec n :
 let k:=level n in let Q:=lastTurnL k in let y:=measuredL k Q in
 (5<=k)%nat -> (first_dateO true k<=Q)%nat -> 0<y -> 160*1021*y<2^pK k -> 2^pK k<=5*256*1021*y ->
 stopSpec k (nextEight (indexO true Q+8)) (twoExtra (S (S (countO true Q)))) lin3e787_stop.CrossThree.
Proof.
 intros k Q y K FD Y A B.
 pose proof (lin3v20_tail4.large_line true n Q FD) as Lg. fold k in Lg.
 set (i:=nextEight (indexO true Q+8)) in *. set (t:=twoExtra (S (S (countO true Q)))) in *.
 assert (Ei:i=(17+8*(Q+2))%nat) by (unfold i,nextEight,indexO;cbn [origin];clear;lia).
 assert (Et:t=(2+2*(Q+2))%nat) by (unfold t,twoExtra,countO;cbn [origin];clear;lia).
 pose proof (four_valid _ _ _ Lg) as Vd.
 destruct (lin3e308_factor.four_amounts k i t ltac:(clear - K;lia) Lg) as (B1 & C1 & _).
 assert (U:amount k i t=y) by (rewrite Ei,Et;exact (meter_formulaL k (Q+2))).
  cbv beta iota zeta delta [stopSpec].
 rewrite !crossing_amount,merge_amount by (try (clear - K;lia);apply Vd;clear;lia).
 rewrite ?B1,?C1,U. clear - Y A B. generalize dependent (2^pK k). intros. lia.
Qed.
End lin3xt6_lnum.

Module lin3x31_empty.
Import Znumtheory Zpow_facts lin3r_rules lin3b2_rle lin3e221_loop lin3e223_place lin3h05_origin lin3e512_turn lin3h15_e504_hist lin3e20_zone lin3e34_tr
 lin3e525_tick lin3h15_base lin3h15_e505_step lin3h17_e512_turn lin3h17_e546_gate.
Local Open Scope nat_scope.
Local Notation freeAtT := lin3h07_young.freeAtT.
Local Notation kept := lin3e716_rear.kept.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation slotRuns := lin3e729_slots.slotRuns.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation low n := (lin3e257_measured.lowD (level n) 3).
Local Notation seed n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation cutDate := lin3x03_mid.cutDate.
Local Notation cutRow := lin3x03_mid.cutRow.
Definition emptySlot (n C:nat) (v:lin3e257_budget.fields) : lin3e257_budget.fields :=
 let '(mm,G,_,b):=v in (mm,lin3e525_tick.sixGap (upperP (level n)),Some (lin3e716_empty.extraPay (low n) (seed n) C (markerAt 2 C) G),b).
Definition emptyRow (n m t0:nat) : lin3e257_budget.fields := emptySlot n (cutDate m t0) (cutRow n m t0).
Definition emptyRootAt (n m t0:nat) : Prop :=
 (forall Q,Q<cutDate m t0 -> @lin3h17_e546_gate.rootLimit true (level n) Q) /\ ~ @lin3h17_e546_gate.rootLimit true (level n) (cutDate m t0) /\
 lin3h68_root.rootEmptyL true (level n) (cutDate m t0) /\ S (cutDate m t0)<lastTurnL (level n).
Lemma mark_next C : C mod 2=0 -> markerAt 2 (S C)=S (C/2).
Proof.
 intro E. pose proof (Nat.div_mod C 2 ltac:(discriminate)) as D. rewrite E in D.
 unfold lin3e259_index.markerAt. symmetry. apply (Nat.div_unique (S C+1) 2 (S (C/2)) 0);lia.
Qed.
Theorem empty_contact n C G b (T:list run) :
 7<=level n -> C mod 2=0 -> 0<C -> lin3h68_root.firstOverL true (level n) C -> lin3h68_root.rootEmptyL true (level n) C ->
 lin3e664_solid.intact (low n) (seed n) C (markerAt 2 C) ->
 @lin3h15_e505_step.fundsAt true (level n) C (markerAt 2 C,G,None,b) ->
 exists w,lin3e672_lean.walks (upperP (level n)) (@lin3h15_e504_hist.due true (level n) C)
   (@lin3h15_e505_step.line true (level n) C (markerAt 2 C,G,None,b) []) T w T /\
  kept (low n) (seed n) (S C) (markerAt 2 (S C)) T w (slotRuns (upperP (level n)) (emptySlot n C (markerAt 2 C,G,None,b)) T).
Proof.
 intros K Ev C0 F [_ X] Old Fu. rewrite (mark_next C Ev). destruct (lin3x10_root.half_even C Ev) as [E1 _].
 destruct (lin3h70_root.bottom_readyL true (level n) (ltac:(clear - K;lia))) as [V Rap].
 assert (J:markerAt 2 C<=C) by (rewrite E1;pose proof (Nat.Div0.mul_div_le C 2) as Y;clear - Y;lia).
 destruct (lin3e670_full.full_price (low n) (seed n) C (markerAt 2 C) V J X
   (fun i L=>lin3x08_tick.bottom_landL true (level n) C C i K F (le_n _) L)) as [Pay Next].
 assert (W:lin3e594_prefix.saved (low n) (seed n) C (markerAt 2 C)=@lin3h15_e504_class.writes true (level n) C (markerAt 2 C)).
 { apply lin3h90_root.bottom_writesL;[clear - K;lia|exact C0]. }
 destruct (lin3e716_empty.extra_kept (low n) (seed n) C (markerAt 2 C) G b T (proj1 V) Old J Pay
   ltac:(apply lin3e558_quiet.give_stock;rewrite W;exact Fu) Next) as (w & Act & Kp).
 exists w. split.
 - rewrite <-(lin3h70_root.bottom_cashL true (level n) C) by (clear - K;lia).
   unfold lin3h15_e505_step.line,lin3h15_e505_step.frame. rewrite <-W.
   exact (lin3x08_tick.goes_walk _ _ _ _ _ Act).
 - rewrite E1 in Kp at 1. exact Kp.
Qed.
Theorem empty_refusal n C G b (FbN:N) X (T:list run) (post:list lev) (c:Q*tape) :
 7<=level n -> C mod 2=0 -> lin3h05_origin.first_dateO true (level n)<=C -> 0<C ->
 lin3h68_root.firstOverL true (level n) C -> lin3h68_root.rootEmptyL true (level n) C -> S C<lastTurnL (level n) ->
 lin3e664_solid.intact (low n) (seed n) C (markerAt 2 C) ->
 @lin3h15_e505_step.fundsAt true (level n) C (markerAt 2 C,G,None,b) ->
 freeAtT n FbN T C (@lin3h15_e505_step.line true (level n) C (markerAt 2 C,G,None,b) post) c ->
 runsZ (Pnx (upperP (level n))) post T=X ->
 exists dst,c -[tm]->+ dst /\ lin3x03_root.atRefusalV n (S C) (emptySlot n C (markerAt 2 C,G,None,b)) FbN X dst.
Proof.
 intros K Ev FD C0 F Em Late Old Fu Fr Eq.
 destruct (empty_contact n C G b X K Ev C0 F Em Old Fu) as (w & Act & Kp).
 assert (Fr1:freeAtT n FbN X C (@lin3h15_e505_step.line true (level n) C (markerAt 2 C,G,None,b) []) c).
 { refine (lin3x03_site.free_split n FbN T C _ c _ _ Fr _).
   unfold lin3h15_e505_step.line,lin3h15_e505_step.frame. cbn [lin3e34_tr.lvOf lin3e20_zone.runsZ]. rewrite Eq. reflexivity. }
 exact (lin3x10_root.over_refusal n C K _ _ FbN _ _ c _ _
   (lin3x08_ready.ready_after n C K F Late) FD Fr1 Act Kp).
Qed.
Lemma even_row n m t0 : t0=0 \/ t0=2 -> exists G b,cutRow n m t0=(markerAt 2 (cutDate m t0),G,None,b).
Proof.
 intros [->| ->].
 - replace (markerAt 2 (cutDate m 0)) with (2*m+4+2) by (unfold lin3e259_index.markerAt,lin3x03_mid.cutDate;apply (Nat.div_unique _ 2 _ 1);clear;lia).
   eexists _,_. reflexivity.
 - replace (markerAt 2 (cutDate m 2)) with (S (2*m+4+2)) by (unfold lin3e259_index.markerAt,lin3x03_mid.cutDate;apply (Nat.div_unique _ 2 _ 1);clear;lia).
   eexists _,_.
   change (cutRow n m 2) with (@lin3h15_e505_step.advance true (level n) (S (2*((2*m+4)+2))) (@lin3h15_e505_step.advance true (level n) (2*((2*m+4)+2))
     (startRow ((2*m+4)+2) (@lin3h17_e512_turn.refund true (level n) (2*m+4))))).
   rewrite lin3h99_nine.two_adv. reflexivity.
Qed.
Lemma even_date m t0 : t0=0 \/ t0=2 -> cutDate m t0 mod 2=0.
Proof.
 intros [->| ->];unfold lin3x03_mid.cutDate.
 - replace (2*(2*m+4+2)+0) with ((2*m+6)*2) by (clear;lia). apply Nat.Div0.mod_mul.
 - replace (2*(2*m+4+2)+2) with ((2*m+7)*2) by (clear;lia). apply Nat.Div0.mod_mul.
Qed.
Theorem root_empty n m t0 : 7<=level n -> t0=0 \/ t0=2 -> emptyRootAt n m t0 ->
 (forall Q,Q<cutDate m t0 -> lin3h05_origin.roomAtO true n Q) ->
 lin3w09_root.rootPart n m (S (cutDate m t0)) (emptyRow n m t0).
Proof.
 intros K T0 (Lim & Over & Em & Late) Room FbN X c (T1 & post1 & Fr & Y & W2).
 assert (T3:t0<=3) by (clear - T0;lia).
 assert (C0:0<cutDate m t0) by (unfold lin3x03_mid.cutDate;clear;lia).
 assert (F:lin3h68_root.firstOverL true (level n) (cutDate m t0)) by (split;[exact Lim|exact Over]).
 destruct (lin3x03_root.root_quietC n m t0 T3 ltac:(lia) Lim Room FbN T1 post1 c Y Fr) as (c3 & Run3 & (Far & _ & Fu & So)).
 fold (cutRow n m t0) in Far,Fu. unfold emptyRow.
 destruct (even_row n m t0 T0) as (G & b & E).
 change (freeAtT n FbN T1 (cutDate m t0) (@lin3h15_e505_step.line true (level n) (cutDate m t0) (cutRow n m t0) post1) c3) in Far.
 change (@lin3h15_e505_step.fundsAt true (level n) (cutDate m t0) (cutRow n m t0)) in Fu.
 rewrite E in Far,Fu |- *.
 assert (I0:lin3e664_solid.intact (low n) (seed n) (cutDate m t0) (markerAt 2 (cutDate m t0))).
 { unfold lin3e664_solid.intact. rewrite lin3h90_root.bottom_writesL;[exact So|clear - K;lia|exact C0]. }
 assert (FD:lin3h05_origin.first_dateO true (level n)<=cutDate m t0).
 { exact (lin3x03_site.date_early n (cutDate m t0) ltac:(lia) Lim Over). }
 destruct (empty_refusal n (cutDate m t0) G b FbN X T1 post1 c3 K (even_date m t0 T0) FD C0 F Em Late I0 Fu Far W2) as (dst & Run4 & At).
 exists dst. split;[exact (evstep_trans _ _ _ _ Run3 (progress_evstep _ _ _ Run4))|exact At].
Qed.
Theorem empty_ready n m t0 : 7<=level n -> t0=0 \/ t0=2 -> emptyRootAt n m t0 -> lin3x08_ready.rootReady n (S (cutDate m t0)).
Proof. intros K T0 (Lim & Over & _ & Late). exact (lin3x08_ready.ready_after n _ K (conj Lim Over) Late). Qed.
End lin3x31_empty.

Module lin3x31_guard.
Import Znumtheory Zpow_facts lin3e27_merge lin3e35_kap lin3e9_unit lin3e221_loop lin3e93_sweep lin3e223_place lin3e512_turn lin3h15_e504_hist lin3e41_tow
 lin3e20_zone lin3e42_fast lin3h17_e512_turn lin3h17_e546_gate.
Local Open Scope nat_scope.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation RLt := (@lin3h17_e546_gate.rootLimit true).
Local Notation p4 := lin3e93_sweep.p4.
Lemma held_range n C : 7<=level n -> lin3h68_root.firstOverL true (level n) C -> lin3h68_root.rootEmptyL true (level n) C ->
 (0<=valueAt (lin3e257_measured.lowD (level n) 3) (@lin3h15_e504_hist.due true (level n) 0) C (markerAt 2 C)<=APz (upperP (level n)))%Z.
Proof.
 intros K F [_ X]. split;[|exact X].
 pose proof (lin3x08_ready.spentL true (level n) C K F) as Sp. cbv zeta in Sp.
 destruct (lin3h70_root.bottom_readyL true (level n) (ltac:(clear - K;lia))) as [_ Rap]. destruct Rap as (_ & _ & M0 & _).
 clear - Sp M0. lia.
Qed.
Lemma middle_big ka y : 7<=ka -> (0<=y)%Z -> (65*p4 (upperP ka)+4<=Z.of_N (lin3e735_fee.middleFee (upperP ka) y))%Z.
Proof.
 intros K Y0. pose proof (lin3e42_fast.regA_PL ka 1 ltac:(clear - K;lia)) as RA. change (lin3e42_fast.RegA (upperP ka)) in RA.
 pose proof (lin3e722_cap.og_full (upperP ka) RA) as O. cbv zeta in O.
 pose proof (lin3e38_sz.A_big (upperP ka) (proj1 RA)) as Ab.
 unfold lin3e735_fee.middleFee. rewrite lin3e93_sweep.p4_eq.
 revert Y0 O Ab. generalize (lin3e27_merge.OGc (S (upperP ka)) (KR (upperP ka)) true),(4^Z.of_nat (upperP ka))%Z.
 intros o A Y0 O Ab. rewrite Z2N.id by nia. nia.
Qed.
Section Slots.
Variables (n m:nat).
Local Notation ka := (level n).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Hypothesis K : 7<=ka.
Lemma reg_up : lin3e38_sz.RegSz (upperP ka).
Proof. exact (lin3e38_lvl.regPL ka 1 ltac:(clear - K;lia)). Qed.
Lemma big_up : 128<=upperP ka.
Proof.
 pose proof (proj1 (lin3e707_token.large_scale ka ltac:(clear - K;lia))) as S1. revert S1. unfold upperP,Pnx,PK. generalize (P0K ka). clear. intros. lia.
Qed.
Theorem empty_slot0 : lin3x31_empty.emptyRootAt n m 0 ->
 lin3i42_link.botOKG (dP d0) (FE,3) (lin3x31_empty.emptyRow n m 0) /\ lin3x07_lend.frontV (lin3x31_empty.emptyRow n m 0)=(FV,3).
Proof.
 intros (Lim & Over & Em & _). pose proof (held_range n _ K (conj Lim Over) Em) as X.
 assert (Ec:lin3x03_mid.cutDate m 0=S (4*m+11)) by (unfold lin3x03_mid.cutDate;clear;lia).
 pose proof (proj1 (@lin3x15_rootz.root_slot true n m ltac:(clear - K;lia) ltac:(intros Q H;apply Lim;rewrite Ec;clear - H;lia))) as Sl.
 unfold lin3x31_empty.emptyRow.
 change (lin3x03_mid.cutRow n m 0) with (startRow ((2*m+4)+2) (@lin3h17_e512_turn.refund true ka (2*m+4))) in Sl |- *.
 destruct Sl as [T _]. cbn [lin3x31_empty.emptySlot startRow]. rewrite lin3v15_empty.extra_hold. change (dP d0) with (upperP ka) in T |- *.
 revert T X. generalize (@lin3h17_e512_turn.refund true ka (2*m+4)),(valueAt d0 (@lin3h15_e504_hist.due true ka 0) (lin3x03_mid.cutDate m 0) (markerAt 2 (lin3x03_mid.cutDate m 0))).
 intros G x [[G0 G1] Gr] X. pose proof reg_up as R.
 pose proof (lin3f54_fee.next_scale (upperP ka)) as S4. pose proof (lin3e714_train.big_price (upperP ka) big_up) as B.
 assert (Lo:(64*p4 (upperP ka)+4<=Z.of_N G)%Z) by (clear - G0 S4 B;lia).
 destruct (lin3v15_empty.hold_cap (upperP ka) G x R Lo X) as [_ [H0 H1]]. pose proof (lin3v15_empty.hold_res (upperP ka) G x R Lo X) as Hr.
 split.
 - split;[reflexivity|]. split;[discriminate|]. split;[reflexivity|]. unfold lin3i42_link.feeRange. clear - H0 H1 G0 G1 S4 B. lia.
 - unfold lin3x07_lend.frontV. cbn [lin3i42_link.botG fst snd]. rewrite Hr,Gr. reflexivity.
Qed.
Theorem empty_slot2 : lin3x31_empty.emptyRootAt n m 2 ->
 lin3i42_link.botOKG (dP d0) (FE,3) (lin3x31_empty.emptyRow n m 2) /\ lin3x07_lend.frontV (lin3x31_empty.emptyRow n m 2)=(F1,3).
Proof.
 intros (Lim & Over & Em & _). pose proof (held_range n _ K (conj Lim Over) Em) as X.
 assert (Ec:lin3x03_mid.cutDate m 2=S (4*m+13)) by (unfold lin3x03_mid.cutDate;clear;lia).
 assert (Lm:forall Q,Q<=4*m+13 -> RLt ka Q) by (intros Q H;apply Lim;rewrite Ec;clear - H;lia).
 pose proof (proj1 (@lin3x14_rootg.root_slot true n m ltac:(clear - K;lia) Lm)) as Sl.
 pose proof (@lin3h99_price.early_gen true ka (2*(2*m+4)+5) ltac:(clear - K;lia) ltac:(clear;lia) (Lm (2*(2*m+4)+5) ltac:(clear;lia))) as [Y0 _].
 replace (markerAt 2 (2*(2*m+4)+5)) with (S ((2*m+4)+2)) in Y0 by (unfold lin3e259_index.markerAt;apply (Nat.div_unique _ 2 _ 0);clear;lia).
 unfold lin3x31_empty.emptyRow. rewrite lin3x14_rootg.root_form,lin3h99_nine.two_adv in Sl |- *.
 cbn [lin3x31_empty.emptySlot]. rewrite lin3v15_empty.extra_hold. change (dP d0) with (upperP ka) in Sl |- *.
 pose proof (middle_big ka _ K Y0) as Big.
 cbn [lin3i42_link.botOKG] in Sl. destruct Sl as (_ & D4 & Ga & Pb & Ch & Rb).
 revert Ga Pb Rb Big X.
 generalize (lin3e735_fee.middleFee (upperP ka) (lin3e257_gate.outR d0 (@lin3h15_e504_hist.due true ka (2*(2*m+4)+5)) (S ((2*m+4)+2)))),
  (valueAt d0 (@lin3h15_e504_hist.due true ka 0) (lin3x03_mid.cutDate m 2) (markerAt 2 (lin3x03_mid.cutDate m 2))).
 intros G x [[G0 G1] Gr] Pb Rb Big X. pose proof reg_up as R.
 pose proof (lin3e714_train.big_price (upperP ka) big_up) as B.
 destruct (lin3v15_empty.hold_cap (upperP ka) G x R ltac:(clear - Big B;lia) X) as [_ [H0 H1]].
 pose proof (lin3v15_empty.hold_res (upperP ka) G x R ltac:(clear - Big B;lia) X) as Hr.
 split;[|reflexivity]. split;[reflexivity|]. split;[reflexivity|].
 split;[|exact (conj Pb (conj Ch Rb))]. split;[clear - H0 H1 Big G1 B;lia|]. rewrite Hr. exact Gr.
Qed.
End Slots.
Section Line.
Variables (n C:nat).
Local Notation ka := (level n).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation r0 := (@lin3h15_e504_hist.due true ka 0).
Hypothesis K : 7<=ka.
Hypothesis Empty : lin3h68_root.rootEmptyL true ka C.
Lemma under_all j : j<=C/2 -> (valueAt d0 r0 C j<=APz (dP d0))%Z.
Proof.
 intro J. destruct Empty as [Ev X]. rewrite (proj1 (lin3x10_root.half_even C Ev)) in X. destruct (lin3h70_root.bottom_readyL true ka (ltac:(clear - K;lia))) as [V _].
 pose proof (Nat.Div0.mul_div_le C 2) as H.
 refine (Z.le_trans _ _ _ (lin3e573_order.mark_order d0 r0 C j C (C/2) (proj1 V) (proj1 (proj2 (proj2 V))) _ _ (le_n _) J) X);clear - J H;lia.
Qed.
End Line.
End lin3x31_guard.

Module lin3x11_guard.
Import Znumtheory Zpow_facts lin3e27_geo lin3e35_kap lin3e221_loop lin3e41_tow lin3e20_zone.
Local Open Scope nat_scope.
Local Notation up9 := (lin3e514_deficit.upstairs (level 5)).
Local Notation P4 := (Pnx up9).
Local Notation valueAt := lin3e573_order.valueAt.
Lemma third_marker d r u j : lin3e41_tow.LvD d -> (0<=dkap d)%Z -> (3<=dlam d)%Z -> S j<=u -> (0<=valueAt d r u (S j))%Z -> (3*valueAt d r u j<=valueAt d r u (S j))%Z.
Proof.
 intros D Kp L J Pos. pose proof (lin3e573_order.mass_mark d r u j D ltac:(clear - J;lia)) as A. pose proof (lin3e573_order.mass_mark d r u (S j) D J) as B.
 assert (G:(lin3e555_order.gainAt (dlam d) u (S j)*dlam d=lin3e555_order.gainAt (dlam d) u j*lin3e27_geo.muL (dlam d))%Z).
 { unfold lin3e555_order.gainAt. replace (u-j) with (S (u-S j)) by (clear - J;lia). rewrite !Nat2Z.inj_succ,!Z.pow_succ_r by (clear;lia). ring. }
 set (l:=dlam d) in *. set (c:=lin3e573_order.capital d r) in *.
 assert (E:((lin3e573_order.capital d (valueAt d r u (S j)))*l=(lin3e573_order.capital d (valueAt d r u j))*(4*l-3))%Z).
 { rewrite A,B. unfold lin3e27_geo.muL in G.
   replace (lin3e555_order.gainAt l u (S j)*c*l)%Z with (lin3e555_order.gainAt l u (S j)*l*c)%Z by ring. rewrite G. ring. }
 unfold lin3e573_order.capital,lin3e27_geo.vL in E. fold l in E.
 revert E Pos Kp L. generalize (valueAt d r u (S j)) (valueAt d r u j) (dkap d) l. clear. intros y x k l E Pos Kp L.
 destruct (Z.le_gt_cases (3*x) y) as [Z|Z];[exact Z|exfalso].
 assert (X0:(0<=x)%Z) by lia.
 assert (P1:(0<=x*(l-3))%Z) by (apply Z.mul_nonneg_nonneg;lia).
 assert (P2:(0<(l-1)*(x*(l-3)+l+3*k))%Z) by (apply Z.mul_pos_pos;lia).
 assert (P3:(((l-1)*y+k)*l<=((l-1)*(3*x-1)+k)*l)%Z).
 { apply Z.mul_le_mono_nonneg_r;[lia|]. apply Z.add_le_mono_r. apply Z.mul_le_mono_nonneg_l;lia. }
 rewrite E in P3. assert (P4:(((l-1)*x+k)*(4*l-3)-((l-1)*(3*x-1)+k)*l=(l-1)*(x*(l-3)+l+3*k))%Z) by ring. lia.
Qed.
End lin3x11_guard.

Module lin3xv4_read.
(* The main register reads the slot that a leaned visit left, for any slot (G,a,b): bare gap G, fee a or none, word b or none. Register only: no level
   and no row.
   the slot begins with the six gaps P..K+1, the gap 3D+12, the train of size K+1 and the rest g = G-4D-12 (D = toll - price)
   slotRead a b : what is asked of the rest, the fee and the word
   slot_low reads that slot for either register. The growth is growH, with one margin level. *)
Import Individual62 lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e105_skel lin3e111_marg lin3e227_upper lin3e525_tick lin3e707_cost lin3e714_reserve
 lin3e714_step lin3e714_train lin3e718_object lin3e93_sweep lin3f10_guard lin3f27_link lin3i03_meter.
Local Opaque p4 BQ.
Lemma rest_res P x G v : (0<=v)%Z -> (v<=Z.of_N G-4*(tollL P-x)-12)%Z -> rN (Z.to_N (Z.of_N G-4*(tollL P-x)-12))=rN G.
Proof.
 intros V0 V. unfold rN. apply Nat2Z.inj. rewrite !N_nat_Z,!N2Z.inj_mod,Z2N.id by lia. change (Z.of_N 4) with 4%Z.
 replace (Z.of_N G-4*(tollL P-x)-12)%Z with (Z.of_N G+(-(tollL P-x)-3)*4)%Z by ring. apply Z_mod_plus_full.
Qed.
(* h is the head digit (1: the line's register, 0: the child's), v any number that no register size below the limit exceeds; the gaps and the rest are at least v. *)
Section Slot.
Variables (h P K:nat) (x:Z) (G:N) (v:Z).
Local Notation D := (tollL P-x)%Z.
Local Notation leadU := (lin3exi_bottom.leadU P K x).
Local Notation g := (Z.to_N (Z.of_N G-4*D-12)).
Hypothesis H1 : h<=1.
Hypothesis Big : 976<=P.
Hypothesis KP : 1<=K<P.
Hypothesis W0 : (0<=v<=p4 P)%Z.
Hypothesis Co : forall y,y<=limit P -> (BQ y<=v)%Z.
Hypothesis Fit : Forall (fun h=>(v<=Z.of_N h<=64*p4 (Pnx P))%Z) leadU.
Hypothesis Gw : (v<=Z.of_N G-4*D-12<=64*p4 (Pnx P))%Z.
Lemma shape a b T : trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K a b T)=trailRuns leadU (runsA K (Some g) (runsA P a (runsB P b T))).
Proof. reflexivity. Qed.
Theorem read_fee mg y q s : rOK (mg+1) -> (p4 P<=Z.of_N y<=64*p4 (Pnx P))%Z -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P ->
 margin (mg+1) (p4 (Pnx P)) KV h (q+P+5) 2 s ->
 exists e,vobj s (OA ([]++dtsN P) y)=Some e /\ margin (mg+1) (p4 (Pnx P)) KV h (q+2*P+7) (rN y) e.
Proof.
 intros R1 [Ya Yb] Q Lim H3. set (C:=Pnx P) in *.
 destruct (lin3exi_bottom.size_facts P Big) as (w & EW & Ew & Wp & _).
 assert (R:(1<=mg+1)%Z) by (unfold rOK in R1;lia).
 assert (Mono:(p4 P<=p4 C)%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;unfold C,Pnx;lia).
 assert (Y1:(64<=p4 C)%Z) by lia.
 assert (Cost:forall j,j<=3*P+12 -> (BQ (q+j)<=w)%Z).
 { intros j J. pose proof (fine_cost P (q+j) ltac:(lia) ltac:(unfold limit in *;lia)). lia. }
 pose proof (limit_mono P C ltac:(unfold C,Pnx;lia)) as LC.
 pose proof (lin3exi_bottom.six_rng P (P-1) Big ltac:(lia) ltac:(lia)) as S1. rewrite <-Ew in S1.
 pose proof (Cost (P+5) ltac:(lia)) as C3. replace (q+P+5) with (q+(P+5)) in H3 by lia.
 destruct (lin3e714_step.rejoin_two (mg+1) (p4 C) h (q+(P+5)) s (sixGap (P-1)) R Y1 ltac:(clear - Big C C3 EW Mono Wp;lia) ltac:(clear - Big C Q;lia) H3 ltac:(clear - C3 S1;lia) ltac:(clear - Big C EW Mono S1 Wp;lia)) as (s4 & E4 & H4).
 unfold sixGap in H4. rewrite lin3e111_int.six_res in H4.
 destruct (scale_six (mg+1) C KE h (P-1) R ltac:(unfold C,Pnx;(clear - Big;lia)) ltac:(discriminate) ltac:(unfold C,Pnx;(clear - Big;lia)) (q+(P+5)) s4 ltac:(unfold C,Pnx in Q|-*;(clear - Big Q;lia)) ltac:(clear - Big C LC Lim;lia) H4) as (s5 & E5 & H5).
 replace (q+(P+5)+(P-1)) with (q+(2*P+4)) in H5 by lia. pose proof (Cost (2*P+4) ltac:(lia)) as C5.
 destruct (bank_end (mg+1) (p4 C) KE h (q+(2*P+4)) s5 y KV h (3+(q+(2*P+4))) R ltac:(lia) Y1 ltac:(lia) ltac:(discriminate) H5 ltac:(lia) ltac:(lia) eq_refl) as (s6 & E6 & H6).
 replace (3+(q+(2*P+4))) with (q+2*P+7) in H6 by lia.
 exists s6. split;[|exact H6]. replace P with (S (P-1)) at 1 by lia. cbn [vobj app dtsN vtrain]. unfold sixGap in E4. rewrite E4,E5. exact E6.
Qed.
Definition wordAt (r:nat) (b:option N) : Prop := match b with
 | None => r=3
 | Some sv => r=1 /\ lin3e723_intro.priceB P sv /\ lin3e39_sz.ChSz P /\ lin3e723_intro.residueB P sv=3 end.
Definition slotRead (a b:option N) : Prop := match a with
 | None => wordAt (rN G) b
 | Some y => rN G=2 /\ (p4 P<=Z.of_N y<=64*p4 (Pnx P))%Z /\ wordAt (rN y) b end.
Definition frontL (b:option N) : front := match b with None => FV | Some _ => F1 end.

Definition growH (a b:option N) : nat := match a with None => P+5 | Some _ => 2*P+7 end+match b with None => 0 | Some _ => 2*P+(3+h) end.
Lemma word_end mg b r q s : rOK (mg+1) -> wordAt r b -> 65<=q -> q+2*P+4<=limit P -> margin (mg+1) (p4 (Pnx P)) KV h q r s ->
 exists obj len e,lin3i03_meter.StepM s obj len e /\ margin (mg+1) (p4 (Pnx P)) (fK (frontL b)) (lin3xu3_core.digit (frontL b) h) (q+match b with None => 0 | Some _ => 2*P+(3+h) end) 3 e /\ forall T,den (runsB P b T) 0inf=obj (den T 0inf).
Proof.
 intros R1 W Lq Lim M. destruct b as [sv|];cbn [wordAt frontL lin3xu3_core.digit fK] in *.
 - destruct W as (-> & Pb & Ch & Rb). pose proof (limit_mono P (2*P+1) ltac:(lia)) as L2.
   rewrite (Nat.add_assoc (2*P)). exact (lin3ya4_miss1.older_word h P H1 sv (mg+1) q s Ch Pb Rb R1 Lq ltac:(unfold lin3e723_train.wideEnough;lia) M).
 - subst r. do 2 eexists. exists s. split;[exact (lin3xu3_core.nilX s)|]. split;[rewrite Nat.add_0_r;exact M|reflexivity].
Qed.
Theorem read_slot mg a b q s : rOK mg -> rOK (mg+1) -> slotRead a b -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+(match a with None=>3 | Some _=>4 end)*P+12<=limit P -> lin3xu3_core.frontX h mg P q s ->
 exists obj len e,lin3i03_meter.StepM s obj len e /\ margin (mg+1) (p4 (Pnx P)) (fK (frontL b)) (lin3xu3_core.digit (frontL b) h) (q+growH a b) 3 e /\
  forall T,den (trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K a b T)) 0inf=obj (den T 0inf).
Proof.
 intros R0 R1 W Q Lim H. destruct (lin3xt2_read.tail_shape P K x Big KP) as (Ll & Lr).
 destruct (lin3exi_bottom.lead_read h mg P v (sixGap P) (lin3xt2_read.tailGs P K x) K g q s R0 R1 ltac:(lia) (proj2 W0) Co Fit (fun b=>Lr _) ltac:(lia) ltac:(rewrite Z2N.id;lia) Q ltac:(cbn [length];destruct a;lia) H) as (e & O & M).
 rewrite (rest_res P x G v (proj1 W0) (proj1 Gw)) in M. replace (q+(length (sixGap P::lin3xt2_read.tailGs P K x)+K+3)) with (q+P+5) in M by (cbn [length];lia). pose proof (fullM_motion _ _ _ _ O) as S1. unfold growH. destruct a as [y|];cbn [slotRead] in W.
 - destruct W as (Rg & Yr & Wb). rewrite Rg in M. destruct (read_fee mg y q e R1 Yr Q ltac:(lia) M) as (f & O2 & M2).
   destruct (word_end mg b (rN y) (q+2*P+7) f R1 Wb ltac:(lia) ltac:(lia) M2) as (o3 & l3 & e3 & Run & At & Dn).
   do 2 eexists. exists e3. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ S1 (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ O2) Run))|]. split;[rewrite Nat.add_assoc,(Nat.add_assoc q);exact At|].
   intro T. rewrite shape,(view_unit leadU K g _ ltac:(lia)). change (runsA P (Some y) (runsB P b T)) with (trailRuns [] (runsA P (Some y) (runsB P b T))). rewrite (view_unit [] P y _ ltac:(lia)),Dn. reflexivity.
 - destruct (word_end mg b (rN G) (q+P+5) e R1 W ltac:(lia) ltac:(lia) M) as (o3 & l3 & e3 & Run & At & Dn).
   do 2 eexists. exists e3. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ S1 Run)|]. split;[rewrite Nat.add_assoc,(Nat.add_assoc q);exact At|].
   intro T. rewrite shape,(view_unit leadU K g _ ltac:(lia)). cbn [runsA]. rewrite Dn. reflexivity.
Qed.
End Slot.
(* a big gap G leaves a big rest *)
Lemma rest_big P x G : 976<=P -> (3*lin3e227_upper.tollL P-3*x<=8*4^Z.of_nat P+100*Z.of_nat P)%Z -> (x<=tollL P)%Z -> (4^Z.of_nat P<=lin3e9_unit.KR P)%Z -> (lin3e9_unit.KR P+tollL P<=Z.of_N G)%Z -> (Z.of_N G<=64*p4 (Pnx P))%Z ->
 (p4 (P-10)<=Z.of_N G-4*(tollL P-x)-12<=64*p4 (Pnx P))%Z.
Proof. intros Big Lo Hx KRb Gl Gh. destruct (lin3exi_bottom.size_facts P Big) as (w & E & Ew & Wp & T1 & T2 & S0). rewrite <-p4_eq in Lo,KRb. rewrite <-Ew. lia. Qed.
(* prices up to 10.66 X: v = 4^(P-10) *)
Section Low.
Variables (P K:nat) (x:Z).
Hypothesis Big : 976<=P.
Hypothesis Lo : (3*lin3e227_upper.tollL P-3*x<=8*4^Z.of_nat P+100*Z.of_nat P)%Z.
Hypothesis Hi : (100*x<=1066*4^Z.of_nat P)%Z.
Hypothesis KP : 1<=K<P.
Hypothesis Dk : (0<=lin3e108_end.UKg K-(lin3e108_end.UKg P-x))%Z.
Lemma low_facts : (0<=p4 (P-10)<=p4 P)%Z /\ (forall y,y<=limit P -> (BQ y<=p4 (P-10))%Z) /\ Forall (fun h=>(p4 (P-10)<=Z.of_N h<=64*p4 (Pnx P))%Z) (lin3exi_bottom.leadU P K x).
Proof.
 destruct (lin3exi_bottom.size_facts P Big) as (w & E & Ew & Wp & _). rewrite <-Ew. split;[lia|]. split;[intros y Y;pose proof (fine_cost P y ltac:(lia) Y);lia|]. rewrite Ew.
 assert (Mono:(p4 P<=p4 (Pnx P))%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;unfold Pnx;lia).
 eapply Forall_impl;[|exact (Forall_cons _ (lin3exi_bottom.six_rng P P Big ltac:(lia) (le_n _)) (proj1 (lin3xt2_read.tail_ok P K x Big Lo Hi KP Dk)))]. cbv beta. intros;lia.
Qed.
Variable G:N.
Hypothesis Gg : (p4 (P-10)<=Z.of_N G-4*(tollL P-x)-12<=64*p4 (Pnx P))%Z.
Theorem read_low h mg a b q s : h<=1 -> rOK mg -> rOK (mg+1) -> slotRead P G a b -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+12<=limit P -> lin3xu3_core.frontX h mg P q s ->
 exists obj len e,lin3i03_meter.StepM s obj len e /\ margin (mg+1) (p4 (Pnx P)) (fK (frontL b)) (lin3xu3_core.digit (frontL b) h) (q+growH h P a b) 3 e /\
  forall T,den (trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K a b T)) 0inf=obj (den T 0inf).
Proof. destruct low_facts as (F1 & F2 & F3). intros H1 R0 R1 W Q Lim. exact (read_slot h P K x G _ H1 Big KP F1 F2 F3 Gg mg a b q s R0 R1 W Q ltac:(destruct a;lia)). Qed.
Theorem slot_low h mg a b : h<=1 -> rOK mg -> rOK (mg+1) -> slotRead P G a b -> lin3xu3_core.eRead h P mg (frontL b) (fun T=>trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K a b T)).
Proof.
 intros H1 R0 R1 W. apply (lin3xu3_core.exact_read _ h (growH h P a b));[unfold growH;destruct a,b;lia|]. intros q s Q Lim Fr. exact (read_low h mg a b q s H1 R0 R1 W Q ltac:(lia) Fr).
Qed.
End Low.
End lin3xv4_read.

Module lin3xs8_rise.
(* the arrival after the full fourth merge, with the wide child test. *)
Import Individual62 lin3r_rules lin3e221_loop lin3e526_path lin3e700_space lin3e91_chain lin3b2_rle lin3e712_rest lin3e787_stop lin3e787_pair lin3e9_unit
 lin3xs8_carry lin3xs8_full lin3xs8_cap lin3xs8_bal lin3e220_choice lin3e703_open lin3e224_rear lin3e222_child lin3e222_pair lin3e223_eight lin3e223_place
 lin3b1_jump lin3e20_zone lin3e223_cycle lin3e227_relay lin3e368_origin lin3e36_res lin3e96_ind lin3e137_cnt lin3e224_class lin3e230_enter lin3e540_touch
 lin3e35_kap lin3t_round lin3e93_sweep.
Local Opaque previousGaps.
Definition upperArrivalW n Fb Q out c :=
 let ka:=level n in let i:=20+8*Q in let t:=3+2*Q in
 let j:=i+8 in let d:=S (S t) in
 carryWide ka j d /\
 (0<signedM ka (j+6) (2+S (S d)) (produced ka j d))%Z /\
 exists u x Y,carryData ka j d u x /\
 (u<=2*LpN (S (upperP ka)))%N /\
 (p4 (upperP ka)<=2*Z.of_N Y)%Z /\
 (Z.of_N Y-Z.of_N (bOf (S (upperP ka)) u)=atDate ka Q)%Z /\
 c=upAt (upperP ka) (freeLeft n Fb Q) u x Y out.
Definition upWithW n q T c :=
 upperArrivalW n (Fb1R (S n)) (S q) (den (trailRuns (previousGaps (level n) q) T) 0inf) c.

Theorem rise_full n Q rear c :
 let ka:=level n in
 partialSpace n Q -> mergeFull ka (20+8*(Q+2)) (3+2*(Q+2)) ->
 pairSite n Q rear MergeFour c ->
 exists dst,c -[tm]->+ dst /\ upWithW n Q rear dst.
Proof.
 intros ka (L & Count & F) B (A & s & m & C & _ & Bound & Data & Eq).
 fold ka in L,F,A,C,Bound,Data,Eq. assert (K:3<=ka) by (unfold ka,level;lia).
 set (Fb:=Fb1R (S n)) in *.
 set (i:=20+8*Q) in *. set (t:=3+2*Q) in *. set (k:=18+4*Q) in *.
 set (b:=i+8) in *. set (u:=S (S t)) in *.
 set (out:=den (trailRuns (previousGaps ka Q) rear) 0inf) in *.
 assert (E:firstIndex false k=nextEight b) by (unfold firstIndex,k,origin,nextEight,b,i;lia).
 rewrite E in Bound,Data,Eq.
 replace (20+8*(Q+2)) with (nextEight b) in B by (unfold nextEight,b,i;lia).
 replace (3+2*(Q+2)) with (twoExtra u) in B,Bound,Data,Eq by (unfold twoExtra,u,t;lia).
 subst c.
   set (j:=nextEight b) in *. set (d:=twoExtra u) in *.
   set (g:=newGap ka j d s m) in *.
   set (left:=restAt ka false (cntA (S n) false) (fourMore k) (Lres (S n) Fb)).
   destruct (full_ascend ka j d left out g K B Bound Data)
     as (Pos & v & y & T & Asc).
   eexists. split;[exact Asc|].
   pose proof (full_input ka j d K B) as H1.
   pose proof (carry_balance_w _ _ _ _ _ _ _ _ _ K (ordinary_gates _ _ _ K A) H1 C T) as D.
   fold g in D. unfold j,d,nextEight,twoExtra in D. rewrite (cycle_shift ka b u K A) in D.
   pose proof (proj1 T) as I. rewrite upperSize in D,I.
   unfold upWithW,upperArrivalW,atDate. fold ka Fb out.
   rewrite (lin3e526_path.regular_left n Fb (S Q) (Nat.le_trans _ _ _ L (Nat.le_succ_diag_r Q))). fold ka.
   replace (20+8*S Q) with b by (unfold b,i;lia).
   replace (3+2*S Q) with u by (unfold u,t;lia).
   replace (18+4*S Q) with (fourMore k) by (unfold fourMore,k;lia).
   split;[exact H1|]. split;[exact Pos|].
   exists v,y,(N.of_nat (afterChild ka g)).
   refine (conj T (conj I (conj _ (conj _ _)))).
   - rewrite nat_N_Z. exact Bound.
   - rewrite nat_N_Z. exact D.
   - unfold ascent,upAt. rewrite upperSize,Nat2N.id,lin3d31_orbit.phiO_N. reflexivity.
Qed.
End lin3xs8_rise.

Module lin3xx3_read.
(* a unit marker is above any floor 4^f (lin3xx3_fit.floorOK).  The reading of two trains in a row: lin3xz3_train.two_trains. *)
Import Individual62 lin3e20_zone lin3e35_hcr lin3e105_skel lin3e525_tick lin3e714_train lin3e93_sweep.
Local Notation fitF := lin3xx3_fit.fitF.
Lemma six_fit P f j : lin3xx3_fit.floorOK P f -> S f<=S j -> j<=P -> fitF P f (sixGap j).
Proof.
 intros (L & Fl1 & Fl2 & _) Lo Hi. unfold lin3xx3_fit.fitF. rewrite lin3xe3_num.six_val. pose proof (pow4_L j) as E. rewrite <-p4_eq,p4S' in E.
 pose proof (lin3x11_debris.p4_mono f j ltac:(lia)) as A. pose proof (lin3x11_debris.p4_mono j (Pnx P) ltac:(unfold Pnx;lia)) as B.
 pose proof (big_price f ltac:(lia)) as C. clear - A B C E;lia.
Qed.
End lin3xx3_read.
