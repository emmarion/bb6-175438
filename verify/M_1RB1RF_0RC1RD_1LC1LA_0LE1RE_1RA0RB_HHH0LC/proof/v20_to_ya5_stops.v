(* 11 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c4_to_e30_gen c5_to_xv5_slot c6_to_z09_h2 d0_to_e18_cycle e0_to_e0_fastphi e108_to_xv8_fall e112_to_e216_room
 e121_to_e202_path e122_to_i44_rear e126_to_e402_gate e131_to_f79_base e134_to_i06_rear e137_to_e293_walk e15_to_e17_bval e17_to_e54_endl e206_to_e618_low
 e20_to_xh4_ser e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e227_to_e373_lift e237_to_xx0_contact e270_to_e615_leaf e318_to_i23_rows
 e331_to_e709_stage e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e445_to_i49_final e450_to_xw2_fold e478_to_f03_fits e494_to_h10_route
 e495_to_e498_short e556_to_i44_tape e702_to_xd9_head e702_to_xu6_ser e708_to_v21_tight e726_to_xu2_inst e74_to_e96_ind e768_to_ya5_kstop
 e772_bounds_to_bounds e774_to_e775_base e83_to_e105_model e84_to_e734_frozen e89_to_e493_accept e89_to_e701_range e94_to_e134_era ex1_to_ya1_cond
 ex4_to_xp0_read exv_to_zg_exit f01_to_xw2_walk f02_to_f02_last f10_to_f10_stage f80_to_xv9_deep h90_to_h90_root h95_to_xx3_read
 i38_to_x03_budget v06_to_x47_face x32_to_yb1_grow5 xm9_to_xs8_wroute xu9_to_ya5_site xv3_to_ya9_ltrail.
From L3 Require lin3xe0_walk.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3xw6c_band.
(* The numbers of the cascade for every R > 75/16.  X = 4^PK = 16 a^4, a = 2^pK, A = the merge's deficit two indices on, Y = its measured price.
   high_window_all: 75 Y < 16 a (R > 75/16) and a <= 5 Y (R <= 5) give 32 X + 64 PK + 1000 <= A, 2 A <= 69 X and a strip j = S i0 of lin3xu2_core.onStrip with j <= P0K.
   Reason: 75 Y <= 16 a - 1 (integers) gives 512 X - 15 A >= 100 a^3, and strip j ends at 512 X - 40 X / 4^j, so j <= P0K (4^P0K = a^2) is always enough. *)
(* the least strip *)
Import lin3e35_kap lin3e83_law lin3e92_inv lin3e134_tok lin3e772_index lin3e774_residue lin3xu2_core.
Local Open Scope Z_scope.
Lemma strip_find P x J : (S J<=P)%nat -> (512*scale 0-40)*scale P<15*chargeAt P x*scale 0 ->
 15*chargeAt P x*scale J<=(512*scale J-40)*scale P -> exists i0,(S i0<=J)%nat /\ onStrip P (S i0) x.
Proof.
 induction J as [|J IH];intros HJ L0 H;[exfalso;lia|].
 destruct (Z_le_gt_dec (15*chargeAt P x*scale J) ((512*scale J-40)*scale P)) as [A|A].
 - destruct (IH ltac:(lia) L0 A) as (i0 & I & S). exists i0. split;[lia|exact S].
 - exists J. split;[lia|]. apply strip_edges;[lia|]. split;[|exact H]. rewrite scaleS.
   replace ((512*(4*scale J)-160)*scale P) with (4*((512*scale J-40)*scale P)) by ring. replace (15*chargeAt P x*(4*scale J)) with (4*(15*chargeAt P x*scale J)) by ring. lia.
Qed.
Theorem high_window_all k i j : let P:=PK k in let x:=remT k i j in (3<=k)%nat -> (2<=j)%nat -> expOK i j ->
 75*Yq k i j<16*2^pK k -> 2^pK k<=5*Yq k i j ->
 32*scale P+64*Z.of_nat P+1000<=chargeAt P x /\ 2*chargeAt P x<=69*scale P /\ exists i0,(S i0<=P0K k)%nat /\ onStrip P (S i0) x.
Proof.
 intros P x K J E Lo Hi.
 pose proof (lin3e134_tok.Price.cascade k i j K J E Lo Hi) as (Q1 & Q2).
 pose proof (lin3e134_tok.Price.width k) as Xe. cbv zeta in Xe.
 destruct (A_big k K) as [B G].
 assert (Ep:Z.of_nat P=2*pK k+2) by (unfold P,PK,pK;lia).
 change (lin3e701_range.deficit k i j) with (chargeAt P x) in Q1,Q2. fold P in Q1,Q2,Xe. change (4^Z.of_nat P) with (scale P) in Q1,Q2,Xe.
 set (a:=2^pK k) in *.
 split;[clear - Q2 B G Ep;lia|]. split;[lia|].
 assert (S0:scale 0=1) by reflexivity.
 assert (Sa:scale (P0K k)=a*a).
 { unfold scale,a,pK. change 4 with (2^2). rewrite <-Z.pow_mul_r,<-Z.pow_add_r by (clear - a;lia). f_equal. lia. }
 apply strip_find;[unfold P,PK;lia|rewrite S0;lia|]. rewrite Sa.
 assert (Q3:40*scale P<=(512*scale P-15*chargeAt P x)*(a*a)).
 { apply Z.le_trans with (100*(a*a*a)*(a*a));[|apply Z.mul_le_mono_nonneg_r;lia]. rewrite Xe.
   replace (100*(a*a*a)*(a*a)) with (100*a*(a*a*a*a)) by ring. replace (40*(16*(a*a*a*a))) with (640*(a*a*a*a)) by ring. apply Z.mul_le_mono_nonneg_r;(clear - B a;lia). }
 lia.
Qed.
End lin3xw6c_band.

Module lin3xw6c_cross.
(* A crossing that takes the cascade, from the slot to the finished trail, for every 75/16 < R <= 5 (75 Y < 16*2^pK). *)
(* The remaining tape after a pair and the lower bound on its last gap. *)
Import lin3r_rules lin3b1_jump lin3b2_rle lin3e93_sweep lin3e221_loop lin3h94_tail lin3e137_cnt lin3e35_kap lin3e83_law lin3e92_inv lin3e92_crossz lin3e36_res
 lin3e96_ind lin3e368_origin lin3e37_lean lin3e221_place lin3e35_hcr lin3e36_resK lin3e451_pairs lin3e26_step lin3e30_gen lin3e108_l1s lin3xv3_num
 lin3h94_placed.
Local Open Scope nat_scope.
Local Opaque lin3xw6c_band.high_window_all.
Lemma rest_split ka o N h a l : 3<=ka -> firstIndex o h=i0K ka+a -> 2*h+2<=N ->
 restAt ka o N h l=resS26 (restAt ka o N (S h) l) (chks (P0K ka) (dK ka) (G0K ka) a 1).
Proof.
 intros K X H. unfold restAt. rewrite X. replace (N-2*h) with (2*1+(N-2*S h)) by lia. rewrite (pair_suffix ka l 1 a (N-2*S h) K).
 replace (firstIndex o (S h)) with (i0K ka+(a+2*1)) by (unfold firstIndex in *;lia). reflexivity.
Qed.
Lemma lean_broad ka : 6<=ka -> lin3e707_token.broad ka (L6K ka).
Proof.
 intro K. pose proof (lin3e38_sz.regP ka ltac:(lia)) as Rg. pose proof (lin3e38_sz.L_A _ Rg) as LA. pose proof (p4_eq (PK ka)) as Ep. pose proof (p4_eq (P0K ka)) as Eo.
 assert (E:Z.of_N (L6K ka)=(6*Z.of_N (LpN (PK ka)))%Z) by (rewrite lin3e0_fastphi.LpF_eq;lia).
 pose proof (Z.pow_le_mono_r 4 (Z.of_nat (P0K ka)) (Z.of_nat (PK ka)) ltac:(lia) ltac:(unfold PK;lia)) as Mo.
 unfold lin3e707_token.broad. rewrite E,?Ep,?Eo. lia.
Qed.
Theorem cross_tailA o n (side:bool) h0 t w (Rr:list run) c nn :
 let ka:=level n in let a1:=trailIndexO ka o h0 in let h:=S h0 in let a:=trailIndexO ka o h in let i:=i0K ka+(a-2) in
 i0K ka+4<=firstIndex o h0 -> fitsK ka nn -> a1+1<=nn -> 3<=t -> 2*h+4<=cntA (S n) o ->
 valOKh ka (i0K ka+(a1-2)) (t+1) -> valOKh ka i (t+2) -> expOK i (2+t) ->
 (75*Yq ka i (2+t)<16*2^pK ka)%Z -> (2^pK ka<=5*Yq ka i (2+t))%Z -> (capK ka<=tokJ ka i (t+1))%Z -> gapSizeR ka w ->
 placed_slot n o h0 t w (Lres (S n)) (den Rr 0inf) c ->
 exists vs g p rest Rt dst,c -[tm]->+ dst /\ lin3xu9_route.dropsRearB ka side vs g p rest Rt Rr /\
  4<=a /\ firstIndex o h=i0K ka+a /\
  lin3f11_walk.seriesW ka (L6K ka) t (tailSeedO o (S n)+1) (turnsLeftO o (S n) h)
    (trlO ka i t (L6K ka) [] (lin3h94_fold.finalPlanO o n h)) /\
  tailAtO o n (Lres (S n)) h a t (L6K ka) (lin3e20_zone.trailRuns (vs++[g]) Rt) dst.
Proof.
 intros ka a1 h a i I1 F Fn T3 N V1 V2 Ex2 Band P5 Cap Gs Sl.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (slot_indexO ka o h0 I1) as (A1 & X1 & _). fold a1 in A1,X1.
 assert (Fa:4<=a /\ firstIndex o h=i0K ka+a /\ a1+2=a /\ i0K ka+(a1-2)+2=i).
 { clear - I1 A1 X1. unfold i,a,a1,h,trailIndexO,pairBase,firstIndex in *. lia. }
 destruct Fa as (A4 & X & Ea & Ei).
 pose proof (placed_trailO o n h0 t w (Lres (S n)) Rr c nn I1 F ltac:(fold ka a1;lia) ltac:(lia) V1 Sl) as Start.
 fold ka a1 in Start.
 assert (Hc:2*h0+2<=cntA (S n) o) by (unfold h in N;(clear - N;lia)).
 rewrite (rest_split ka o _ h0 a1 _ K X1 Hc) in Start. fold h in Start.
 assert (E6:L6K ka=(6*lin3b1_jump.LpN (PK ka))%N) by (rewrite <-lin3e0_fastphi.LpF_eq;reflexivity).
 rewrite E6 in Start.
 destruct (lin3xw6c_band.high_window_all ka i (2+t) K ltac:(lia) Ex2 Band P5) as (Lo & Up & i0 & I2 & Str).
 pose proof (Z.pow_nonneg 2 (pK ka) ltac:(lia)) as Pos.
 assert (Price:(2^pK ka<=160*Yq ka i (2+t))%Z) by (clear -P5 Pos;lia).
 pose proof (lin3h96_stop.stop_series o n h t (L6K ka) A4 X N ltac:(lia) Ex2
    ltac:(fold ka a i;clear -P5 Pos;lia) ltac:(fold ka a i;clear -P5 Pos;lia) Cap (N.le_refl _)) as (Ser & _).
 pose proof (lin3h96_stop.stop_fits o n h t A4 X N ltac:(lia) Ex2 Price) as Fits.
 destruct t as [|d];[exfalso;lia|].
 replace (2+S d) with (d+3) in Lo,Up,Str,Ex2 by lia. rewrite <-Ei in Lo,Up,Str,Cap,Ex2,V2.
 replace (S d+1) with (d+2) in Cap by lia. replace (S d+2) with (d+3) in V2 by lia.
 destruct (lin3xu9_hstep.high_step ka nn K F side i0 a1 d w Rr _ c A1 ltac:(clear - Fn a1;lia) ltac:(clear - T3;lia) ltac:(unfold expOK in *;(clear - A1 A4 Ex2 T3 a a1 ka;lia)) Cap V2 Lo Up I2 Str Gs Start)
   as (vs & g & p & rest & Rt & c1 & Run1 & _ & Rear & At1).
 rewrite Ea in At1. replace (d+1) with (S d) in At1 by lia. rewrite Ei in *.
 replace (d+3) with (2+S d) in Ex2 by lia.
 destruct (lin3v09_head.cross_core o n (Lres (S n)) h a (S d) (L6K ka) _ _ A4 ltac:(clear - T3;lia) X N Ex2 ltac:(fold ka i;(clear - A1 A4 P5 a a1 i ka;lia)) (or_introl Fits) (N.le_refl _) At1) as (dst & Run & End).
 exists vs. exists g. exists p. exists rest. exists Rt. exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run1 Run)|].
 split;[exact Rear|]. split;[exact A4|]. split;[exact X|]. exact (conj Ser End).
Qed.
End lin3xw6c_cross.

Module lin3xx5_num.
(* The amount at the date itself gives both the odd part and the
   exponent. Neither the route nor the number of earlier turns enters. *)
Import lin3e92_inv lin3e83_law lin3e134_tok lin3e308_gate.
Local Open Scope Z_scope.
Local Notation N4 := (1021*256*1021).
Theorem drop_exact b k i d :
 let m:=amount k i d in
 (6<=k)%nat -> (1<=d)%nat -> (4*d+8<=i)%nat ->
 lin3e224_class.largeExp k i d -> lin3e787_stop.stopSpec k i d lin3e787_stop.MergeFour ->
 11*2^pK k<=75*(N4*m) -> 5*(N4*m)<2^pK k ->
 lin3xx5_lift.exactOK k b (lin3e701_range.deficit k (i+6) (2+S (S d))) (lin3e222_pair.produced k i d).
Proof.
 intros m K D Id LE Sp Lo Hi.
 set (s:=4*Z.of_nat i-6-8*Z.of_nat d).
 set (o:=1479*cqK k*1021^Z.of_nat d).
 assert (Hm:m=o*2^s).
 { unfold m,amount,Yq. rewrite p2_pow. replace (2+d-2)%nat with d by lia. reflexivity. }
 pose proof (lin3xx5_core.odd_o k (Z.of_nat d) ltac:(lia)) as Od.
 pose proof (lin3xx5_core.v_band k (Z.of_nat d) s K ltac:(lia) ltac:(unfold s;lia)
   ltac:(fold o;rewrite <-Hm;clear -Lo Hi;lia)) as Sv.
 pose proof Sp as (_ & M2 & E4 & En & _).
 pose proof (lin3e308_test.four_valid _ _ _ LE (i+6)%nat (S (S d)) ltac:(lia)) as V.
 destruct (lin3e308_factor.four_amounts k _ _ ltac:(clear - K;lia) LE) as (_ & _ & A6 & _). fold m in A6.
 assert (E:expOK (i+6) (2+S (S d))) by (clear - V;red in V;unfold lin3e92_crossz.valOK,expOK in *;lia).
 pose proof (lin3xx5_rest.produced_form k i d ltac:(lia) LE) as PF. cbv zeta in PF. fold m in PF.
 pose proof (lin3xx5_rest.deficit_form k (i+6) (2+S (S d)) ltac:(lia) ltac:(lia) E) as Hc.
 change (Yq k (i+6) (2+S (S d))) with (lin3e308_gate.amount k (i+6) (S (S d))) in Hc. rewrite A6 in Hc.
 pose proof (lin3xu9_site.merge_window k _ _ ltac:(lia) E En ltac:(rewrite <-A6 in Lo;exact Lo)) as Bd. cbv zeta in Bd.
 pose proof (proj1 (lin3f14_gap.cycle_band k i d ltac:(lia) M2 E4)) as Wl.
 assert (M0:0<=m) by (clear - Lo Hi;lia).
 exact (lin3xx5_core.exact_core k b _ _ m s o K PF Hc Bd Wl ltac:(rewrite Z.mul_comm;exact Hm) Od ltac:(unfold s;clear - Id;lia) Sv M0 Hi).
Qed.
End lin3xx5_num.

Module lin3ya4_rear0.
(* A child stop reads through the root at either last date. *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e671_law lin3e712_rest lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e223_place lin3e35_kap
 lin3e91_chain lin3e699_guard lin3e705_end lin3e706_single lin3e706_join lin3e112_join lin3e659_bound lin3e716_iter lin3e504_hist lin3e716_rear lin3e93_sweep.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation lowD := lin3e257_measured.lowD.
Local Notation due := lin3e504_hist.due.
Local Opaque rearAfter previousGaps lastTurn lin3e671_law.rootDate wideMarker cntA.
Definition RootSweep k u m : Prop :=
 rootDate k<=u /\ u<lastTurn k /\ m<=P0K k /\ lin3v13_root.ready k u m.
Definition rearOf k u m B := lin3e716_iter.rearAfter (lowD k 3) (due k 0) u m (S (lastTurn k-u)) B.
(* Read the tape actually left at the child. All choices of stop
   use the first pair as the reference for this height. *)
Definition RearStop n : Prop :=
 let k:=level n in let q:=lastTurn k in
 forall u m B c,RootSweep k u m -> lin3xs4_stop.siteR n (rearOf k u m B) c ->
 exists dst,c -[tm]->+ dst /\ lin3w37_chain.atReturn n
   (lin3zg_exit.reads k (turnsLeft (S n) (18+4*q)) (S (q-u)) (PK k+4) B (scE (S n))) dst.
End lin3ya4_rear0.

Module lin3yb2_site.
(* A slot followed by the late head at any nesting depth. *)
Import lin3r_rules lin3e221_loop lin3e35_kap lin3e36_res lin3e92_inv lin3e92_crossz lin3e83_law lin3e108_l1s lin3e37_lean lin3e137_cnt lin3e134_era
 lin3e368_origin lin3e134_tok lin3e134_pat lin3e134_end lin3e93_sweep lin3v09_head lin3xv8_fstep lin3xe0_trail lin3h05_origin lin3h94_tail lin3h94_fold
 lin3e787_stop lin3e227_relay lin3e223_place lin3e224_class lin3ya9_ltrail lin3e221_place lin3e222_pair lin3e223_cycle lin3e224_rear lin3e223_token
 lin3e787_after lin3h94_placed.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation run := lin3b2_rle.run.
Theorem late_slot o mm bs Lf g n h i t w (Rp:list run) F c :
 let ka:=level n in let a:=trailIndexO ka o h in let T:=tokJ ka (i+2) (t+2) in
 6<=ka -> 1<=t -> i0K ka+4<=firstIndex o h -> lin3e36_resK.fitsK ka F -> a<=F -> 4<=a -> firstIndex o h=i0K ka+a -> i0K ka+(a-2)=i -> 2*S h+4<=cntA (S n) o ->
 valOKh ka i (t+1) -> expOK i (2+t) -> (2^pK ka<=1280*Yq ka i (2+t))%Z -> (capK ka<=tokJ ka (i+2) (t+1))%Z ->
 S mm<=PK ka -> lin3xe0_trail.headOK ka T (firstn (S mm) (lin3e17_val.dtsN (PK ka))) bs Lf g ->
 placed_slot n o h t w (lin3e96_ind.Lres (S n)) (lin3b2_rle.den Rp 0inf) c ->
 exists dst,c -[tm]->* dst /\
  tailAtO o n (lin3e96_ind.Lres (S n)) (S h) (a+2) t (L6K ka) (fallObjE ka T bs Lf g [] (lin3xw6_site.shortTrainN ka (S mm) w Rp)) dst /\
  turnsLeftO o (S n) h=S (turnsLeftO o (S n) (S h)) /\
  lin3f11_walk.seriesL ka t (tailSeedO o (S n)+1) (turnsLeftO o (S n) h) (trlO ka (i0K ka+(a+2-2)) t (L6K ka) [] (finalPlanO o n (S h))).
Proof.
 intros ka a T K7 T1 I1 Ft Fn A4 X Ei N V1 Ex Price Cp Mb Wn Sl.
 pose proof (placed_trailO o n h t w (lin3e96_ind.Lres (S n)) Rp c F I1 Ft Fn T1 ltac:(fold ka a;rewrite Ei;exact V1) Sl) as Start.
 fold ka a in Start.
 destruct (finish_cross_fallO o _ bs Lf g n (lin3e96_ind.Lres (S n)) h a t _ (lin3xw6_site.shortTrainN ka (S mm) w Rp) c K7 A4 T1 X N ltac:(fold ka;rewrite Ei;exact Ex) ltac:(fold ka;rewrite Ei;exact Price) ltac:(fold ka;rewrite Ei;exact Cp)
   ltac:(fold ka;rewrite Ei;exact Wn) (lin3xw6_site.train_firstN ka (S mm) w _ Mb) Start) as (dst & Run & End & Tu & Ser).
 fold ka in End,Ser. rewrite Ei in End. exists dst. exact (conj Run (conj End (conj Tu Ser))).
Qed.
(* CrossTwo and CrossFour use the same trail. The slot is one or
   three pairs after the origin of the turn. Only the latter carries
   the older word behind the closing gap. *)
Import lin3e308_gate.
Definition cpMode (four:bool) := if four then CrossFour else CrossTwo.
(* A short merge uses the same pair and final width as a crossing
   with a cascade. The last inequality excludes the full merges. *)
Definition cpSelect b k y := if (2^pK k<=?5*y)%Z then cpMode b else cpMerge b.
Definition cpRange k y := (5*y<1021*2^pK k /\ 11*2^pK k<=75*y)%Z.
Definition cpSkip (four:bool) := if four then 3 else 1.
Definition cpTick (four:bool) := if four then 2 else 1.
Definition cpBase o q := nextEight (indexO o q+8).
Definition cpDate o q := twoExtra (S (S (countO o q))).
Definition cpHead o q b := pairsO o q+cpSkip b.
Definition cpAge o q b := cpDate o q+cpTick b.
Definition cpIndex o q b := cpBase o q+2*cpSkip b.
Definition cpAmount o q b k := amount k (cpIndex o q b) (cpAge o q b).
(* For the amount y at the crossing, the previous pair enabled it
   exactly when 5*y < 1021*A. This last pair stops when A <= 5*y. *)
Definition cpBand k y := (5*y<1021*2^pK k /\ 2^pK k<=5*y)%Z.
Definition cpWide k y := (4*2^pK k<=?15*y)%Z.
Definition cpNoDrop k y := (16*2^pK k<=?75*y)%Z.
Definition cpBack (b:bool) k cr R := if b then lin3f01_enter.olderRuns k cr R else R.
Definition cpPaid (b:bool) k cr : Prop := if b then
 lin3f15_child.rearPrice k cr /\ lin3e105_skel.rN (N.of_nat cr-lin3e51_wakef.bneed (2*PK k+3))=3 else True.
Lemma cp_meter o q b k : 3<=k -> largeExp k (cpBase o q) (cpDate o q) ->
 cpAmount o q b k=cpFactor b (amount k (cpBase o q) (cpDate o q)).
Proof.
 intros K E. destruct (lin3e308_factor.four_amounts _ _ _ K E) as (A & _ & D & _).
 unfold cpAmount,cpAge,cpIndex,cpSkip,cpTick,cpFactor. destruct b;cbv beta iota zeta.
 - replace (cpDate o q+2) with (S (S (cpDate o q))) by lia. exact D.
 - replace (cpDate o q+1) with (S (cpDate o q)) by lia. exact A.
Qed.

Definition cpSite o n q mode R c :=
 lin3v20_arrive.afterShift o n q R (cpBase o q) (cpDate o q) mode c.
Lemma cp_slot o n q b R c : let k:=level n in let j:=cpBase o q in let d:=cpDate o q in
 6<=k -> stopSpec k j d (cpMode b) -> cpSite o n q (cpMode b) R c ->
 exists cr w,cpPaid b k cr /\ lin3xv3_num.gapSizeR k w /\
 placed_slot n o (cpHead o q b) (cpAge o q b) w (lin3e96_ind.Lres (S n))
  (lin3b2_rle.den (cpBack b k cr R) 0inf) c.
Proof.
 intros k j d K Test (A & s & x & C & Bound & After).
 fold k j d in A,C,Bound,After.
 assert (Ej:firstIndex o (pairsO o q)=j).
 { unfold j,cpBase,nextEight,indexO,pairsO,firstIndex. destruct o;cbn [origin];lia. }
 unfold afterFirst in After. cbv zeta in After. rewrite Ej in After.
 set (w:=lowerGap k j d (bigToken s x)) in *.
 unfold cpHead,cpAge,cpSkip,cpTick. destruct b;cbv beta iota zeta.
 - pose proof Test as (One & Pay2 & Three & _).
   pose proof (lin3f16_price.rear_price_at k _ _ j d s x ltac:(lia) A C One (proj1 Pay2)) as Paid.
   destruct After as (_ & After). rewrite <-lin3f01_enter.older_runs in After.
   exists (cycleRear k j d w),(produced k j d). split;[exact Paid|]. split.
   + destruct (lin3ya5_lift.produced_gap k j d ltac:(lia) Pay2 Three) as (L & U & R3).
     unfold lin3e774_residue.scale in L. rewrite <-!lin3e93_sweep.p4_eq in L. split;[lia|exact R3].
   + replace (pairsO o q+3) with (S (S (S (pairsO o q)))) by lia.
     replace (cpDate o q+2) with (S (S d)) by (unfold d;lia). exact After.
 - exists 0,w. split;[exact I|]. split.
   + exact (lin3xu9_lift.gap_wide k w ltac:(lia)
       (lin3xu9_site.gap_two k _ _ j d s x ltac:(lia) (proj1 Test) C A)).
   + rewrite !Nat.add_1_r. exact After.
Qed.
End lin3yb2_site.

Module lin3yb2_high.
(* The chain lands for any head token below 75/16 (over lin3xw6b_land.land_top).
   land_any : t = tokJ k i j, 60 Y < 13 a, 16 a < 75 Y, 4j <= i + 4, i <= 4j, a <= 5 Y -> chainF .. (dfOf k t) <> None.   no_edge : 16 a = 75 Y is impossible.
   low_nest : a head token t of the amount w (headTok) with 60 w < 13 a, a <= 5 w and 16 a <= 75 w has its nest of windows; the shape of the head is proved in lin3yb3_site. *)
Import lin3e83_law.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation pK := lin3e83_law.pK.
Section Token.
Variables (k i j:nat).
Hypothesis K7 : (6<=k)%nat.
Hypothesis J : (2<=j)%nat.
Hypothesis E : lin3e92_inv.expOK i j.
Let a := 2^pK k.
Let x := Z.of_nat (j-2).
Let v := 4*Z.of_nat i-6-8*x.
Let c := 1479*lin3e83_law.cqK k*1021^x.
Let Y := lin3e83_law.Yq k i j.
Lemma Yq_two : Y=c*2^v.
Proof. unfold Y,lin3e83_law.Yq,c,v,x. rewrite lin3e83_law.p2_pow. reflexivity. Qed.
Lemma c_ge : 1<=c.
Proof.
 unfold c,lin3e83_law.cqK,lin3e83_law.uK. assert (0<4^Z.of_nat k) by (apply Z.pow_pos_nonneg;lia).
 assert (1<=1021^x) by (change 1 with (1021^0);apply Z.pow_le_mono_r;unfold x;(clear - x;lia)).
 assert (1<=1479*(87+30*4^Z.of_nat k)) by lia. pose proof (lin3xw6b_core.mle 1 (1479*(87+30*4^Z.of_nat k)) (1021^x) ltac:(lia) H1). clear - H0 H2 x;lia.
Qed.
Lemma df_form : 45*lin3xv3_lwin.dfOf k (lin3e83_law.tokJ k i j)=24*(16*(a*a*a*a))+150-lin3xw6b_core.DT a (c*2^v) (lin3e83_law.uK k).
Proof.
 pose proof Yq_two as HY. unfold Y in HY.
 set (t:=lin3e83_law.tokJ k i j).
 pose proof (lin3e92_inv.tok_div3 k ltac:(lia) i j J E) as D3. pose proof (lin3e108_end.KR_UKg (lin3e35_kap.PK k) ltac:(unfold lin3e35_kap.PK;lia)) as Kr. fold t in D3.
 set (T3:=lin3e108_end.UKg (lin3e35_kap.PK k)-lin3e92_inv.remT k i j).
 assert (Dt:(t-14)/3=T3) by (replace (t-14) with (T3*3) by (unfold T3;lia);apply Z.div_mul;lia).
 pose proof (lin3e105_model.token_exact k i j E) as Tf. cbv zeta in Tf. fold t a in Tf.
 pose proof (lin3w24_room.six_value k) as Sx. fold a in Sx.
 assert (T3e:T3*3=t-14) by (unfold T3;(clear - D3 Kr t x;lia)).
 unfold lin3xv3_lwin.dfOf. fold t. rewrite Dt. unfold lin3xw6b_core.DT,lin3xw6b_core.lowT.
 rewrite <-HY. clear - Dt Sx T3 T3e Tf a t;lia.
Qed.
Hypothesis Shape : (4*j<=i+4 /\ i<=4*j)%nat.
Hypothesis Up : a<=5*Y.
Lemma v_three : pK k+4*Z.of_nat k+27<=3*v.
Proof.
 pose proof Up as M. rewrite Yq_two in M.
 assert (X0:0<=x) by (unfold x;lia).
 assert (B1:lin3e83_law.cqK k<=2^(2*Z.of_nat k+5)).
 { unfold lin3e83_law.cqK,lin3e83_law.uK. rewrite Z.pow_add_r by lia. change 4 with (2^2) at 1. rewrite <-Z.pow_mul_r by lia.
   assert (2^6<=2^(2*Z.of_nat k)) by (apply Z.pow_le_mono_r;lia). change (2^5) with 32. change (2^6) with 64 in H. clear - H;lia. }
 assert (B2:1021^x<=2^(10*x)).
 { rewrite Z.pow_mul_r by lia. apply Z.pow_le_mono_l. lia. }
 assert (V0:8*x+2<=v) by (unfold v,x;lia). assert (V1:v<=8*x+26) by (unfold v,x;lia).
 assert (P3:0<2^v) by (apply Z.pow_pos_nonneg;(clear - J K7 Shape V0 v x;lia)).
 assert (B3:5*(c*2^v)<=2^13*2^(2*Z.of_nat k+5)*2^(10*x)*2^v).
 { unfold c. pose proof (lin3xw6b_core.mle (lin3e83_law.cqK k) (2^(2*Z.of_nat k+5)) (1021^x) ltac:(lia) B1).
   pose proof (lin3xw6b_core.mle (1021^x) (2^(10*x)) (2^(2*Z.of_nat k+5)) ltac:(apply Z.pow_nonneg;lia) B2).
   assert (0<=2^(2*Z.of_nat k+5)*2^(10*x)) by (apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia).
   assert (5*(1479*lin3e83_law.cqK k*1021^x)<=2^13*2^(2*Z.of_nat k+5)*2^(10*x)) by (change (2^13) with 8192;lia).
   replace (5*(1479*lin3e83_law.cqK k*1021^x*2^v)) with ((5*(1479*lin3e83_law.cqK k*1021^x))*2^v) by ring.
   apply lin3xw6b_core.mle;(clear - H2 P3 v x;lia). }
 rewrite <-!Z.pow_add_r in B3 by (clear - J K7 Shape V0 V1 v x;lia).
 assert (H:2^pK k<=2^(13+(2*Z.of_nat k+5)+10*x+v)) by (unfold a in M;(clear - B3 J K7 M Shape V0 V1 c v x;lia)).
 apply Z.pow_le_mono_r_iff in H;[|(clear;lia)|(clear - K7 V0 V1 v x;lia)].
 pose proof (lin3e92_crossz.pK_big k ltac:(clear - K7;lia)). lia.
Qed.
Theorem land_any : 60*Y<13*a -> 16*a<75*Y ->
 lin3xw6_chain.chainF k (lin3e35_kap.PK k) (lin3e35_kap.PK k) (lin3e35_kap.PK k-1) (lin3xv3_lwin.dfOf k (lin3e83_law.tokJ k i j))<>None.
Proof.
 intros H1 Hi. pose proof v_three as V3. rewrite Yq_two in H1,Hi.
 apply (lin3xw6b_land.land_top k K7 v c (lin3xv3_lwin.dfOf k (lin3e83_law.tokJ k i j)));[unfold v,x;(clear - J Shape v x;lia)|exact c_ge|fold a;(clear - H1 J Shape a c v x;lia)|exact Hi|exact V3|exact df_form].
Qed.
End Token.
Lemma no_edge k y : 16*2^pK k<>75*y.
Proof. replace (75*y) with (3*(25*y)) by ring. apply lin3xw6b_core.no_three. unfold pK. lia. Qed.
Local Close Scope Z_scope.
Local Open Scope nat_scope.
Local Notation PKK k := (lin3e35_kap.PK k).
(* A head token of the amount w. *)
Definition headTok (k:nat) (w t:Z) : Prop := exists i j,2<=j /\ lin3e92_inv.expOK i j /\ (4*j<=i+4 /\ i<=4*j) /\ Yq k i j=w /\ tokJ k i j=t.
Theorem low_nest k w t : 6<=k -> headTok k w t -> (60*w<13*2^pK k /\ 2^pK k<=5*w)%Z -> (16*2^pK k<=75*w)%Z -> exists e0 es,lin3xw6_chain.nestW k e0 es t.
Proof.
 intros K (i & j & J & E & Sh & <- & <-) (H1 & H2) Hi. pose proof (no_edge k (Yq k i j)) as Ne.
 pose proof (land_any k i j K J E Sh H2 H1 ltac:(clear -Hi Ne;lia)) as L.
 destruct (lin3xw6_chain.chainF k (PKK k) (PKK k) (PKK k-1) (lin3xv3_lwin.dfOf k (tokJ k i j))) as [es|] eqn:F;[|destruct (L eq_refl)].
 destruct (lin3xw6_chain.chainF_cons _ _ _ _ _ _ F) as (e0 & es' & ->). exists e0,es'. exact (lin3xw6_chain.chainF_ok _ _ _ _ _ _ F).
Qed.
End lin3yb2_high.

Module lin3yb2_route.
(* Common exit of the full, lean and nested heads. *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law
 lin3e35_kap lin3e92_crossz lin3f01_enter lin3e216_room lin3e93_sweep lin3e709_walk lin3e707_token lin3e223_place lin3e20_zone lin3f10_guard lin3e714_reserve
 lin3xt6_core lin3xt6_route lin3h94_tail lin3h94_fold lin3i03_meter lin3yb2_site.
Local Open Scope nat_scope.
(* In either kind of crossing the direct and rung prices use exactly
   the same approach. The second word is already determined by four. *)
Theorem frozen_land o n (RT:Route o n) h a t v vs g p rest (four:bool) cr R Rr :
 let k:=level n in let u:=turnsLeftO o (S n) h in
 4<=a -> firstIndex o h=i0K k+a -> 2*h+4<=cntA (S n) o ->
 lin3f11_walk.seriesW k v t (tailSeedO o (S n)+1) u (trlO k (i0K k+(a-2)) t v [] (finalPlanO o n h)) ->
 4<=u<=P0K k -> 1<=t<=P0K k -> broad k v ->
 lin3ya5_site.shortRear k four (lastSide (rt_f RT) u) vs g p rest R (cpBack four k cr Rr) -> cpPaid four k cr ->
 rt_land RT h a t v (trailRuns (vs++[g]) R)
   (if four then lin3ya5_route.quadP RT u t else lin3xu9_route.dropsP RT u t) Rr.
Proof.
 intros k u A4 Xa Hc Ser U T Bv (Pj & Pl & Bvs & Bg & Rg & HR & Price) Pay.
 assert (K:3<=k) by (unfold k,level;lia).
 assert (Rear:four=true -> lin3f15_child.rearPrice k cr) by (destruct four;[intros _;exact (proj1 Pay)|discriminate]).
 destruct (rt_bit RT) as (X1 & Xf). destruct (rt_res RT) as (R0 & R1). pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tag. fold k in Sz.
 apply (rt_open RT);[exact A4|exact Xa|exact Hc|]. fold k. intros d0 D0.
 destruct (lin3xx5_walk.short_walk (rt_r RT) k (rt_x RT) (rt_f RT) (rt_w RT) _ u t v vs p _ g rest four cr d0
   Pj Pl X1 Xf R0 R1 K Ser U T ltac:(lia) Sz Bv Bvs Bg Rg Price Rear D0) as (w & obj & len & e & Step & W & M & Eq).
 exists obj,len,e. split;[exact Step|]. split;[|exact (Eq R Rr HR)].
 destruct four.
 - destruct Pay as (_ & RN). rewrite RN in M. unfold lin3ya5_route.quadP,lin3ya5_route.quadW,lin3ya5_route.sideR. fold k.
   replace (rt_w RT+u*(PK k+3)+t+4*PK k+12+(if lastSide (rt_f RT) u then 0 else 1)-(tailSeedO o (S n)+1)-rt_x RT) with w by lia. exact M.
 - unfold lin3xu9_route.dropsP,lin3xu9_route.dropsW. fold k.
   replace (rt_w RT+u*(PK k+3)+t+(2*PK k+2)+3+(if lastSide (rt_f RT) u then 0 else 1)-(tailSeedO o (S n)+1)) with w by lia. exact M.
Qed.
Definition lateRearT k (T:Z) e0 es w (O:list lin3b2_rle.run) : list lin3b2_rle.run := let df:=lin3xv3_lwin.dfOf k T in
 lin3xv8_fstep.fallObjE k T (lin3xw6_chain.chainBs (PK k) (PK k-1) df (e0::es)) (lin3xw6_chain.chainLf (PK k-1) (e0::es)) (lin3xw6_chain.chainG (PK k) df (e0::es)) [] (lin3xw6_site.shortTrainN k (S (length es)) w O).
Definition lateW {o n} (RT:Route o n) u t := rt_w RT+u*(PK (level n)+3)+t+PK (level n)+4-(tailSeedO o (S n)+1)-rt_x RT.
Definition lateFourW {o n} (RT:Route o n) u t :=
 rt_w RT+u*(PK (level n)+3)+t+3*PK (level n)+8-(tailSeedO o (S n)+1).
Definition lateFourP {o n} (RT:Route o n) u t (e:sst) :=
 lin3e714_reserve.margin (rt_r RT+1) (p4 (upperP (level n))) K1 (1-rt_x RT) (lateFourW RT u t) 3 e.
(* The full head can finish on KE instead of KV. It then needs one
   fewer symbol. With an older word both paths finish on K1. *)
Definition plainP {o n} (RT:Route o n) u t (four e:bool) :=
 if four then lateFourP RT u t else
 lin3xs8_wroute.deadX (rt_r RT+1) (p4 (upperP (level n))) (rt_x RT) e
 (lateW RT u t-(if e then 1 else 0)) 3.

(* The first train leaves a register of size q. Charge its head
   digit and, on KE, the one missing symbol to recover the same
   width for all heads. Reading an older word restores both. *)
Lemma finish_crossing o n (RT:Route o n) u t (four e:bool) cr R d0 tape :
 let k:=level n in
 4<=u<=P0K k -> t<=P0K k -> cpPaid four k cr ->
 (exists q obj len d,StepM d0 obj len d /\
   q+(tailSeedO o (S n)+1)+rt_x RT+(if e then 1 else 0)=rt_w RT+u*(PK k+3)+t+PK k+4 /\
   lin3xs8_wroute.deadX (rt_r RT+1) (p4 (upperP k)) (rt_x RT) e q 3 d /\
   tape=obj (den (cpBack four k cr R) 0inf)) ->
 exists obj len d,StepM d0 obj len d /\ plainP RT u t four e d /\ tape=obj (den R 0inf).
Proof.
 intros k U T Pay (q & obj & len & d & Step & Size & M & Eq).
 destruct four.
 - destruct Pay as ((Bc & Pr) & RN). assert (K:3<=k) by (unfold k,level;lia).
   destruct (lin3h96_series.scales k u K U) as ((Big & _ ) & PKe & UPe & Mu & Mu4 & Sq & Mv & Cl).
   pose proof (rt_tag RT) as Tag. pose proof (rt_size RT) as Sz. fold k in Sz.
   pose proof (proj1 (rt_bit RT)) as X.
   pose proof (compare_p4 (P0K k) (upperP k) ltac:(lia)) as Up.
   destruct (older_dead (rt_r RT+1) k (rt_x RT) e q d (N.of_nat cr) X (proj1 (proj2 (rt_res RT))) K
     ltac:(destruct e;lia) ltac:(destruct e;lia) Bc ltac:(lia) M) as (d' & E & Out).
   rewrite RN in Out. do 2 eexists. exists d'. split;[exact (StepM_trans _ _ _ _ _ _ _ Step E)|]. split.
   + unfold plainP,lateFourP,lateFourW. fold k.
     replace (rt_w RT+u*(PK k+3)+t+3*PK k+8-(tailSeedO o (S n)+1))
       with (q+(2*PK k+3)+(if e then 2+rt_x RT else 1+rt_x RT)) by (clear - Size;destruct e;lia).
     exact Out.
   + cbn [cpBack] in Eq. rewrite Eq,lin3f15_child.older_item. reflexivity.
 - exists obj,len,d. split;[exact Step|]. split;[|exact Eq].
   unfold plainP,lateW. fold k.
   replace (rt_w RT+u*(PK k+3)+t+PK k+4-(tailSeedO o (S n)+1)-rt_x RT-(if e then 1 else 0))
     with q by (clear -Size;lia). exact M.
Qed.
Lemma gap_rear k w : 3<=k -> lin3xv3_num.gapSizeR k w -> (p4 (P0K k)<=Z.of_nat w<=64*p4 (upperP k))%Z /\ (p4 (PK k)<=Z.of_nat w)%Z /\ lin3e105_skel.rN (N.of_nat w)=3.
Proof.
 intros K ((Wlo & Whi) & Wm). destruct (large_scale k K) as (_ & B1 & B2).
 assert (AA:(p4 (PK k)<=p4 (PK k)*p4 (PK k))%Z) by (apply Z.le_mul_diag_r;clear - B1 B2;lia).
 split;[clear - AA B1 B2 Wlo Whi;lia|]. split;[clear -AA Wlo;lia|].
 unfold lin3e105_skel.rN. assert (X:Z.of_N (N.of_nat w mod 4)=3%Z) by (rewrite N2Z.inj_mod,nat_N_Z;exact Wm). clear -X. lia.
Qed.

Theorem late_land o n (RT:Route o n) h a t i j e0 es w Rr (four:bool) cr :
 let ka:=level n in let u:=turnsLeftO o (S n) h in let T:=tokJ ka i j in
 6<=ka -> 4<=a -> firstIndex o h=i0K ka+a -> 2*S h+4<=cntA (S n) o -> 2<=j -> expOK i j -> lin3xw6_chain.nestW ka e0 es T ->
 lin3f11_walk.seriesL ka t (tailSeedO o (S n)+1) u (trlO ka (i0K ka+(a+2-2)) t (L6K ka) [] (finalPlanO o n (S h))) ->
 4<=u<=P0K ka -> t<=P0K ka -> lin3xv3_num.gapSizeR ka w -> lin3yb2_site.cpPaid four ka cr ->
 rt_land RT (S h) (a+2) t (L6K ka) (lateRearT ka T e0 es w (lin3yb2_site.cpBack four ka cr Rr)) (plainP RT u t four false) Rr.
Proof.
 intros ka u T K7 A4 Xa Hc J2 Ex Win Ser U4 T1 Gs Pay.
 destruct (rt_bit RT) as (X1 & Xf). destruct (rt_res RT) as (R0 & R1). pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tag. fold ka in Sz.
 destruct (lin3xw6_chain.nestW_fall ka i j e0 es K7 J2 Ex Win) as (b0 & bs & EB & _ & FB & B0 & Rs & L1 & Lp1 & Lb & Gg & Gr & Mb). fold T in EB,FB,B0,Rs,L1,Lp1,Lb,Gg,Gr,Mb.
 apply (rt_open RT);[clear -A4;lia|unfold firstIndex in *;fold ka;clear -Xa;lia|exact Hc|]. fold ka. intros d0 D0.
 apply (finish_crossing o n RT u t four false cr Rr d0 _ U4 T1 Pay).
 destruct (gap_rear ka w ltac:(lia) Gs) as (Gw & _ & Wr).
 set (g:=lin3xw6_chain.chainG (PK ka) (lin3xv3_lwin.dfOf ka T) (e0::es)) in *.
 pose proof (lin3xe0_walk.fall_head ka t _ u _ (length es) T b0 bs _ g Ser L1 Lp1 Lb FB B0 Rs) as H.
 destruct (lin3xu6_core.two_trains (rt_r RT) ka (rt_x RT) (rt_f RT) (rt_w RT) _ u t g
   (S (length es)) (PK ka-S (length es)) _ (N.of_nat w) d0 X1 Xf R0 R1 ltac:(lia) H
   ltac:(unfold PK;lia) ltac:(unfold PK;lia) U4 T1 ltac:(clear -Tag;lia) Sz Gg Gr ltac:(rewrite nat_N_Z;exact Gw) D0)
   as (q & obj & len & d & Run & Q & M & Eq).
 rewrite Wr in M. exists q,obj,len,d. split;[exact Run|]. split;[rewrite Nat.add_0_r;exact Q|]. split;[exact M|].
 unfold lateRearT. cbv zeta. rewrite EB. exact (Eq _ _ (train_runs _ _ _)).
Qed.
Lemma win_head k i j e0 es : 6<=k -> 2<=j -> lin3xw6_chain.nestW k e0 es (tokJ k i j) -> let df:=lin3xv3_lwin.dfOf k (tokJ k i j) in
 S (length es)<=PK k /\ (expOK i j -> lin3xe0_trail.headOK k (tokJ k i j) (firstn (S (length es)) (lin3e17_val.dtsN (PK k))) (lin3xw6_chain.chainBs (PK k) (PK k-1) df (e0::es)) (lin3xw6_chain.chainLf (PK k-1) (e0::es)) (lin3xw6_chain.chainG (PK k) df (e0::es))).
Proof.
 intros K J Win df. split.
 - pose proof (lin3xw6_chain.chain_len k (e0::es) (PK k) (PK k-1) df Win ltac:(discriminate)) as Cl. cbn [length] in Cl. clear -Cl. lia.
 - intro Ex. destruct (lin3xw6_chain.nestW_fall k i j e0 es K J Ex Win) as (b0 & bs & Eb & Fo). fold df in Eb,Fo. rewrite Eb. exact (proj1 Fo).
Qed.
Theorem plain_land o n (RT:Route o n) h t w Rr (four wide:bool) cr :
 let k:=level n in let a:=trailIndexO k o h in let u:=turnsLeftO o (S n) h in let i:=i0K k+(a-2) in
 let e:=if wide then lin3e709_walk.lastSide (rt_f RT) u else false in
 let Y:=Yq k i (2+t) in
 4<=a -> firstIndex o h=i0K k+a -> 2*h+4<=cntA (S n) o -> 3<=t -> 2*t<=firstIndex o h+2 -> 4<=u ->
 expOK i (2+t) -> (2^pK k<=1280*Y)%Z ->
 (if wide then (4*2^pK k<=3840*Y)%Z else (960*Y<2^pK k)%Z) ->
 (capK k<=tokJ k i (t+1))%Z ->
 (p4 (P0K k)<=Z.of_N (lin3v21_fser.leanGap k i t (L6K k)))%Z ->
 lin3xv3_num.gapSizeR k w -> lin3yb2_site.cpPaid four k cr ->
 rt_land RT h a t (L6K k) (trainRuns (PK k) w (lin3yb2_site.cpBack four k cr Rr)) (plainP RT u t four e) Rr.
Proof.
 intros k a u i e Y A4 X N T Td U4 Ex Pr Cut Cap Lr Gs Paid.
 assert (K:3<=k) by (unfold k,level;lia).
 destruct (gap_rear k w K Gs) as (Wb & Wp & Wr).
 assert (Sm:2*t+2*u<=cntA (S n) o+2).
 { destruct (turns_specO o (S n) h N) as (_ & H). fold u in H.
   unfold firstIndex in Td. clear -H Td. destruct o;cbn [origin] in *;lia. }
 pose proof (lin3h96_series.count_smallO o n) as Cs. fold k in Cs.
 destruct (rt_bit RT) as (X1 & Xf). destruct (rt_res RT) as (R0 & R1).
 pose proof (rt_tag RT) as Tag. pose proof (rt_size RT) as Sz. fold k in Sz.
 assert (U:4<=u<=P0K k) by (clear -Cs Sm T U4;lia).
 assert (B:t<=P0K k) by (clear -Cs Sm U4;lia).
 apply (rt_open RT);[exact A4|exact X|exact N|]. fold k. intros d0 D0.
 apply (finish_crossing o n RT u t four e cr Rr d0 _ U B Paid).
 pose proof (lin3f13_dead.dead_render k w (cpBack four k cr Rr)) as Render.
 subst e. destruct wide.
 - destruct (lin3h96_stop.stop_series o n h t (L6K k) A4 X N ltac:(lia) Ex Pr Cut Cap (N.le_refl _)) as (Ser & _).
   destruct (lin3xs8_wroute.wide_dead (rt_r RT) k (rt_x RT) (rt_f RT) (rt_w RT) _ u t (N.of_nat w) _ d0
     X1 Xf R0 R1 K Ser U B ltac:(clear -Tag;lia) Sz ltac:(rewrite nat_N_Z;clear - Wp Wb;lia) D0)
     as (obj & len & d & Step & M & Eq).
   rewrite Wr in M. eexists. exists obj,len,d. split;[exact Step|]. split;[|exact (conj M (Eq _ _ Render))].
   fold k. clear -X1 Tag Sz. destruct (lastSide (rt_f RT) u);lia.
 - destruct (lin3xu6_ser.series_lean_at o n h a t (L6K k) K A4 X N ltac:(lia) Ex Cut Pr Cap (N.le_refl _) Lr) as (Ser & T14).
   destruct (lin3xm9_core.lean_gap_left k i t K Lr T14) as (Gl1 & Gl2).
   destruct (last_gap k K) as ((_ & CapG) & _).
   destruct (lin3xu6_core.two_trains (rt_r RT) k (rt_x RT) (rt_f RT) (rt_w RT) _ u t _ 0 (PK k) _ (N.of_nat w) d0
     X1 Xf R0 R1 K (lean_head _ _ _ _ _ _ K Ser) eq_refl ltac:(unfold PK;lia)
     U B ltac:(clear -Tag;lia) Sz (conj Lr (Z.le_trans _ _ _ Gl1 CapG)) Gl2 ltac:(rewrite nat_N_Z;exact Wb) D0)
     as (q & obj & len & d & Step & Q & M & Eq).
   rewrite Wr in M. exists q,obj,len,d. split;[exact Step|]. split;[rewrite Nat.add_0_r;exact Q|].
   exact (conj M (Eq _ _ Render)).
Qed.
End lin3yb2_route.

Module lin3yb3_site.
(* Use the number of turns left at the fourth pair as a common origin
   for every size. A shorter crossing saves two pairs and leaves
   two extra turns. On KV a digit x adds 2-x to the size. On KE it adds 1-x. *)
Import Individual62 lin3r_rules lin3e20_zone lin3e221_loop lin3e223_place lin3e35_kap lin3e37_lean lin3e83_law lin3e137_cnt lin3e368_origin lin3e36_res
 lin3e92_inv lin3e92_crossz lin3e93_sweep lin3e96_ind lin3e134_tok lin3e787_stop lin3e227_relay lin3h05_origin lin3h94_tail lin3xt6_route lin3yb2_site.
Local Open Scope nat_scope.
Definition cpTurns o n q := turnsLeftO o (S n) (pairsO o q+4).
Definition cpWidth {o n} (RT:Route o n) q :=
 lin3xu5_route.oneW RT (cpTurns o n q+4) (cpDate o q).
(* With no cascade, the short crossing gives KV or KE and the long
   one K1. A cascade exchanges their roles. Only a full head can
   leave the short crossing on KE. *)
Definition cpNonK1 (b direct:bool) := if direct then negb b else b.
Definition cpExtra {o n} (RT:Route o n) q (b direct:bool) :=
 if direct then (if b then 1 else 0) else
 if lin3e709_walk.lastSide (rt_f RT) (cpTurns o n q) then 0 else 1.
Definition cpSide {o n} (RT:Route o n) q b :=
 if cpWide (level n) (cpAmount o q b (level n))
 then lin3e709_walk.lastSide (rt_f RT) (turnsLeftO o (S n) (cpHead o q b)) else false.
Import lin3f27_link.
(* All routes carry the same normalized width. The entry charge
   extra x fr also covers the first pair and the saved-gap walk. *)
Definition cpFront b direct (e:bool) :=
 if cpNonK1 b direct then (if e then FE else FV) else F1.
Definition cpSize {o n} (RT:Route o n) q b direct (e:bool) :=
 cpWidth RT q+cpExtra RT q b direct+lin3xu5_route.extra (rt_x RT) (cpFront b direct e).
Definition cpExit {o n} (RT:Route o n) q b direct (e:bool) :=
 atHead (rt_x RT) (rt_r RT+1) (upperP (level n)) (cpFront b direct e) (cpSize RT q b direct e).
Lemma cp_extra {o n} (RT:Route o n) q b direct : cpExtra RT q b direct<=1.
Proof. unfold cpExtra. destruct direct;[destruct b|destruct (lin3e709_walk.lastSide (rt_f RT) (cpTurns o n q))];lia. Qed.

Section Band.
Variables (o:bool) (n q:nat) (b:bool).
Local Notation k := (level n).
Local Notation j := (cpBase o q).
Local Notation d := (cpDate o q).
Local Notation m := (pairsO o q).
Local Notation h := (cpHead o q b).
Local Notation t := (cpAge o q b).
Local Notation u := (cpTurns o n q).
Local Notation u0 := (turnsLeftO o (S n) h).
Local Notation u1 := (turnsLeftO o (S n) (S h)).
Hypothesis Room : 2*m+12<=cntA (S n) o.
Lemma cp_turns :
 u0=u+(if b then 1 else 3) /\ u1=u+(if b then 0 else 2) /\ u0<=P0K k /\ t<=P0K k.
Proof.
 assert (B:m+1<=h<=m+3) by (unfold cpHead,cpSkip;destruct b;lia).
 pose proof (lin3h96_series.count_smallO o n) as Cs.
 destruct (turns_specO o (S n) (m+4) ltac:(lia)) as (_ & E).
 destruct (turns_specO o (S n) h ltac:(lia)) as (_ & E0).
 destruct (turns_specO o (S n) (S h) ltac:(lia)) as (_ & E1).
 unfold cpTurns,cpHead,cpSkip,cpAge,cpDate,cpTick,twoExtra,pairsO,countO in *.
 destruct b,o;cbn [origin] in *;repeat split;lia.
Qed.
Local Lemma cp_margin r P x d0 w w' : w=w' ->
 (fun e=>lin3e714_reserve.margin r P x d0 w 3 e)=lin3e714_reserve.margin r P x d0 w' 3.
Proof. intros ->. reflexivity. Qed.
Lemma cp_plain (RT:Route o n) e :
 lin3yb2_route.plainP RT u0 t b e=cpExit RT q b true e.
Proof.
 pose proof (proj1 cp_turns) as U. pose proof (rt_tag RT) as Sd. pose proof (rt_size RT) as Sz. pose proof (proj1 (rt_bit RT)) as X.
 unfold cpExit,atHead,cpSize,cpFront,cpWidth,lin3xu5_route.oneW,cpNonK1,cpExtra,cpAge,cpTick,lin3yb2_route.plainP,lin3xs8_wroute.deadX,lin3yb2_route.lateFourP,lin3yb2_route.lateFourW,lin3yb2_route.lateW.
 rewrite U. destruct b,e;cbv beta iota zeta delta [negb fK headDigit lin3xu5_route.extra];rewrite !(Nat.mul_add_distr_r u);
 apply cp_margin;lia.
Qed.
Local Lemma last_pair_side f v (four:bool) :
 lin3e709_walk.lastSide f (v+(if four then 0 else 2))=lin3e709_walk.lastSide f v.
Proof. destruct four;[rewrite Nat.add_0_r|replace (v+2) with (S (S v)) by lia];reflexivity. Qed.
Lemma cp_drop (RT:Route o n) :
 (if b then lin3ya5_route.quadP RT u1 t else lin3xu9_route.dropsP RT u1 t)=cpExit (o:=o) (n:=n) RT q b false false.
Proof.
 pose proof (proj1 (proj2 cp_turns)) as U. pose proof (rt_tag RT) as Sd. pose proof (rt_size RT) as Sz. pose proof (proj1 (rt_bit RT)) as X.
 unfold cpExit,atHead,cpSize,cpFront,cpWidth,lin3xu5_route.oneW,cpNonK1,cpExtra,cpAge,cpTick,lin3ya5_route.quadP,lin3xu9_route.dropsP,lin3ya5_route.quadW,lin3ya5_route.sideR,lin3xu9_route.dropsW.
 rewrite U. rewrite (last_pair_side (rt_f RT) u b).
 destruct b;cbv beta iota zeta delta [fK headDigit lin3xu5_route.extra];rewrite !(Nat.mul_add_distr_r u);
 apply cp_margin;lia.
Qed.
Local Notation a := (trailIndexO k o h).
Local Notation a' := (trailIndexO k o (S h)).
Local Notation i := (i0K k+(a-2)).
Local Notation Y := (cpAmount o q b k).
Local Notation direct := (cpNoDrop k Y).
Local Notation F := (pairBase k o m+10).
Hypothesis K : 6<=k.
Hypothesis D : first_dateO o k<=q.
Hypothesis Fit : lin3e36_resK.fitsK k F.
Hypothesis U4 : 4<=u.

(* Up to 60/13 the head fits directly. Up to 75/16 we instead read
   the nested head. Above that a cascade consumes the markers.
   The route determines which side will pay for the shorter child. *)
Variable RT : Route o n.
Definition cpHit R src :=
 exists hh aa v R0 dst,src -[tm]->* dst /\ firstIndex o hh=i0K k+aa /\ 2*hh+4<=cntA (S n) o /\
 (L6K k<=v)%N /\ tailAtO o n (Lres (S n)) hh aa t v R0 dst /\
 rt_land RT hh aa t v R0 (cpExit RT q b direct (cpSide RT q b)) R.

Theorem cp_read R src : cpBand k Y -> stopSpec k j d (cpMode b) -> cpSite o n q (cpMode b) R src -> cpHit R src.
Proof.
 intros B Test Site.
 assert (Times:h=m+cpSkip b /\ t<=d+cpSkip b /\ t<=d+2 /\ 3<=t /\ 2*S h+4<=cntA (S n) o).
 { unfold cpHead,cpAge,cpSkip,cpTick,cpDate,twoExtra. destruct b;repeat split;lia. }
 destruct Times as (H & T1 & T2 & T3 & N).
 destruct (lin3h96_stop.stop_index o n q _ h t D H T1 T2) as (K3 & A4 & X & Ei & Td & Lg & Ex).
 change (i+2=cpIndex o q b) in Ei.
 destruct (cp_slot o n q b R src K Test Site) as (cr & w & Paid & Gs & Sl).
 set (Rs:=cpBack b k cr R) in *.
 assert (I:i0K k+4<=firstIndex o h) by lia.
 assert (J:i0K k+(a'-2)=i+2 /\ a+1<=F).
 { clear -I. unfold trailIndexO,pairBase,firstIndex,cpHead,cpSkip in *. destruct b;split;lia. }
 destruct J as (J & Fn).
 assert (Eq:Yq k (i+2) (2+t)=Y).
 { rewrite Ei. reflexivity. }
 pose proof B as (Gate & P5). rewrite <-Eq in Gate,P5.
 pose proof (lin3e308_test.four_valid k j d Lg) as V.
 assert (Small:4*j+8*t<=4*(i+2)+8*d).
 { rewrite Ei. unfold cpIndex,cpAge,cpSkip,cpTick. destruct b;lia. }
 assert (V1:valOKh k i (t+1)).
 { replace (t+1) with (2+(t-1)) by lia. apply V. clear -Small T3. lia. }
 assert (V2:valOKh k (i+2) (t+2)).
 { rewrite (Nat.add_comm t 2). apply V. exact Small. }
 assert (E2:expOK (i+2) (2+t)) by (unfold expOK in *;lia).
 destruct cp_turns as (Tu & Tu' & Ub & Tb).
 pose proof (lin3e105_model.Yq_shift k i (2+t) Ex) as Yi.
 assert (Price:(2^pK k<=1280*Yq k i (2+t))%Z) by (clear -Yi P5;lia).
 pose proof (Z.pow_pos_nonneg 2 (pK k) ltac:(lia) ltac:(unfold pK;lia)) as Pos.
 unfold cpHit,cpSide. destruct (Z_lt_le_dec (60*Y) (13*2^pK k)) as [Edge|Edge].
 2:{ (* The slot itself is the head. The train keeps all its markers. *)
   assert (Cut:direct=true) by (unfold cpNoDrop;apply Z.leb_le;clear -Edge Pos;lia).
   rewrite Cut. rewrite <-Eq in Edge.
   assert (Lr:(p4 (P0K k)<=Z.of_N (lin3v21_fser.leanGap k i t (L6K k)))%Z).
   { apply (lin3w24_room.gap_room k i t K3);rewrite (Nat.add_comm t 2);clear -Gate Edge Pos;lia. }
   assert (C:(capK k<=tokJ k i (t+1))%Z).
   { apply (proj2 (lin3e134_tok.cross_Y k K3 i (t+1) ltac:(lia) ltac:(unfold expZ,expOK in *;lia))).
     pose proof (lin3e134_tok.Yq_j1 k K3 i (t+1) ltac:(lia) ltac:(unfold expZ,expOK in *;lia)) as E.
     replace (S (t+1)) with (2+t) in E by lia. clear -Gate Yi E;lia. }
   pose proof (lin3h94_placed.placed_trailO o n h t w (Lres (S n)) Rs src F I Fit ltac:(lia) ltac:(lia) V1 Sl) as Start.
   assert (N0:2*h+4<=cntA (S n) o) by lia.
   destruct (lin3v09_head.cross_core o n _ h a t (L6K k) _ src A4 ltac:(lia) X N0 Ex Price
     (or_intror (lin3xu6_ser.room_exact k i t (L6K k) K3 Lr)) (N.le_refl _) Start) as (dst & Run & At).
   exists h,a,(L6K k),(lin3f01_enter.trainRuns (PK k) w Rs),dst.
   split;[exact Run|]. split;[exact X|]. split;[exact N0|]. split;[exact (N.le_refl _)|]. split;[exact At|].
   rewrite <-cp_plain.
   refine (lin3yb2_route.plain_land o n RT h t w R b (cpWide k Y) cr A4 X N0 T3 Td ltac:(lia) Ex Price _ C Lr Gs Paid).
   rewrite <-Eq. unfold cpWide. destruct (Z.leb_spec (4*2^pK k) (15*Yq k (i+2) (2+t)));lia. }
 assert (SmallBand:(60*Y<13*2^pK k /\ 2^pK k<=5*Y)%Z) by exact (conj Edge (proj2 B)).
 assert (Wide:cpWide k Y=false) by (unfold cpWide;apply Z.leb_gt;clear -Edge Pos;lia).
 rewrite Wide. rewrite <-Eq in Edge.
 assert (Cap:(capK k<=tokJ k (i+2) (t+1))%Z).
 { apply (proj2 (lin3e134_tok.cross_Y k K3 (i+2) (t+1) ltac:(lia) ltac:(unfold expZ,expOK in *;lia))).
   pose proof (lin3e134_tok.Yq_j1 k K3 (i+2) (t+1) ltac:(lia) ltac:(unfold expZ,expOK in *;lia)) as E.
   replace (S (t+1)) with (2+t) in E by lia.
   clear -Edge E Pos;lia. }
 destruct direct eqn:Cut.
 - unfold cpNoDrop in Cut. apply Z.leb_le in Cut.
   assert (HT:lin3yb2_high.headTok k Y (tokJ k (i+2) (t+2))).
   { exists (i+2),(t+2). replace (t+2) with (2+t) by lia.
     split;[lia|]. split;[exact E2|]. split;[|exact (conj Eq eq_refl)].
     rewrite Ei. unfold cpIndex,cpAge,cpBase,cpDate,cpTick,cpSkip,nextEight,twoExtra,indexO,countO.
     destruct b,o;cbn [origin];split;lia. }
   destruct (lin3yb2_high.low_nest k _ _ K HT SmallBand Cut) as (e0 & es & Win).
   destruct (lin3yb2_route.win_head k (i+2) (t+2) e0 es K ltac:(lia) Win) as (Mb & Wf).
   destruct (late_slot o (length es) _ _ _ n h i t w Rs F src K ltac:(lia) I Fit ltac:(lia)
     A4 X eq_refl N V1 Ex Price Cap Mb (Wf ltac:(rewrite (Nat.add_comm t 2);exact E2)) Sl)
     as (dst & Run & End & _ & Ser).
   exists (S h),(a+2),(L6K k),(lin3yb2_route.lateRearT k (tokJ k (i+2) (t+2)) e0 es w Rs),dst.
   split;[exact Run|]. split;[unfold firstIndex in *;lia|]. split;[exact N|]. split;[exact (N.le_refl _)|]. split;[exact End|].
   rewrite <-cp_plain.
   exact (lin3yb2_route.late_land o n RT h a t (i+2) (t+2) e0 es w R b cr K A4 X N ltac:(lia)
     ltac:(rewrite (Nat.add_comm t 2);exact E2) Win Ser ltac:(lia) Tb Gs Paid).
 - unfold cpNoDrop in Cut. apply Z.leb_gt in Cut. rewrite <-Eq in Cut.
   rewrite <-J in E2,Cap,P5,Cut,V2.
   destruct (lin3xw6c_cross.cross_tailA o n (lin3ya5_route.sideR RT u1) h t w Rs src F I Fit Fn T3 N V1 V2 E2 Cut P5 Cap Gs Sl)
     as (vs & g & p & rest & Rt & dst & Run & Rear & A4' & X' & Ser & End).
   exists (S h),a',(L6K k),(trailRuns (vs++[g]) Rt),dst.
   split;[exact (progress_evstep _ _ _ Run)|]. split;[exact X'|]. split;[exact N|]. split;[exact (N.le_refl _)|]. split;[exact End|].
   rewrite <-cp_drop.
   assert (Turn:4<=u1<=P0K k) by (clear -Tu Tu' U4 Ub;destruct b;lia).
   assert (Age:1<=t<=P0K k) by lia.
   pose proof (lin3xw6c_cross.lean_broad k K) as Lean.
   refine (lin3yb2_route.frozen_land o n RT (S _) _ _ _ vs g p rest b cr Rt R A4' X' N Ser Turn Age Lean _ Paid).
   clear -Rear. unfold lin3ya5_site.shortRear,lin3xv3_num.dropsRearG,lin3xx5_walk.due.
   unfold lin3xu9_route.dropsRearB,lin3xv3_num.dropsRearG in Rear. tauto.
Qed.

Import lin3xh4_ser.
(* In a short merge the head is hidden. The route reads the same
   rear and sees the same size as after a cascade. *)
Theorem cp_end R src : cpRange k Y ->
 stopSpec k j d (cpSelect b k Y) -> cpSite o n q (cpSelect b k Y) R src ->
 cpHit R src.
Proof.
 intros (Gate & Lo). unfold cpSelect. destruct (Z.leb_spec (2^pK k) (5*Y)) as [P|P].
 - intros Test Site. exact (cp_read R src (conj Gate P) Test Site).
 - intros Test (A & s & x & C & Bound & After).
   assert (W:cpWide k Y=false) by (unfold cpWide;apply Z.leb_gt;clear -Lo P;lia).
   assert (Cut:direct=false) by (unfold cpNoDrop;apply Z.leb_gt;clear -Lo P;lia).
   unfold cpHit,cpSide. rewrite W,Cut,<-cp_drop.
   assert (Ej:firstIndex o m=j).
   { unfold cpBase,nextEight,indexO,pairsO,firstIndex. destruct o;cbn [origin];lia. }
   cbv beta iota zeta delta [lin3e787_after.afterFirst] in After.
   rewrite Ej in After.
   assert (H:S h=m+S (cpSkip b) /\ t<=d+S (cpSkip b) /\ t<=d+2 /\ 2*S h+4<=cntA (S n) o).
   { unfold cpHead,cpAge,cpSkip,cpTick. destruct b;repeat split;lia. }
   destruct H as (H & T1 & T2 & N).
   destruct (lin3h96_stop.stop_index o n q _ (S h) t D H T1 T2) as (K3 & A4 & X & _ & _ & Lg & _).
   destruct cp_turns as (Tu & Tu' & Ub & Tb).
   assert (U:4<=u1<=P0K k) by (clear -Tu Tu' U4 Ub;destruct b;lia).
   assert (T:1<=t<=P0K k) by (unfold cpAge,cpTick in *;destruct b;lia).
   assert (Head:S h=mergeHead b m) by (unfold cpHead,cpSkip,mergeHead;destruct b;lia).
   assert (Age:t=mergeAge b d) by (unfold cpAge,cpTick,mergeAge;destruct b;lia).
   rewrite Head in A4,X,N,U|-*. rewrite Age in T|-*.
   set (side:=lin3ya5_route.sideR RT (turnsLeftO o (S n) (mergeHead b m))).
   set (g0:=lin3e223_token.lowerGap k j d (bigToken s x)).
   set (cr:=lin3e223_cycle.cycleRear k j d g0).
   set (w:=if b then lin3e222_pair.produced k j d else g0).
   assert (Merge:cpPaid b k cr /\ lin3e448_cross.arrival_data k (mergeIndex b j) (mergeAge b d) /\
     src=lin3e448_cross.before_merge k (mergeIndex b j) (mergeAge b d) w
      (restAt k o (cntA (S n) o) (mergeHead b m) (Lres (S n))) (lin3b2_rle.den (cpBack b k cr R) 0inf) /\
     lin3ya5_site.mergeBand k j d b side w).
   { destruct b.
     - destruct After as (_ & Data & ->).
       pose proof Test as (One & M2 & E4 & _).
       split;[exact (lin3f16_price.rear_price_at k _ _ _ _ s x ltac:(lia) A C (proj1 One) (proj1 M2))|].
       split;[exact Data|]. split;[unfold cpBack;rewrite (lin3f01_enter.older_runs k cr R);reflexivity|].
       split;[reflexivity|]. rewrite (cp_meter o q true k K3 Lg) in Lo,P.
       apply (lin3xx5_num.drop_exact side k j d K);[| |exact Lg|exact Test|exact Lo|exact P].
       + unfold cpDate,twoExtra. lia.
       + unfold cpDate,twoExtra,countO,cpBase,nextEight,indexO. destruct o;cbn [origin];lia.
     - destruct After as (Data & ->). split;[exact I|]. split;[exact Data|]. split;[reflexivity|].
       change (11*2^pK k<=75*Yq k (j+2) (2+(d+1)))%Z in Lo. rewrite Nat.add_1_r in Lo.
       exact (conj (lin3xu9_site.gap_two k _ _ j d s x K3 (proj1 Test) C A) Lo). }
   destruct Merge as (Paid & Data & -> & Band).
   destruct (lin3ya5_site.merge_tail o n q b side w (cpBack b k cr R) D Room Fit Test Band Data)
     as (v & vs & g & p & rest & Rt & dst & Path & Pay & Bv & Rear & Ser & At).
   exists (mergeHead b m),(trailIndexO k o (mergeHead b m)),v,(trailRuns (vs++[g]) Rt),dst.
   split;[exact (progress_evstep _ _ _ Path)|]. split;[exact X|]. split;[exact N|].
   split;[exact Pay|]. split;[exact At|].
   exact (lin3yb2_route.frozen_land o n RT _ _ _ v vs g p rest b cr Rt R A4 X N Ser U T Bv Rear Paid).
Qed.
End Band.
End lin3yb3_site.

Module lin3yb3_reg.
(* From either origin the first pair is four turns before the
   common reference point of the even crossings. *)
Import Individual62 lin3r_rules lin3e20_zone lin3e221_loop lin3e35_kap lin3e83_law lin3e368_origin lin3e137_cnt lin3e787_stop
 lin3h05_origin lin3h94_tail lin3xt6_route lin3yb2_site lin3yb3_site lin3xs4_stop.
Local Open Scope nat_scope.
Theorem pair_pass o n q b (RT:Route o n) :
 let k:=level n in let m:=pairsO o q in let Y:=cpAmount o q b k in
 6<=k -> first_dateO o k<=q -> 2*m+24<=cntA (S n) o -> lin3e36_resK.fitsK k (pairBase k o m+10) ->
 stopSpec k (cpBase o q) (cpDate o q) (cpSelect b k Y) -> cpRange k Y -> passAt RT q.
Proof.
 intros k m Y K D Space Fit Test Band.
 assert (Width:cpWidth RT q=widthAt RT q).
 { pose proof (turns_gap o (S n) m (m+4) 4 eq_refl ltac:(lia)) as Turns.
   unfold cpWidth,cpTurns,widthAt. fold m. rewrite Turns. reflexivity. }
 set (side:=cpSide RT q b). set (direct:=cpNoDrop k Y).
 exists (cpFront b direct side),(cpExtra RT q b direct),(cpExit RT q b direct side).
 split;[apply cp_extra|]. split.
 - intros s Hit. exists 3. split;[reflexivity|].
   unfold cpExit,cpSize in Hit. rewrite Width in Hit. destruct (cpFront b direct side);exact Hit.
 - intros rear src Start.
   assert (En:lin3e221_blocks.enables k (cpBase o q) (cpDate o q)).
   { unfold cpSelect in Test. destruct (Z.leb (2^pK k) (5*Y)) in Test;destruct b;
     first [exact (proj1 Test)|exact (proj1 (proj1 Test))]. }
   assert (N:2*m+12<=cntA (S n) o) by lia.
   destruct (lin3v20_arrive.stop_arrival o n q rear (cpSelect b k Y) src ltac:(unfold lin3e223_cycle.fourMore;fold m;lia) Fit Test En Start)
     as (mid & Run & Site & _).
   destruct (cp_end o n q b N K D Fit (lin3e700_space.space_turnsO o (S n) m (m+4) Space ltac:(lia)) RT
     rear mid Band Test Site) as (h & a & g & R & dst & Move & X & Count & _ & At & Read).
   exists h,a,(cpAge o q b),g,R,dst. split;[exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ Run) Move)|].
   exact (conj X (conj Count (conj At Read))).
Qed.
End lin3yb3_reg.

Module lin3yb3_kid.
Import Individual62 lin3r_rules lin3e20_zone lin3e221_loop lin3e35_kap lin3e83_law lin3e91_chain lin3e699_guard lin3e699_pin lin3e705_end lin3e712_rest
 lin3e787_stop lin3h94_tail lin3xt6_route lin3yb2_site lin3yb3_site.
Local Open Scope nat_scope.
Import lin3e716_iter lin3e37_lean lin3e659_bound lin3e137_cnt lin3e223_place lin3e716_rear.
Local Notation lowD := lin3e257_measured.lowD.
Local Notation due := lin3e504_hist.due.
Local Opaque lastTurn rearAfter wideMarker cntA.
(* At the next date four turns become a saved marker. Its width
   is one short of four turns, so increment the head charge by one. *)
Theorem child n z j : let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=0 -> lin3xs4_stop.finalVisit n j -> lin3ya4_rear0.RearStop n.
Proof.
 intros k q Kz K4 (Date & Fee & Pass). assert (K:7<=k) by lia.
 destruct (lin3f02_site.four_single n K4) as (Ev & One).
 set (RT:=route_kid n K Ev One).
 destruct (Pass RT) as (fr & e & Q & E & T & Pos & Out & Run).
 intros u m B src (Root & Lt & Mb & Sw) Site. fold k q in Date,T,Lt,Root,Mb,Sw|-*.
 destruct (Run u m B src (Nat.lt_le_incl _ _ Lt) Site) as (h & a & t & g & R & mid & Path & X & N & At & Read).
 destruct (lin3f02_last.tail_child n h a t g R mid Ev One X N At) as (dst & Move & End).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Path Move)|].
 do 2 eexists. split;[exact End|].
 change (kidLand n h a t g R Q (trailRuns (previousGaps k j)
   (rearAfter (lowD k 3) (due k 0) u m (S (j-u)) B))) in Read.
 destruct Read as (s & obj & len & Step & Hit & Eq).
 destruct (Out s Hit) as (c & Cc & M).
 pose proof (lin3e700_space.room_to_cross n (Nat.lt_le_incl _ _ K)) as Room.
 pose proof (proj1 (proj2 Room)) as Rm. fold k q in Rm.
 assert (Qs:2*q+22<=P0K k).
 { pose proof (lin3h96_series.count_smallO false n) as Cs. fold k in Cs. clear - Cs Rm. lia. }
 set (v:=turnsLeft (S n) (18+4*j)).
 assert (Turns:turnsLeft (S n) (18+4*q)=v+4*(j-q)).
 { apply (turns_gap false (S n) (18+4*q) (18+4*j) (4*(j-q)));clear - Rm Date;lia. }
 assert (Charge:turnsLeft (S n) (18+4*q)*(PK k+3)+S (q-u)*(upperP k+3)+(PK k+4)=
   v*(PK k+3)+S (j-u)*(upperP k+3)+(PK k+4+(j-q))).
 { rewrite Turns. replace (S (j-u)) with (S (q-u)+(j-q)) by (clear - Date Lt;lia).
   unfold upperP,Pnx. ring. }
 unfold lin3zg_exit.reads. fold k q. rewrite Charge.
 refine (lin3zg_exit.exit_walk k j u m v (PK k+4+(j-q)) B K ltac:(clear - Date;lia)
   (or_introl (lin3e700_space.space_turns n q (18+4*j) Room ltac:(clear - Date;lia)))
   (lin3zg_exit.turns_small n _) ltac:(clear - Date Qs;lia) ltac:(clear - Date Lt;lia) Mb Root Sw Fee
   _ obj len s (lin3xs4_stop.widthAt RT j+e+lin3xu5_route.extra (rt_x RT) fr) c fr _ _ Step _ Cc _ Eq).
 - destruct fr;[right;discriminate|right;discriminate|left;apply Pos;reflexivity].
 - destruct fr;exact M.
 - assert (Sd:tailSeedO false (S n)=1) by (change (tailSeed (S n)=1);unfold tailSeed;rewrite Ev,One;reflexivity).
   rewrite lin3xs4_stop.ordinary_width. unfold lin3xu5_route.oneW. fold k v.
   change (rt_x RT) with 0. change (rt_w RT) with (PK k+4). rewrite Sd.
   clear - E T Qs Date. destruct fr;cbn [lin3xu5_route.extra];lia.
Qed.
End lin3yb3_kid.

Module lin3ya5_stops.
(* The ordinary, child and line routes use the same six price intervals. *)
(* Read the same six price intervals at either origin. At each even
   pair a single cut separates full merges from all shorter endings. *)
Import Individual62 lin3r_rules lin3e221_loop lin3e35_kap lin3yb2_site lin3e787_stop.
Local Open Scope nat_scope.
Local Notation pK := lin3e83_law.pK.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation measured := lin3e699_pin.measured.
Local Notation chooseStop := lin3e787_stop.chooseStop.
Local Opaque lin3e699_guard.lastTurn lin3e699_pin.measured lin3e83_law.pK lin3h92_meter.lastTurnL lin3h92_meter.measuredL.
Lemma price_cases k y (G:Prop) :
 let a:=(2^pK k)%Z in
 (a<=160*1021*256*1021*y)%Z ->
 (pick a y=CrossOne -> G) ->
 (forall b,pick a y=cpSelect b k (cpFactor b y) -> cpRange k (cpFactor b y) -> G) ->
 (fullPrice false a y -> G) ->
 (pick a y=CrossThree -> G) ->
 (fullPrice true a y -> G) -> G.
Proof.
 intros a Top C1 Pair M2 C3 M4.
 assert (Short:forall b,cpRange k (cpFactor b y) -> G).
 { intros b [L U]. apply (Pair b);[|split;assumption]. unfold pick,cpSelect. fold a in L,U |- *.
   destruct (Z.leb_spec a (5*cpFactor b y));destruct b;unfold cpFactor in *;
   repeat match goal with |- context [(?x <=? ?z)%Z] => destruct (Z.leb_spec x z);try lia end;
   reflexivity. }
 destruct (Z_lt_le_dec (5*y) a) as [E1|E1].
 2:{ apply C1. unfold pick. rewrite (proj2 (Z.leb_le _ _) E1). reflexivity. }
 destruct (Z_lt_le_dec (75*(1021*y)) (11*a)) as [B2|B2].
 2:{ apply (Short false). split;[cbn [cpFactor];lia|exact B2]. }
 destruct (Z_lt_le_dec (160*1021*y) a) as [E2|E2].
 2:{ apply M2. split;[exact B2|cbn [cpFactor];lia]. }
 destruct (Z_lt_le_dec (5*256*1021*y) a) as [E3|E3].
 2:{ apply C3. unfold pick.
     repeat match goal with |- context [(?x <=? ?z)%Z] => destruct (Z.leb_spec x z);try lia end. reflexivity. }
 destruct (Z_lt_le_dec (75*(1021*256*1021*y)) (11*a)) as [B4|B4].
 - apply M4. split;[exact B4|cbn [cpFactor];lia].
 - apply (Short true). split;[cbn [cpFactor];lia|exact B4].
Qed.
(* Make the choice before deciding how the return is read. The two
   origins use the same six intervals at different starting amounts. *)
Import lin3e368_origin lin3h05_origin lin3e137_cnt lin3e308_gate lin3xt6_route lin3xs4_stop.
Theorem route_at o n q y :
 let k:=level n in let p:=pairsO o q in let j:=cpBase o q in let d:=cpDate o q in
 6<=k -> first_dateO o k<=q -> 2*p+24<=cntA (S n) o -> lin3e36_resK.fitsK k (pairBase k o p+10) ->
 amount k j d=y -> (2^pK k<=160*1021*256*1021*y)%Z -> stopSpec k j d (pick (2^pK k) y) ->
 (forall RT:Route o n,passAt RT q) \/ fullPrice true (2^pK k) y.
Proof.
 intros k p j d K D Space Fit Amount Low Test.
 pose proof (lin3v20_tail4.large_line o n q D) as Large.
 apply (price_cases k y);[exact Low| | | | |].
 - intro E. rewrite E in Test. left. intro RT. exact (first_pass o n q RT D Space Fit Test).
 - intros b E Band. rewrite E in Test. left. intro RT.
   pose proof (cp_meter o q b k ltac:(lia) Large) as Price. fold j d in Price. rewrite Amount in Price.
   apply (lin3yb3_reg.pair_pass o n q b RT K D Space Fit);fold k;rewrite Price;assumption.
 - intro Price. left. intro RT.
   destruct (lin3v04_band.full_merge false k j d y ltac:(lia) Large Amount Price) as (Stop & _ & Band).
   exact (older_pass o n q RT D Space Fit MergeTwo Stop (or_intror (conj eq_refl Band))).
 - intro E. rewrite E in Test. left. intro RT. exact (older_pass o n q RT D Space Fit CrossThree Test (or_introl eq_refl)).
 - intro Price. right. exact Price.
Qed.
Theorem route_cases n i : let k:=level n in let q:=lastTurn k in
 k=i+6 -> (forall RT,shortPass n RT) \/ lin3xs8_band.fullFour k q.
Proof.
 intros k q Ki. assert (K:6<=k) by lia.
 destruct (lin3e700_space.room_to_cross n K) as (D & Space & Fit).
 apply (route_at false n q (measured k q) K D Space Fit).
 - unfold cpBase,cpDate. destruct (lin3e787_site.ordinary_date q) as (J & T).
   rewrite J,T. exact (lin3e699_guard.meter_formula k (q+2)).
 - exact (proj1 (Z.ltb_ge _ _) (proj1 (proj2 (lin3e699_bound.turn_spec k K)))).
 - unfold cpBase,cpDate. destruct (lin3e787_site.ordinary_date q) as (J & T).
   rewrite J,T. exact (stop_exact k q K eq_refl).
Qed.
Lemma stopping_date n i : level n=i+6 -> exists j,finalVisit n j.
Proof.
 intro Ki. assert (K:6<=level n) by lia. destruct (route_cases n i Ki) as [Pass|W].
 - eexists. exact (lin3xs8_stop.short_visit n K Pass).
 - eexists. exact (lin3xs8_stop.full_visit n K W).
Qed.
Theorem reg_stop n0 i : let n:=S n0 in let k:=level n in k=i+6 ->
 k mod 4=2 \/ k mod 4=3 -> exists mm,lin3xs4_stop.stopAt n i mm.
Proof.
 intros n k Ki Rt. destruct (stopping_date n i Ki) as (j & Visit).
 exists j. exact (regular_pass n0 i j Ki Rt Visit).
Qed.
Theorem rear_stop n z : let k:=level n in k=z+7 -> k mod 4=0 -> lin3ya4_rear0.RearStop n.
Proof.
 intros k Kz K4. destruct (stopping_date n (S z) ltac:(lia)) as (j & Visit).
 exact (lin3yb3_kid.child n z j Kz K4 Visit).
Qed.
(* The line *)
Section Line.
Variable N : nat.
Local Notation k := (level N).
Hypothesis K9 : 9<=k.
Hypothesis K41 : k mod 4=1.
Local Notation q := (lin3h92_meter.lastTurnL k).
Local Notation lift := (lin3x07_four.qeLift N).
Theorem line_stop : exists j fr qe,q<=j<=S q /\ fr<>lin3f27_link.FV /\
 lift<=qe<=lift+lin3e223_place.upperP k+10 /\ lin3ya7_exit.lineExit N j fr qe.
Proof.
 pose proof (lin3xw5_facts.date_line k ltac:(lia)) as D.
 pose proof (lin3xs8_lband.line_site N D) as Test.
 destruct (lin3v20_room.line_room N _ (le_n _)) as (Space & Fit).
 destruct (route_at true N _ _ ltac:(fold k;lia) D Space Fit (lin3xs8_lband.line_amount N)
   (proj1 (Z.ltb_ge _ _) (proj1 (lin3i38_budget.turn_cutL k))) Test) as [Pass|H].
 - pose proof (lin3xw5_facts.kept_at_last k K9) as Zq.
   destruct (lin3ya7_exit.immediate N ltac:(lia) K41 Zq Pass) as (fr & qe & F & Near & Ex).
   exists q,fr,qe. split;[lia|]. split;[exact F|]. split;[|exact Ex].
   rewrite (lin3yb1_own.short_offset N) in Near. clear - Near. lia.
 - assert (Fee:lin3f27_link.feeBound (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due true k 0) (S q)).
   { apply (lin3xw5_facts.fee_next k K9). destruct H as [L U]. cbn [cpFactor] in L,U. lia. }
   destruct (lin3ya7_exit.delayed N ltac:(lia) K41 H Fee) as (fr & F & Ex).
   exists (S q),fr,lift. split;[lia|]. split;[exact F|]. split;[lia|exact Ex].
Qed.
End Line.
End lin3ya5_stops.
