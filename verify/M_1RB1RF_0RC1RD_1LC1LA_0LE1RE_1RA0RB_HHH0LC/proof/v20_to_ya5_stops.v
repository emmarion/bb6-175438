(* 9 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e488_to_e607_rise f80_to_xv9_deep d18_to_d26_hand exv_to_exv_dates b2_to_s3_walk d0_to_e18_cycle e108_to_xv8_fall
 e134_to_i06_rear e137_to_e293_walk e17_to_e54_endl e206_to_e618_low e20_to_xh4_ser e210_to_e690_price e221_to_e308_gate e227_to_e373_lift
 e270_to_e615_leaf e331_to_e709_stage e35_to_e702_origin e37_to_e127_toti e445_to_i49_final e450_to_xw2_fold e494_to_h10_route e556_to_i44_tape
 e702_to_xd9_head e702_to_xu6_ser e708_to_v21_tight e74_to_e96_ind e768_to_ya5_kstop e772_bounds_to_bounds e774_to_e775_base e774_to_xu9_res
 e21_to_e196_balance e83_to_e105_model e89_to_e493_accept e89_to_e701_range ex1_to_ya1_cond f01_to_xw2_walk xu9_to_ya5_site
 e131_to_f79_base xx3_to_yb1_mslot e726_to_xu2_inst exi_to_xx3_fit xm9_to_xs8_wroute e9_to_e16_pi e15_to_e17_bval e478_to_e478_gen e112_to_e216_room
 xv3_to_ya5_walk e121_to_e202_path.
From L3 Require lin3xu6_core.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3xw6c_band.
(* The numbers of the cascade for every R > 75/16.  X = 4^PK = 16 a^4, a = 2^pK, A = the merge's deficit two indices on, Y = its measured price.
   high_window_all: 75 Y < 16 a (R > 75/16) and a <= 5 Y (R <= 5) give 32 X + 64 PK + 1000 <= A, 2 A <= 69 X and a strip j = S i0 of lin3xu2_core.onStrip with j <= P0K.
   Reason: 75 Y <= 16 a - 1 (integers) gives 512 X - 15 A >= 100 a^3, and strip j ends at 512 X - 40 X / 4^j, so j <= P0K (4^P0K = a^2) is always enough. *)
Import lin3e35_kap lin3e83_law lin3e92_inv lin3e134_tok lin3e772_index lin3e774_residue lin3xu2_core.
Local Open Scope Z_scope.
Theorem high_window_all k i j : let P:=PK k in let x:=remT k i j in (3<=k)%nat -> (2<=j)%nat -> expOK i j ->
 75*Yq k i j<16*2^pK k -> 2^pK k<=5*Yq k i j ->
 32*scale P+64*Z.of_nat P+1000<=chargeAt P x /\ 2*chargeAt P x<=69*scale P /\ exists i0,(S i0<=P0K k)%nat /\ onStrip P (S i0) x.
Proof.
 intros P x K J E Lo Hi.
 pose proof (lin3e134_tok.Price.cascade k i j K E Lo Hi) as (Q1 & Q2).
 pose proof (lin3e134_tok.Price.width k) as Xe. cbv zeta in Xe.
 destruct (A_big k K) as [B G].
 assert (Ep:Z.of_nat P=2*pK k+2) by (unfold P,PK,pK;lia).
 change (lin3e701_range.deficit k i j) with (chargeAt P x) in Q1,Q2. fold P in Q1,Q2,Xe. change (4^Z.of_nat P) with (scale P) in Q1,Q2,Xe.
 set (a:=2^pK k) in *.
 split;[clear - Q2 B G Ep;lia|]. split;[lia|].
 assert (Sa:scale (P0K k)=a*a).
 { unfold scale,a,pK. change 4 with (2^2). rewrite <-Z.pow_mul_r,<-Z.pow_add_r by (clear - a;lia). f_equal. lia. }
 assert (Q3:40*scale (P-P0K k)<=512*scale P-15*chargeAt P x).
 { apply Z.le_trans with (100*(a*a*a));[|lia]. apply (Z.mul_le_mono_pos_l _ _ (a*a));[clear - B a;nia|]. rewrite <-Sa at 1.
   replace (scale (P0K k)*(40*scale (P-P0K k))) with (40*scale P) by (replace P with (P0K k+(P-P0K k))%nat at 1 by (unfold P,PK;lia);rewrite scale_add;ring). rewrite Xe.
   replace (a*a*(100*(a*a*a))) with (100*a*(a*a*a*a)) by ring. replace (40*(16*(a*a*a*a))) with (640*(a*a*a*a)) by ring. apply Z.mul_le_mono_nonneg_r;(clear - B a;lia). }
 destruct (strip_at P x (P0K k) ltac:(lia)) as (j0 & J0 & On).
 { pose proof (lin3xu2_seed.raise_closed (S (P0K k)) P ltac:(unfold P,PK;lia)) as C. change (S P-S (P0K k))%nat with (P-P0K k)%nat in C. rewrite scaleS in C. unfold lin3e775_seed.lowStart. lia. }
 destruct j0 as [|i0];[pose proof (strip_zero P x On);lia|exists i0;exact (conj J0 On)].
Qed.
End lin3xw6c_band.

Module lin3xw6c_cross.
(* A crossing that takes the cascade, from the slot to the finished trail, for every 75/16 < R <= 5 (75 Y < 16*2^pK). *)
(* The remaining tape after a pair and the lower bound on its last gap. *)
Import lin3b1_jump lin3b2_rle lin3e93_sweep lin3h94_tail lin3e137_cnt lin3e35_kap lin3e83_law lin3e92_inv lin3e92_crossz lin3e96_ind lin3e368_origin
 lin3e37_lean lin3e451_pairs lin3xv3_num lin3h94_placed lin3r_rules lin3r_round lin3e9_inv lin3e20_asc.
Local Open Scope nat_scope.
Local Opaque lin3xw6c_band.high_window_all.
(* The closing gap 6L of the slot is one step of the trail, on strips 1, 2, .. of the cascade.
   Behind it the trail stands one turn on, its head the lean gap. *)
Lemma lean_broad ka : 3<=ka -> lin3e707_token.broad ka (L6K ka).
Proof.
 intro K. pose proof (lin3e38_sz.regP ka ltac:(lia)) as Rg. pose proof (lin3e38_sz.L_A _ Rg) as LA. pose proof (p4_eq (PK ka)) as Ep. pose proof (p4_eq (P0K ka)) as Eo.
 assert (E:Z.of_N (L6K ka)=(6*Z.of_N (LpN (PK ka)))%Z) by (lia).
 pose proof (Z.pow_le_mono_r 4 (Z.of_nat (P0K ka)) (Z.of_nat (PK ka)) ltac:(lia) ltac:(unfold PK;lia)) as Mo.
 unfold lin3e707_token.broad. rewrite E,?Ep,?Eo. lia.
Qed.
Lemma cross_high o m h0 t w (Rr:list run) (Tail:list run->Prop) c :
 let ka:=S m+2 in let a1:=firstIndex o h0 in let h:=S h0 in let a:=firstIndex o h in let i:=a-2 in
 2<=t -> 2*h+4<=cntA m o -> valOKh ka (a1-2) (t+1) -> (capK ka<=tokJ ka i (t+1))%Z ->
 (forall s n G,(s<=2*LpN (S (PK ka)))%N -> (Z.of_N G-Z.of_N (lin3e9_unit.bOf (S (PK ka)) s)=remT ka i (2+t))%Z -> exists Rt,Tail Rt /\
  forall l0,Arr l0 [] (PK ka) s n G (lin3e9_inv.trailR [L6K ka] (lin3d25_train.train lin3d28_dd.Long (PK ka) w (den Rr 0inf))) -[tm]->+
   lin3e13_turn.ready (ls l0 (btoks [6+3*s+n]%N)) ([S0]^^(N.to_nat (L6K ka)) *> den Rt 0inf)) ->
 placed_slot m o h0 t w (Lres m) (den Rr 0inf) c ->
 exists Rt dst,Tail Rt /\ c -[tm]->+ dst /\ lin3e108_l1s.TrL ka a t (L6K ka) [] Rt (leftFrom ka a (Lres m)) dst.
Proof.
 intros ka a1 h a i T2 N V1 Cap Turn Sl. assert (K:3<=ka) by (unfold ka;lia).
 assert (Ea:a1+2=a) by (unfold a1,a,h,firstIndex;lia).
 assert (Ei:a1-2+2=i) by (unfold valOKh,i in *;lia).
 pose proof (placed_trailO o m h0 t w (Lres m) Rr c ltac:(lia) V1 Sl) as Start.
 fold ka a1 in Start.
 rewrite (left_pair ka a1 _ K (list_fits o m (S a1) ltac:(unfold a1,firstIndex;clear - N;lia))) in Start.
 destruct t as [|d];[exfalso;lia|].
 destruct (lin3e94_trunc.trail_turn ka K a1 (S d) d _ _ _ c (list_fits o m (S a1) ltac:(unfold a1,h,firstIndex in *;clear - N;lia)) (Nat.lt_succ_diag_r d)
   ltac:(rewrite Ei;replace (d+2) with (S d+1) by lia;exact Cap) Start) as (s1 & n1 & G1 & Hs1 & Hb & EG & Next).
 rewrite Nat.sub_diag in Next. rewrite Ei in EG. replace (d+3) with (2+S d) in EG by lia.
 destruct (Turn s1 n1 G1 Hs1 ltac:(clear -Hb EG;lia)) as (Rt & Good & Go).
 destruct (Next (L6K ka) Rt) as (c1 & Run & At).
 { intro l0. cbn [seq map app lin3e108_l1s.runsL]. rewrite lin3e20_zone.trailRuns_den,lin3e20_zone.denA_some,Nat2N.id. exact (Go l0). }
 rewrite Ea in At. replace (d+1) with (S d) in At by lia. exists Rt,c1. exact (conj Good (conj Run At)).
Qed.
Theorem cross_tailA o m (four side:bool) h0 t w (Rr:list run) c :
 let ka:=S m+2 in let a1:=firstIndex o h0 in let h:=S h0 in let a:=firstIndex o h in let i:=a-2 in
 3<=t -> 2*h+4<=cntA m o ->
 valOKh ka (a1-2) (t+1) -> valOKh ka i (t+2) -> expOK i (2+t) ->
 (75*Yq ka i (2+t)<16*2^pK ka)%Z -> (2^pK ka<=5*Yq ka i (2+t))%Z -> (capK ka<=tokJ ka i (t+1))%Z -> gapSizeR ka w ->
 placed_slot m o h0 t w (Lres m) (den Rr 0inf) c ->
 lin3ya5_site.droppedTail o m h t four side Rr c.
Proof.
 intros ka a1 h a i T3 N V1 V2 Ex2 Band P5 Cap Gs Sl. assert (K:3<=ka) by (unfold ka;lia).
 destruct (lin3xw6c_band.high_window_all ka i (2+t) K ltac:(lia) Ex2 Band P5) as (Lo & Up & i0 & I2 & Str).
 pose proof (Z.pow_nonneg 2 (pK ka) ltac:(lia)) as Pos.
 rewrite (Nat.add_comm t 2) in V2. pose proof (remT_resH ka K i (2+t) V2) as Mod.
 destruct (cross_high o m h0 t w Rr (fun R=>exists vs g p rest Rt,R=lin3e20_zone.trailRuns (vs++[g]) Rt /\
   dropsRearG (lin3ya5_price.wordPriceB ka side) ka vs g p rest Rt Rr) c ltac:(lia) N V1 Cap) as (R & c1 & (vs & g & p & rest & Rt & -> & Rear) & Run1 & At);[|exact Sl|].
 { intros s n G Hs Hx. destruct (lin3xu9_high.high_drops ka side _ s n G i0 w Rr K Mod Lo Up I2 Str Hs Hx Gs) as (vs & g & p & rest & Rt & Rear & Go).
   eexists. split;[|exact Go]. do 5 eexists. exact (conj eq_refl Rear). }
 destruct (lin3xm9_tail.finish_merge o m (Lres m) h t (L6K ka) _ _ N Ex2 ltac:(clear -P5 Pos;fold ka a i;lia) Cap At) as (os & dst & Run & End & Ser).
 exists (L6K ka),vs,g,p. exists rest,Rt,os,dst. split;[exact (progress_evstep_trans _ _ _ _ Run1 Run)|].
 split;[exact (lean_broad ka K)|]. split;[|exact (conj Ser End)].
 unfold lin3ya5_site.shortRear,dropsRearG,lin3xx5_walk.due in *. tauto.
Qed.
End lin3xw6c_cross.

Module lin3xx5_num.
(* The amount at the date itself gives both the odd part and the
   exponent. Neither the route nor the number of earlier turns enters. *)
Import lin3e92_inv lin3e83_law lin3e308_gate.
Local Open Scope Z_scope.
Local Notation N4 := (1021*256*1021).
Theorem drop_exact b k i d :
 let m:=amount k i d in
 (3<=k)%nat -> (1<=d)%nat -> (4*d+8<=i)%nat ->
 lin3e787_stop.stopAt k i d true lin3e787_stop.Shorter ->
 lin3xx5_lift.exactOK k b (lin3e701_range.deficit k (i+6) (2+S (S d))) (lin3e222_pair.produced k i d).
Proof.
 intros m K D Id Sp. pose proof (proj1 (lin3e787_stop.stop_opens _ _ _ _ _ Sp (or_introl eq_refl))) as Va.
 pose proof (lin3e92_inv.valOKh_exp k K _ _ Va) as LE.
 destruct (proj1 (lin3e787_stop.stop_price k i d true _ K Va) Sp) as (_ & Hi0 & Lo0). cbn [lin3e787_stop.halfAmount] in Hi0,Lo0. fold m in Hi0,Lo0.
 assert (Lo:11*2^pK k<=75*(N4*m)) by lia. assert (Hi:5*(N4*m)<2^pK k) by lia. clear Hi0 Lo0.
 set (h:=2*Z.of_nat i-4-4*Z.of_nat d). set (o:=1479*cqK k*1021^Z.of_nat d).
 assert (Hp:2^(2+2*h)=4*2^(2*h)) by (rewrite Z.pow_add_r by (unfold h;lia);reflexivity).
 assert (Hm:m=4*2^(2*h)*o).
 { unfold m,amount,Yq. rewrite p2_pow,<-Hp. replace (2+d-2)%nat with d by lia. replace (4*Z.of_nat i-6-8*Z.of_nat d) with (2+2*h) by (unfold h;ring). fold o. ring. }
 pose proof (lin3xx5_core.v_band k (Z.of_nat d) (2+2*h) K ltac:(lia) ltac:(unfold h;lia)
   ltac:(fold o;rewrite Hp,(Z.mul_comm o),<-Hm;clear -Lo Hi;lia)) as Sv.
 destruct (lin3e787_stop.stop_merge k i d true Sp) as (En & Short). change (lin3e787_stop.mergeIndex true i) with (i+6)%nat in En,Short.
 replace (lin3e787_stop.mergeAge true d) with (S (S d)) in En,Short by (unfold lin3e787_stop.mergeAge;lia).
 pose proof Sp as ((_ & M2 & _) & E4 & _).
 pose proof (lin3e308_test.four_valid _ _ _ Va (i+6)%nat (S (S d)) ltac:(lia)) as V.
 assert (E:expOK (i+6) (2+S (S d))) by (clear - V;red in V;unfold lin3e92_crossz.valOK,expOK in *;lia).
 pose proof (lin3xx5_rest.produced_form k i d ltac:(lia) LE) as PF. cbv zeta in PF. fold m in PF.
 pose proof (lin3xu9_site.merge_window k _ _ ltac:(lia) E En Short) as Bd. cbv zeta in Bd.
 split;[exact Bd|]. intro Low.
 assert (O0:0<o) by (assert (0<4*2^(2*h)) by (rewrite <-Hp;apply Z.pow_pos_nonneg;unfold h;lia);clear - Lo Hi Hm H;nia).
 exact (lin3xx5_core.edge_core k b _ _ m h o K PF (conj (proj1 Bd) Low) (lin3f14_gap.cycle_band k i d K M2 E4) Hm O0 ltac:(unfold h;lia) Hi Sv).
Qed.
End lin3xx5_num.

Module lin3yb2_high.
(* The head behind a slot whose price is above every strip: 16 a<75 Y. Up to 15 A=520 X the register falls there as a whole train, exactly as
   the register of a row does (lin3xx3_deep, lin3xx3_fall); above it the lean law pays. *)
Import lin3e83_law lin3e35_kap lin3e92_inv lin3e774_residue lin3e772_index lin3xu2_core lin3xu2_fall lin3b1_jump lin3b2_rle lin3e37_lean lin3r_rules.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation pK := lin3e83_law.pK.
Local Notation scale := lin3e774_residue.scale.
(* The price of a block above 512 X lies near no rung. With a = 2^pK and X = 16 a^4 the excess E = 15 c - 512 X is
   512 a^3 W + 1920 a^2 Y up to 40 a^2, where W = 75 Y - 16 a is a positive integer. A rung t has its edge at 128 a^4/16^t, that is
   512 a^3 h with h = a/(4*16^t). For h >= 1 the integers W and h differ or the second term decides; below, W >= 1 does. *)
Theorem deep_clear k i j : (3<=k)%nat -> expOK i j -> let a:=2^pK k in let P:=PK k in let f:=S (P0K k) in
 16*a<75*Yq k i j -> 15*Yq k i j<4*a ->
 512*scale P<15*chargeAt P (remT k i j) /\ lin3xx3_deep.clearRungs P f (remT k i j).
Proof.
 intros K E a P f Lo Hi.
 pose proof (lin3xx5_rest.deficit_form k i j K E) as HE. change (lin3e701_range.deficit k i j) with (lin3e772_index.chargeAt P (lin3e92_inv.remT k i j)) in HE.
 apply (f_equal (fun z=>z-512*scale P)) in HE. cbv beta in HE.
 set (E0:=15*lin3e772_index.chargeAt P (lin3e92_inv.remT k i j)-512*scale P) in *. set (Y:=Yq k i j) in *. fold a in HE,Lo,Hi.
 assert (X:scale P=16*(a*a*a*a)) by (unfold lin3e774_residue.scale;rewrite <-lin3e93_sweep.p4_eq;exact (lin3xe0_num.p4PK k K)).
 assert (F:scale f=4*(a*a)) by (unfold f;rewrite lin3e774_residue.scaleS;f_equal;unfold lin3e774_residue.scale;rewrite <-lin3e93_sweep.p4_eq;exact (lin3xe0_num.p4P0 k K)).
 pose proof (proj1 (lin3xe0_num.a_big k K)) as Ab. fold a in Ab. pose proof (lin3e134_tok.u_le k K) as U. fold a in U.
 rewrite X in HE.
 assert (A2:1048576*a<=a*a) by (clear - Ab;nia). assert (A3:1048576*(a*a)<=a*a*a) by (clear - Ab;nia).
 set (W:=75*Y-16*a).
 assert (AY:0<=a*Y /\ 15*(a*Y)<=4*(a*a)) by (clear - Lo Hi Ab;nia).
 assert (El:512*(a*a*a)*W+1920*(a*a)*Y-40*(a*a)<=E0<=512*(a*a*a)*W+1920*(a*a)*Y) by (unfold W,lin3xx5_rest.Bp in *;clear - HE U Lo Hi Ab A2 AY;lia).
 assert (Y1:400*(a*a*a)<=1920*(a*a)*Y) by (clear - Lo Ab;nia).
 assert (W1:1<=W) by (unfold W;lia).
 assert (Z0:512*(a*a*a)*1<=512*(a*a*a)*W) by (clear - W1 A3 A2 Ab;apply Z.mul_le_mono_nonneg_l;lia).
 split;[clear - Z0 El Y1 A2 A3 Ab;unfold E0 in El;lia|]. intros t T. fold E0.
 rewrite lin3e774_residue.scale_add,F. pose proof (lin3e774_residue.scale_pos t) as Q. set (q:=scale t) in *.
 assert (Xt:q*scale (P-t)=16*(a*a*a*a)) by (rewrite <-X;unfold q;rewrite <-lin3e774_residue.scale_add;f_equal;lia).
 set (e:=scale (P-t)) in *.
 assert (Pw:(exists h,1<=h /\ a=4*(q*q)*h) \/ a<=2*(q*q)).
 { assert (Eq:q*q=2^(4*Z.of_nat t)) by (unfold q,lin3e774_residue.scale;rewrite lin3e134_tok.pow4_2,<-Z.pow_add_r by lia;f_equal;ring).
   rewrite Eq. destruct (Z_le_gt_dec (4*Z.of_nat t+2) (pK k)) as [G|G].
   - left. exists (2^(pK k-(4*Z.of_nat t+2))). split;[change 1 with (2^0);apply Z.pow_le_mono_r;lia|].
     change 4 with (2^2) at 1. rewrite <-!Z.pow_add_r by lia. unfold a. f_equal. ring.
   - right. replace (2*2^(4*Z.of_nat t)) with (2^(1+4*Z.of_nat t)) by (rewrite Z.pow_add_r by lia;reflexivity). apply Z.pow_le_mono_r;lia. }
 assert (Qe:q*E0>=q*(512*(a*a*a)*W+1920*(a*a)*Y-40*(a*a))) by (clear - El Q;nia).
 intros [B1 B2]. destruct Pw as [(h & H1 & Ah)|Ah].
 - assert (Eh:8*e=q*(512*(a*a*a)*h)) by (apply (Z.mul_cancel_l _ _ q ltac:(lia));replace (q*(8*e)) with (8*(q*e)) by ring;rewrite Xt;rewrite Ah at 4;ring).
   destruct (Z_le_gt_dec h W) as [G|G].
   + assert (Z1:512*(a*a*a)*h<=512*(a*a*a)*W) by (clear - G A3 A2 Ab;apply Z.mul_le_mono_nonneg_l;lia).
     assert (Z2:q*(512*(a*a*a)*h+400*(a*a*a)-40*(a*a))<=q*(512*(a*a*a)*W+1920*(a*a)*Y-40*(a*a))) by (clear - Q Z1 Y1;apply Z.mul_le_mono_nonneg_l;lia).
     assert (Z3:1*(400*(a*a*a)-40*(a*a))<=q*(400*(a*a*a)-40*(a*a))) by (clear - Q A3 A2 Ab;apply Z.mul_le_mono_nonneg_r;lia).
     clear - B2 Eh Z2 Z3 Qe A3 A2 Ab. lia.
   + assert (Yl:300*Y<=65*a) by (assert (1*h<=(q*q)*h) by (apply Z.mul_le_mono_nonneg_r;clear - H1 Q;nia);assert (4*h<=a) by (clear - Ah H;lia);unfold W in G;clear - G H0;lia).
     assert (Y2:1920*(a*a)*Y<=416*(a*a*a)) by (clear - Yl Ab;nia).
     assert (Z1:E0<=512*(a*a*a)*h-96*(a*a*a)) by (assert (512*(a*a*a)*W<=512*(a*a*a)*(h-1)) by (clear - G A3 A2 Ab;apply Z.mul_le_mono_nonneg_l;lia);clear - H Y2 El;lia).
     assert (Z2:q*E0<=q*(512*(a*a*a)*h-96*(a*a*a))) by (clear - Q Z1;apply Z.mul_le_mono_nonneg_l;lia).
     assert (Z3:q*(640*(a*a))<=q*(96*(a*a*a))) by (clear - Q A3;apply Z.mul_le_mono_nonneg_l;lia).
     clear - B1 Eh Z2 Z3. lia.
 - assert (Eh:8*e<=q*(256*(a*a*a))) by (clear - Ah Xt Q Ab A3;nia).
   assert (Z2:q*(912*(a*a*a)-40*(a*a))<=q*(512*(a*a*a)*W+1920*(a*a)*Y-40*(a*a))) by (clear - Q Z0 Y1;apply Z.mul_le_mono_nonneg_l;lia).
   assert (Z3:1*(656*(a*a*a)-40*(a*a))<=q*(656*(a*a*a)-40*(a*a))) by (clear - Q A3 A2 Ab;apply Z.mul_le_mono_nonneg_r;lia).
   clear - B2 Eh Z2 Z3 Qe A3 A2 Ab. lia.
Qed.
(* The trail a fallen register leaves behind the gap: markers, a train, a payment, a second train of p markers with the slot's word w. *)
Local Notation broad := lin3e707_token.broad.
Local Notation rN := lin3e105_skel.rN.
Definition fellTail k w R Rt := exists gs J p r0,
 Forall (broad k) gs /\ (forall c,lin3e714_step.endRes c (L6K k::gs)=2%nat) /\ gs<>[] /\ (J<=PK k /\ P0K k<p<=PK k /\ length gs+J+p=2*PK k+1)%nat /\
 (broad k r0 /\ rN r0=2%nat) /\ Rt=lin3e20_zone.trailRuns gs (lin3e20_zone.runsA J (Some r0) (lin3e20_zone.runsA p (Some (N.of_nat w)) R)).
Lemma deep_floor k : (3<=k)%nat -> lin3xx3_fit.floorOK (PK k) (S (P0K k)).
Proof.
 intro K. pose proof (proj1 (lin3e38_sz.regP k K)) as Big. assert (P2:(PK k/2=S (P0K k))%nat) by (unfold PK;rewrite <-(Nat.div_mul (S (P0K k)) 2) by lia;f_equal;lia).
 pose proof (lin3xw8b_num.F_half (PK k) ltac:(lia)) as F. pose proof (proj1 (lin3xw8b_num.low_F (PK k) 0 ltac:(lia))) as F0. rewrite P2 in F.
 unfold lin3xx3_fit.floorOK. rewrite P2. unfold PK in *. lia.
Qed.
Theorem high_fall k x s n G w R : let P:=PK k in
 (3<=k)%nat -> lin3e35_wok.atRoot k x -> lin3xx3_deep.clearRungs P (S (P0K k)) x -> 512*scale P<15*chargeAt P x<=520*scale P ->
 (s<=2*LpN (S P))%N -> Z.of_N G-Z.of_N (lin3e9_unit.bOf (S P) s)=x ->
 exists Rt,fellTail k w R Rt /\
 forall l0,lin3e20_asc.Arr l0 [] P s n G (lin3e9_inv.trailR [L6K k] (lin3d25_train.train lin3d28_dd.Long P w (den R 0inf))) -[tm]->+
  lin3e13_turn.ready (lin3r_round.ls l0 (lin3e9_inv.btoks [6+3*s+n]%N)) ([S0]^^(N.to_nat (L6K k)) *> den Rt 0inf).
Proof.
 intros P K Mod Clear [Hi Up] Hs Hx. set (f:=S (P0K k)).
 pose proof (lin3e38_sz.regP k K) as Rg. fold P in Rg. pose proof (lin3xu9_lift.drops_h k K) as [H2 H4]. fold P in H4.
 pose proof (lin3e38_sz.A_big P Rg) as AB. pose proof (proj1 Rg) as Big. fold (scale P) in AB.
 assert (PX:64*Z.of_nat P<=scale P+192).
 { pose proof (Z.pow_gt_lin_r 4 (Z.of_nat (P-3)) ltac:(lia) ltac:(lia)) as L. fold (scale (P-3)) in L.
   replace (scale P) with (scale (P-3)*64) by (change 64 with (scale 3);rewrite <-scale_add;f_equal;lia). lia. }
 assert (Pe:P=(2*P0K k+2)%nat) by reflexivity.
 pose proof (lin3v04_base.base_apart k x K Mod) as Ap. fold P in Ap.
 destruct (lin3xu9_high.high_turn k x s n G K Mod ltac:(fold P;lia) ltac:(fold P;lia) Hs Hx) as (a & b & G' & Slot & Turn). fold P in Slot,Turn.
 pose proof (lin3xx3_deep.deep_numbers P f (lin3e35_wok.hK k) x (deep_floor k K) Clear Rg Ap ltac:(unfold f;lia) (ex_intro _ a (ex_intro _ b (ex_intro _ G' Slot))) Hi
   ltac:(unfold chargeAt in Up;lia)) as Nm.
 destruct (lin3xx3_fall.fall_shape P f x ltac:(unfold f;lia) ltac:(unfold f;lia) Nm) as (gs & J & p & r0 & Fit & Le & Jb & Pb & Sum & (Rf & Rr) & Sh).
 pose proof (lin3xx3_deep.all_fell P f x Nm) as Fell. specialize (Sh (N.of_nat w) R).
 pose proof (lin3xu9_cast.visitHG P (lin3e35_wok.hK k) x a b G' (P-f-1) H2 ltac:(unfold f;lia) Ap Slot (lin3xu9_cast.beyond_strip P (S (P-f-1)) x ltac:(unfold f;lia) Hi)) as V.
 unfold lin3xu2_row.leanBack in Sh. destruct (cascadeH P (P-f-1) x) as [ws [[[q u] T] v]].
 destruct V as [((_ & All & V6 & Hn & Q & N0 & _) & _ & _ & Run) _].
 assert (Wide:forall g,lin3xx3_fall.paidMarker P f g -> broad k g).
 { intros g (A & C). pose proof (lin3e216_room.compare_p4 (P0K k) f ltac:(unfold f;lia)). unfold lin3e707_token.broad. fold P. lia. }
 set (Rt:=lin3e20_zone.runsA J (Some r0) (lin3e20_zone.runsA p (Some (N.of_nat w)) R)) in *.
 exists (lin3e20_zone.trailRuns gs Rt). split.
 { exists gs,J,p,r0. split;[inversion Fit;subst;eapply Forall_impl;[exact Wide|assumption]|]. split;[exact Le|].
   split;[intros ->;cbn [length] in Sum;lia|]. split;[fold P;unfold f in Pb;lia|]. split;[exact (conj (Wide _ Rf) Rr)|reflexivity]. }
 assert (Side:(Z.to_N v::leftOf ws)++[N.of_nat (6*lin3k_phi.Lp P+2)]=rev (List.map Z.to_N (sixLabel P::ws++[v]))).
 { cbn [List.map rev]. rewrite map_app,rev_app_distr. unfold leftOf,sixLabel. rewrite lin3b1_jump.LpN_eq. cbn [List.map rev app]. do 3 f_equal. lia. }
 assert (Low:lin3e20_asc.ge2 (leftOf ws)).
 { apply Forall_rev,Forall_map. eapply Forall_impl;[|exact (Forall_inv_tail All)]. intros z Z6. cbv beta in Z6. lia. }
 assert (Good:lin3e20_asc.ge2 ((Z.to_N v::leftOf ws)++[N.of_nat (6*lin3k_phi.Lp P+2)])).
 { apply Forall_app. split;[constructor;[lia|exact Low]|constructor;[lia|constructor]]. }
 apply (Turn _ (N.of_nat (6*lin3k_phi.Lp q+2)) (placeTape q u T (N.of_nat w) R) _ _ Good ltac:(lia)).
 - assert (Open:forall g l r,Streams.Str_nth_tl 6 (lin3e9_inv.trailR (g::l) r)=[S0]^^(N.to_nat g) *> lin3e9_inv.trailR l r) by reflexivity.
   apply (f_equal (fun r=>Streams.Str_nth_tl 6 (den r 0inf))) in Sh. unfold lin3xu2_row.dropped in Sh.
   rewrite !lin3e20_zone.trailRuns_den in Sh. cbn [app List.map] in Sh. rewrite !Open,lin3e20_zone.trailR_app,lin3e20_zone.trailR_one in Sh.
   rewrite Side,lin3xu9_price.gaps_many,lin3e20_zone.trailRuns_den.
   replace (N.of_nat (6*lin3k_phi.Lp q+2)-2)%N with (Z.to_N (Z.of_nat (6*lin3k_phi.Lp q+2)-2)) by lia. exact Sh.
 - intro l. eapply evstep_progress_trans;[apply Run|].
   pose proof (place_end P q u T v l _ (N.of_nat w) R ltac:(lia) N0 Fell V6 Low) as Go. rewrite Nat2N.id in Go. exact Go.
Qed.
(* Above 520 X the gap holds the whole landing, and what is left of it is broad. *)
Lemma lean_room k i j : (3<=k)%nat -> expOK i j -> 520*scale (PK k)+15*scale (S (P0K k))+50<=15*chargeAt (PK k) (remT k i j) ->
 4*((tokJ k i j-14)/3)+12+lin3e93_sweep.p4 (P0K k)<=Z.of_N (L6K k).
Proof.
 intros K E H. pose proof (tok_div3 k ltac:(lia) i j E) as D. pose proof (lin3e108_end.KR_UKg (PK k) ltac:(unfold PK;lia)) as Kr.
 pose proof (lin3e108_end.UKg_gen (PK k) ltac:(unfold PK;lia)) as U. rewrite (lin3e35_kap.kap_K k K) in U.
 pose proof (lin3e17_law.LpN_Z (PK k)) as L. fold (scale (S (PK k))) in L. rewrite scaleS in L,H.
 rewrite lin3e93_sweep.p4_eq. fold (scale (P0K k)). pose proof (scale_pos (P0K k)).
 replace (tokJ k i j-14) with ((lin3e108_end.UKg (PK k)-remT k i j)*3) by lia. rewrite Z.div_mul by lia.
 change (Z.of_N (L6K k)) with (Z.of_N (6*LpN (PK k))). unfold chargeAt in H. lia.
Qed.
(* The register reads the trail of a fallen register as the head of its next word. *)
Lemma train_head k N t u os gs J p r0 extra : lin3f11_walk.seriesL k N t u os ->
 Forall (broad k) gs -> (forall c,lin3e714_step.endRes c (L6K k::gs)=2%nat) -> gs<>[] -> (J<=PK k)%nat ->
 (length gs+J+p=2*PK k+1)%nat -> (extra+p=PK k)%nat ->
 lin3xt6_core.headed k r0 N t u extra (fun R=>lin3e108_l1s.runsL k os (lin3e20_zone.trailRuns gs (lin3e20_zone.runsA J (Some r0) R))).
Proof.
 intros L Fit End Ne J1 Sum Ex. exists os,(gs++lin3e17_val.dtsN J),(fun R=>lin3e20_zone.trailRuns gs (lin3e20_zone.runsA J (Some r0) R)).
 split;[exact L|]. split;[|split;[reflexivity|]].
 - destruct (exists_last Ne) as (gs' & g & ->). apply Forall_app in Fit. destruct Fit as (F1 & F2).
   specialize (End 0%nat). rewrite app_comm_cons,lin3e714_step.endRes_snoc in End. rewrite length_app in Sum. cbn [length] in Sum.
   exists gs',g,J. split;[reflexivity|]. split;[lia|]. split;[exact J1|]. split;[exact F1|]. split;[exact (Forall_inv F2)|exact End].
 - intro R. rewrite lin3e20_zone.trailRuns_den,lin3e20_zone.denA_some,lin3e331_unit.markers,List.map_app,lin3d31_child.trainR_app,lin3e17_val.dts_dtsN. reflexivity.
Qed.
Lemma no_edge k y : 16*2^pK k<>75*y.
Proof.
 intro E. destruct (lin3e105_model.pow4_3 (pK k) ltac:(unfold pK;lia)) as (z & F).
 change 4 with (2*2) in F. rewrite Z.pow_mul_l in F.
 apply (f_equal (fun t:Z=>t*t)) in E. cbv beta in E. lia.
Qed.
End lin3yb2_high.

Module lin3yb2_site.
(* A slot and the head behind it. *)
Import lin3e221_place lin3r_rules lin3e35_kap lin3e92_inv lin3e92_crossz lin3e83_law lin3e137_cnt lin3e368_origin lin3e134_tok lin3e37_lean
 lin3h05_origin lin3h94_tail lin3e787_stop lin3e227_relay lin3e223_place lin3e222_pair lin3e223_cycle lin3e787_after lin3h94_placed lin3e20_zone.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation run := lin3b2_rle.run.
(* A head that is not full stands behind a token above the cap. *)
Lemma next_cap k i t : 3<=k -> 2<=t -> expOK i (2+t) -> (15*Yq k i (2+t)<4*2^pK k)%Z -> (capK k<=tokJ k i (t+1))%Z.
Proof.
 intros K T E Lean. apply (proj2 (cross_Y k K i (t+1) ltac:(unfold expZ,expOK in *;lia))).
 pose proof (Yq_j1 k K i (t+1) ltac:(lia) ltac:(unfold expZ,expOK in *;lia)) as J.
 replace (S (t+1)) with (2+t) in J by lia. pose proof (Z.pow_nonneg 2 (pK k) ltac:(lia)). lia.
Qed.
(* Up to 16 a=75 Y the slot becomes one head. The gap pays for a landing, in full or in part (lin3h94_pass.trail_pass), or the register
   falls behind it as a whole train (lin3yb2_high.high_fall). The register reads all of them in the same way: `extra` markers of the first
   train stand in front of a gap gl, and p markers with the word of the slot behind it. *)
Theorem slot_head o m h t w (Rp:list run) c :
 let k:=S m+2 in let i:=firstIndex o h-2 in let Y:=Yq k (i+2) (2+t) in
 2<=t -> 4<=firstIndex o h -> 2*S h+4<=cntA m o -> valOKh k i (t+1) -> valOKh k (i+2) (2+t) -> (capK k<=tokJ k i (t+1))%Z ->
 (16*2^pK k<=75*Y)%Z -> placed_slot m o h t w (lin3e96_ind.Lres m) (lin3b2_rle.den Rp 0inf) c ->
 exists closed gl extra p tail os dst,
  lin3xs8_wcore.firstWord k gl t (tailSeedO o m+1) (turnsLeftO o m h) extra (fun R=>lin3e108_l1s.runsL k os (tail R)) closed /\
  extra+p=PK k /\ P0K k<p /\ lin3e707_token.broad k gl /\ lin3e105_skel.rN gl=2 /\
  c -[tm]->* dst /\ tailAt o m (lin3e96_ind.Lres m) os (tail (runsA p (Some (N.of_nat w)) Rp)) dst.
Proof.
 intros k i Y T2 I N V1 V2 C Low Sl. assert (K:3<=k) by (unfold k;lia).
 assert (E2:expOK (i+2) (2+t)) by exact (valOKh_exp k K _ _ V2).
 assert (Ex:expOK i (2+t)) by (clear -V2;unfold lin3e92_crossz.valOK,lin3e35_wok.hK,expOK in *;destruct (Nat.odd k);lia).
 pose proof (Z.pow_pos_nonneg 2 (pK k) ltac:(lia) ltac:(unfold pK;lia)) as Pos.
 pose proof (lin3e105_model.Yq_shift k i (2+t) Ex) as Yi. fold Y in Yi.
 assert (Price:(2^pK k<=1280*Yq k i (2+t))%Z) by lia.
 assert (Pass:(4*2^pK k<=3840*Yq k i (2+t))%Z \/ exactRoom k i t (L6K k) /\ (lin3e93_sweep.p4 (P0K k)<=Z.of_N (leanGap k i t (L6K k)))%Z ->
  exists closed gl os dst,lin3xs8_wcore.firstWord k gl t (tailSeedO o m+1) (turnsLeftO o m h) 0 (lin3e108_l1s.runsL k os) closed /\
   lin3e707_token.broad k gl /\ lin3e105_skel.rN gl=2 /\ c -[tm]->* dst /\ tailAt o m (lin3e96_ind.Lres m) os (runsA (PK k) (Some (N.of_nat w)) Rp) dst).
 { intro Room. pose proof (placed_trailO o m h t w (lin3e96_ind.Lres m) Rp c ltac:(lia) V1 Sl) as Start.
   destruct (lin3h94_pass.trail_pass o m _ h t (L6K k) _ c ltac:(lia) Ex Price C Room Start) as (lean & os & dst & Run & At & Gap & _). fold k i in Gap.
   destruct (lin3e707_token.last_gap k K) as (Gl & Gl2). destruct lean.
   - destruct Gap as (Ser & T14 & Lw). destruct (lin3xm9_core.lean_rest k i t (L6K k) K Lw T14) as (Le & Gr).
     exists true,(leanGap k i t (L6K k)),os,dst. split;[exact (lin3xt6_core.lean_head _ _ _ _ _ _ Ser)|].
     split;[unfold lin3e707_token.broad in *;lia|]. split;[congruence|exact (conj Run At)].
   - exists false,(L6K k),os,dst. split;[exact (conj eq_refl (ex_intro _ os (conj Gap eq_refl)))|]. exact (conj Gl (conj Gl2 (conj Run At))). }
 assert (Whole:(exists closed gl os dst,lin3xs8_wcore.firstWord k gl t (tailSeedO o m+1) (turnsLeftO o m h) 0 (lin3e108_l1s.runsL k os) closed /\
   lin3e707_token.broad k gl /\ lin3e105_skel.rN gl=2 /\ c -[tm]->* dst /\ tailAt o m (lin3e96_ind.Lres m) os (runsA (PK k) (Some (N.of_nat w)) Rp) dst) \/
  (15*Y<4*2^pK k)%Z /\ (512*lin3e774_residue.scale (PK k)<15*lin3e772_index.chargeAt (PK k) (remT k (i+2) (2+t))<=520*lin3e774_residue.scale (PK k))%Z /\
   lin3xx3_deep.clearRungs (PK k) (S (P0K k)) (remT k (i+2) (2+t))).
 { destruct (Z_le_gt_dec (4*2^pK k) (15*Y)) as [Full|Lean];[left;apply Pass;left;lia|].
   pose proof (lin3yb2_high.no_edge k Y) as Ne.
   destruct (lin3yb2_high.deep_clear k (i+2) (2+t) K E2 ltac:(fold Y;lia) ltac:(fold Y;lia)) as (Hi & Clear).
   destruct (Z_le_gt_dec (15*lin3e772_index.chargeAt (PK k) (remT k (i+2) (2+t))) (520*lin3e774_residue.scale (PK k))) as [Up|Up];[right;split;[lia|exact (conj (conj Hi Up) Clear)]|].
   left. apply Pass. right.
   pose proof (Clear 0 ltac:(unfold PK;lia)) as Edge. rewrite Nat.sub_0_r,Nat.add_0_r in Edge. change (lin3e774_residue.scale 0) with 1%Z in Edge.
   pose proof (lin3e774_residue.scale_pos (S (P0K k))) as F0.
   pose proof (lin3yb2_high.lean_room k (i+2) (2+t) K E2 ltac:(lia)) as Room. rewrite (Nat.add_comm 2 t) in Room.
   pose proof (proj2 (lin3e707_token.large_scale k K)) as P4. unfold exactRoom,leanGap. lia. }
 destruct Whole as [(closed & gl & os & dst & First & Gl & Gl2 & Run & At)|(Lean & Range & Clear)].
 { exists closed,gl,0,(PK k). exists (fun R:list run=>R),os,dst. split;[exact First|]. split;[reflexivity|]. split;[unfold PK;lia|]. exact (conj Gl (conj Gl2 (conj Run At))). }
 pose proof (next_cap k (i+2) t K T2 E2 Lean) as Cap.
 set (a:=firstIndex o h) in *. assert (Ea:firstIndex o (S h)=a+2) by (unfold a,firstIndex;lia).
 assert (Ei:a+2-2=i+2) by (unfold i;lia).
 destruct (lin3xw6c_cross.cross_high o m h t w Rp (lin3yb2_high.fellTail k w Rp) c T2 N V1 ltac:(rewrite Ea,Ei;exact Cap)) as (Rt & c1 & Fell & Run1 & At1);[|exact Sl|].
 { rewrite Ea,Ei. intros s n G Hs Hx. exact (lin3yb2_high.high_fall k _ s n G w Rp K (remT_resH k K (i+2) (2+t) V2) Clear Range Hs Hx). }
 rewrite Ea in At1. fold k in At1.
 destruct Fell as (gs & J & p & r0 & Fit & End & Ne & (J1 & (P1 & P2) & Sum) & (Br & R2) & ->).
 destruct (lin3h94_pass.tail_turns o m h ltac:(fold a;lia) ltac:(lia)) as (v & U & (B1 & Bs) & Al & Stop & _).
 destruct (lin3h94_pass.tail_turns o m (S h) ltac:(rewrite Ea;lia) N) as (v' & _ & _ & _ & Stop' & Fit' & Rest).
 fold k a i in Bs,Al,Stop. rewrite Ea in Stop',Fit',Rest. fold k in Fit',Rest. assert (Ev:v=S v') by lia. rewrite <-Ev in Fit',Rest,Stop'. clear Ev Stop.
 set (b:=tailSeedO o m) in *. set (y:=tailOffsetO o m) in *.
 pose proof (lin3h94_pass.count_before k b y K B1 Bs v i t Al Ex Price) as M. set (d:=lin3e478_gen.final_count (cqK k) (lin3e478_seed.start_at k y) b v) in *.
 pose proof (lin3h94_pass.counts_cross k b y K B1 Bs v i Al ltac:(fold d;unfold expOK in *;lia)) as (Under & Over). fold d in Under,Over.
 assert (Et:t=d+1).
 { enough (~d+2<=t) by lia. intro Q. pose proof (lin3e89_tokj.tokJ_anti k (i+2) (d+3) (t+1) ltac:(lia) ltac:(lia) ltac:(unfold expOK in *;lia)). lia. }
 rewrite Rest,Et in At1.
 destruct (lin3h94_pass.trail_rest k b t y K B1 Bs _ _ [] v (a+2) 1 [] c1 ltac:(lia) ltac:(lia) Fit' ltac:(fold d;unfold expOK in *;lia)
   ltac:(rewrite Ei;exact Over) ltac:(fold d;rewrite <-Et;exact (lin3f11_walk.baseL k t ltac:(lia))) At1) as (os & dst & Run2 & Ser & At).
 rewrite app_nil_r,Stop' in At. rewrite U.
 exists true,r0,(PK k-p),p. exists (fun R=>lin3e20_zone.trailRuns gs (runsA J (Some r0) R)),os,dst.
 split;[exact (lin3yb2_high.train_head k t _ _ os gs J p r0 (PK k-p) Ser Fit End Ne J1 Sum ltac:(lia))|].
 split;[lia|]. split;[exact P1|]. split;[exact Br|]. split;[exact R2|]. split;[exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ Run1) Run2)|exact At].
Qed.
(* Either half refuses its second crossing on the same trail. The slot is
   one or three pairs after the origin of the turn. Only the second half
   carries the older word behind the closing gap. *)
Import lin3e308_gate.
Definition cpBase o q := nextEight (indexO o q+8).
Definition cpDate o q := twoExtra (S (S (countO o q))).
Definition cpHead o q b := pairsO o q+pairSkip b.
Definition cpAmount o q b k := amount k (mergeIndex b (cpBase o q)) (mergeAge b (cpDate o q)).
Definition cpNoDrop k y := (16*2^pK k<=?75*y)%Z.
Definition cpBack (b:bool) k cr R := if b then lin3e20_zone.runsB (lin3e35_kap.PK k) (Some (N.of_nat cr)) R else R.
Definition cpPaid (b:bool) k cr : Prop := if b then
 lin3f15_child.rearPrice k cr /\ lin3e105_skel.rN (N.of_nat cr-lin3e51_wakef.bneed (2*PK k+3))=3 else True.
Definition cpSite o m q b x R c :=
 lin3v20_arrive.afterShift o m q R (cpBase o q) (cpDate o q) b x c.
(* What a half reads: the word in front of its contact, and in the second
   half the older word behind it. *)
Lemma cp_tape o m q b x R c : let k:=S m+2 in let j:=cpBase o q in let d:=cpDate o q in
 3<=k -> stopAt k j d b x -> x<>Opening -> cpSite o m q b x R c ->
 exists cr w,cpPaid b k cr /\ (if b then w=produced k j d else lin3xu9_lift.gapSize k w) /\
 halfTape m o (if b then S (S (pairsO o q)) else pairsO o q) (if b then S d else d) w (lin3e96_ind.Lres m)
  (lin3b2_rle.den (cpBack b k cr R) 0inf) x c.
Proof.
 intros k j d K Test Ne (A & s & y & C & Bound & After).
 assert (Ej:firstIndex o (pairsO o q)=j).
 { unfold j,cpBase,nextEight,indexO,pairsO,firstIndex. destruct o;cbn [origin];lia. }
 unfold afterFirst in After. cbv zeta in After. rewrite Ej in After.
 set (w:=lowerGap k j d (bigToken s y)) in *.
 destruct b.
 - exists (cycleRear k j d w),(produced k j d).
   split;[exact (lin3f16_price.rear_price_at k _ _ j d s y ltac:(lia) A C (proj1 (proj1 Test)) (proj1 (proj2 (proj1 Test))))|].
   split;[reflexivity|]. unfold cpBack. rewrite lin3f01_enter.older_runs. destruct x;[contradiction (Ne eq_refl)|exact After|exact After].
 - exists 0,w. split;[exact I|].
   split;[exact (lin3xu9_site.gap_two k _ _ j d s y ltac:(lia) (stop_opens _ _ _ _ _ Test (or_intror Ne)) C A)|exact After].
Qed.
End lin3yb2_site.

Module lin3yb2_route.
(* Common exit of the full, lean and fallen heads. The turns that a
   crossing skips, and its later date, are given back in the width. *)
Import lin3b2_rle lin3e108_l1s lin3e35_kap lin3e93_sweep lin3e709_walk lin3e707_token lin3e223_place lin3e20_zone lin3xs8_wcore lin3xt6_core
 lin3xt6_route lin3h94_tail lin3yb2_site lin3e787_stop.
Local Open Scope nat_scope.
(* In either kind of crossing the direct and rung prices use exactly
   the same approach. The second word is already determined by four. *)
Theorem frozen_land {c} o m (RT:Route c o m) os u t d v vs g p rest (four:bool) cr R Rr :
 let k:=S m+2 in t=mergeAge four d ->
 lin3f11_walk.seriesW k v t (tailSeedO o m+1) u os ->
 4<=u<=P0K k -> 1<=t<=P0K k -> broad k v ->
 lin3ya5_site.shortRear k four (lastSide (rt_f RT) u) vs g p rest R (cpBack four k cr Rr) -> cpPaid four k cr ->
 lands c o m os (trailRuns (vs++[g]) R) (leavesAt c m (exitW RT (u+(if four then 4 else 2)) d)) Rr.
Proof.
 intros k Td Ser U T Bv (Pj & Pl & Bvs & Bg & Rg & HR & Price) Pay.
 assert (K:3<=k) by (unfold k;lia).
 assert (Rear:four=true -> cpPaid true k cr) by (destruct four;[intros _;exact Pay|discriminate]).
 pose proof (head_bit c) as X1. pose proof entry_fit as R0. pose proof (rt_size RT) as Sz. pose proof (seed_small o m) as Tag. fold k in Sz.
 apply (route_read RT). fold k. intros d0 D0.
 destruct (lin3xx5_walk.short_walk lin3xs6_rel.entry k (lin3f80_f55_rows.head c) (rt_f RT) (rt_w RT) _ u t v vs p _ g rest four cr d0
   Pj Pl X1 R0 K Ser U T ltac:(lia) Sz Bv Bvs Bg Rg Price Rear D0) as (obj & len & e & Step & M & Eq).
 exists obj,len,e. split;[exact Step|]. split;[exact (Eq R Rr HR)|].
 pose proof (exit_width RT u (if four then 4 else 2) d) as Wx. fold k in Wx. unfold mergeAge in Td.
 exists (if four then lin3f27_link.FV else lin3f27_link.F1). eexists. refine (conj _ (ex_intro _ 3 (conj (fun _=>eq_refl) M))).
 destruct four,(lastSide (rt_f RT) u);lia.
Qed.
(* Behind the first train the register stands on FE or FV. An older word
   gives the two turns of the longer crossing back. *)
Lemma finish_crossing {c} o m (RT:Route c o m) u t d (four e:bool) cr R d0 tape :
 let k:=S m+2 in t=mergeAge four d ->
 4<=u<=P0K k -> t<=P0K k -> cpPaid four k cr ->
 lin3f79_base.reads_to d0 tape (den (cpBack four k cr R) 0inf)
   (frontAt (lin3f80_f55_rows.head c) (lin3xs6_rel.entry+1) (p4 (upperP k)) (past e) (rt_w RT+u*(PK k+3)+t-(tailSeedO o m+1)+PK k+2) 3) ->
 lin3f79_base.reads_to d0 tape (den R 0inf) (leavesAt c m (exitW RT (u+(if four then 3 else 1)) d)).
Proof.
 intros k Td U T Pay (obj & len & s & Step & -> & M). pose proof (head_bit c) as X.
 pose proof (seed_small o m) as Tag. pose proof (rt_size RT) as Sz. fold k in Sz.
 pose proof (exit_width RT u (if four then 3 else 1) d) as Wx. fold k in Wx. unfold mergeAge in Td.
 set (w:=rt_w RT+u*(PK k+3)+t-(tailSeedO o m+1)+PK k+2) in *. assert (W:w+tailSeedO o m=rt_w RT+u*(PK k+3)+t+PK k+1) by (unfold w;lia). clearbody w.
 destruct four.
 - destruct Pay as ((Bc & Pr) & RN). assert (K:3<=k) by (unfold k;lia).
   destruct (lin3h96_series.scales k u K U) as ((Big & _ ) & PKe & UPe & Mu & Mu4 & Sq & Mv & Cl).
   destruct (lin3xs8_wcore.older_front (lin3xs6_rel.entry+1) k (lin3f80_f55_rows.head c) w (past e) 3 s (N.of_nat cr) X ltac:(pose proof entry_fit;lia) K
     ltac:(lia) Bc Pr (or_introl eq_refl) M) as (d' & E & Out).
   cbn [cpBack]. rewrite lin3h97_link.frozen_view. refine (lin3f79_base.reads_then _ _ _ _ _ _ _ Step _). do 3 eexists. split;[exact E|]. split;[reflexivity|].
   exists lin3f27_link.F1,(w+(2*PK k+6)). split;[lia|]. exists 3. split;[discriminate|]. rewrite RN in Out. destruct e;exact Out.
 - exists obj,len,s. split;[exact Step|]. split;[reflexivity|].
   exists (past e). eexists. refine (conj _ (ex_intro _ 3 (conj (fun _=>eq_refl) M))). lia.
Qed.
Lemma gap_rear k w : 3<=k -> lin3xv3_num.gapSizeR k w -> (p4 (P0K k)<=Z.of_nat w<=64*p4 (upperP k))%Z /\ lin3e105_skel.rN (N.of_nat w)=3.
Proof.
 intros K ((Wlo & Whi) & Wm). destruct (large_scale k K) as (_ & B1 & B2).
 assert (AA:(p4 (PK k)<=p4 (PK k)*p4 (PK k))%Z) by (apply Z.le_mul_diag_r;clear - B1 B2;lia).
 split;[clear - AA B1 B2 Wlo Whi;lia|].
 unfold lin3e105_skel.rN. assert (X:Z.of_N (N.of_nat w mod 4)=3%Z) by (rewrite N2Z.inj_mod,nat_N_Z;exact Wm). clear -X. lia.
Qed.

(* A refused second crossing, however low the register lands: the slot is a
   train of PK markers, of which the first word of the trail has taken extra. *)
Theorem crossing_land {c} o m (RT:Route c o m) os u t d gl extra p tail closed w Rr (four:bool) cr :
 let k:=S m+2 in t=mergeAge four d -> firstWord k gl t (tailSeedO o m+1) u extra (fun R=>runsL k os (tail R)) closed ->
 extra+p=PK k -> P0K k<p -> broad k gl -> lin3e105_skel.rN gl=2 ->
 4<=u<=P0K k -> t<=P0K k -> lin3xv3_num.gapSizeR k w -> cpPaid four k cr ->
 lands c o m os (tail (runsA p (Some (N.of_nat w)) (cpBack four k cr Rr))) (leavesAt c m (exitW RT (u+(if four then 3 else 1)) d)) Rr.
Proof.
 intros k Td First Sum P Gl Gl2 U T Gs Paid. assert (K:3<=k) by (unfold k;lia).
 destruct (gap_rear k w K Gs) as (Wb & Wr).
 pose proof (seed_small o m) as Tag. pose proof (rt_size RT) as Sz. fold k in Sz.
 apply (route_read RT). fold k. intros d0 D0.
 destruct (lin3xu6_core.two_trains lin3xs6_rel.entry k (lin3f80_f55_rows.head c) (rt_f RT) (rt_w RT) (tailSeedO o m+1) u t gl extra p _ closed (N.of_nat w) d0
   (head_bit c) entry_fit K First Sum P U T ltac:(clear -Tag;lia) Sz Gl Gl2 ltac:(rewrite nat_N_Z;exact Wb) D0)
   as (b & obj & len & s & Step & M & Eq).
 apply (finish_crossing o m RT u t d four b cr Rr d0 _ Td U T Paid).
 rewrite Wr in M. exists obj,len,s. exact (conj Step (conj (Eq _) M)).
Qed.
End lin3yb2_route.

Module lin3yb3_site.
(* The number of turns left at the fourth pair is a common origin for
   every exit. A shorter crossing saves two pairs and leaves two extra
   turns. *)
Import Individual62 lin3e35_kap lin3e83_law lin3e137_cnt lin3e368_origin lin3e92_inv lin3e96_ind lin3e787_stop lin3e227_relay lin3h05_origin
 lin3h94_tail lin3xt6_route lin3yb2_site lin3e221_blocks lin3e451_pairs.
Local Open Scope nat_scope.
Definition cpTurns o m q := turnsLeftO o m (pairsO o q+4).

Section Band.
Variables (o:bool) (m q:nat) (b:bool).
Local Notation k := (S m+2).
Local Notation j := (cpBase o q).
Local Notation d := (cpDate o q).
Local Notation pairs := (pairsO o q).
Local Notation h := (cpHead o q b).
Local Notation t := (mergeAge b d).
Local Notation u := (cpTurns o m q).
Local Notation u0 := (turnsLeftO o m h).
Local Notation u1 := (turnsLeftO o m (S h)).
Hypothesis Space : 2*pairs+18<=cntA m o.
Let Room : 2*pairs+12<=cntA m o. Proof. lia. Qed.
Lemma cp_turns :
 u0=u+(if b then 1 else 3) /\ u1=u+(if b then 0 else 2) /\ u0<=P0K k /\ t<=P0K k.
Proof.
 assert (B:pairs+1<=h<=pairs+3) by (unfold cpHead,pairSkip;destruct b;lia).
 pose proof (lin3h96_series.count_smallO o m) as Cs.
 destruct (turns_specO o m (pairs+4) ltac:(lia)) as (_ & E).
 destruct (turns_specO o m h ltac:(lia)) as (_ & E0).
 destruct (turns_specO o m (S h) ltac:(lia)) as (_ & E1).
 unfold cpTurns,cpHead,pairSkip,mergeAge,cpDate,twoExtra,pairsO,countO in *.
 destruct b,o;cbn [origin] in *;repeat split;lia.
Qed.
Local Notation a := (firstIndex o h).
Local Notation a' := (firstIndex o (S h)).
Local Notation i := (a-2).
Local Notation Y := (cpAmount o q b k).
Local Notation direct := (cpNoDrop k Y).
Let K : 3<=k. Proof. lia. Qed.
Let U4 : 4<=u.
Proof.
 destruct (turns_specO o m (pairs+4) ltac:(lia)) as (_ & E). unfold cpTurns.
 assert (leftCountO o m<=2) by (unfold leftCountO;destruct (Nat.even _);lia). lia.
Qed.

(* Up to 75/16 the slot becomes one head: full, or with a landing in its gap, or with the
   trail of a fallen register behind it (slot_head).
   Above that a cascade consumes the markers. All of them leave the
   register in the same four cells. *)
Variables (c:bool) (RT:Route c o m).
Definition cpHit R := reaches c m (leavesAt c m (exitW RT (u+4) d)) (lin3b2_rle.den R).

(* A cascade and a short merge meet here. The route reads the same rear
   and sees the same size after either. *)
Lemma dropped_hit R src cr : direct=false -> cpPaid b k cr ->
 lin3ya5_site.droppedTail o m (S h) t b (lin3e709_walk.lastSide (rt_f RT) u1) (cpBack b k cr R) src -> cpHit R src.
Proof.
 intros Cut Paid (v & vs & g & p & rest & Rt & os & dst & Path & Bv & Rear & Ser & At).
 assert (H:S h=pairs+S (pairSkip b) /\ t<=d+S (pairSkip b) /\ t<=d+2 /\ 2*S h+4<=cntA m o).
 { unfold cpHead,mergeAge,pairSkip. destruct b;repeat split;lia. }
 destruct H as (H & T1 & T2 & N).
 destruct cp_turns as (Tu & Tu' & Ub & Tb).
 assert (U:4<=u1<=P0K k) by (clear -Tu Tu' U4 Ub;destruct b;lia).
 assert (T:1<=t<=P0K k) by (unfold mergeAge in *;destruct b;lia).
 refine (landed (progress_evstep _ _ _ Path) At _).
 replace (u+4) with (u1+(if b then 4 else 2)) by (clear -Tu';destruct b;lia).
 exact (lin3yb2_route.frozen_land o m RT os _ _ d v vs g p rest b cr Rt R eq_refl Ser U T Bv Rear Paid).
Qed.
(* Every index and exponent here follows from the accepted opening. *)
Theorem cp_read R src : stopAt k j d b Second -> cpSite o m q b Second R src -> cpHit R src.
Proof.
 intros Test Site.
 assert (Times:h=pairs+pairSkip b /\ 3<=t /\ 2*S h+4<=cntA m o).
 { unfold cpHead,mergeAge,pairSkip,cpDate,twoExtra. destruct b;repeat split;lia. }
 destruct Times as (H & T3 & N).
 pose proof (lin3h07_shift.shift_pair o q) as Ej.
 assert (Ei:i+2=mergeIndex b j) by (unfold mergeIndex,firstIndex,cpBase,nextEight in *;lia).
 (* The half opens at (i,t-1), and its second crossing is the contact (i+2,t). *)
 assert (Con:enables k i (t-1) /\ ~enables k (i+2) t).
 { rewrite Ei. revert Ei. generalize i. intros n Ei. clear -Test Ei. unfold mergeIndex,mergeAge,pairSkip in *. destruct b;cbn [stopAt refusedAt] in Test;cbv iota in *.
   - destruct Test as (_ & Test). replace n with (j+4) by lia. replace (d+2-1) with (S d) by lia. replace (d+2) with (S (S d)) by lia.
     replace (j+2*3) with (j+4+2) by lia. exact Test.
   - replace n with j by lia. replace (d+1-1) with d by lia. rewrite Nat.add_1_r. exact Test. }
 destruct Con as ((V1 & C) & Bad). replace (2+(t-1)) with (t+1) in V1,C by lia.
 assert (V2:valOKh k (i+2) (2+t)) by (clear -V1 T3;unfold lin3e92_crossz.valOK in *;lia).
 assert (Ex:expOK i (2+t)) by (clear -V2;unfold lin3e92_crossz.valOK,lin3e35_wok.hK,expOK in *;destruct (Nat.odd k);lia).
 destruct (cp_tape o m q b Second R src K Test ltac:(discriminate) Site) as (cr & w & Paid & Word & Tape).
 assert (Gs:lin3xv3_num.gapSizeR k w).
 { destruct b;[|exact (lin3xu9_lift.gap_wide k w Word)]. rewrite Word.
   destruct (lin3ya5_lift.produced_gap k j d ltac:(lia) (proj1 (proj2 (proj1 Test))) (proj1 (proj2 Test))) as (L & U & R3).
   unfold lin3e774_residue.scale in L. rewrite <-!lin3e93_sweep.p4_eq in L. split;[lia|exact R3]. }
 assert (Sl:placed_slot m o h t w (Lres m) (lin3b2_rle.den (cpBack b k cr R) 0inf) src).
 { unfold cpHead,mergeAge,pairSkip. destruct b;cbv beta iota zeta.
   - replace (pairs+3) with (S (S (S pairs))) by lia. replace (d+2) with (S (S d)) by lia. exact Tape.
   - rewrite !Nat.add_1_r. exact Tape. }
 set (Rs:=cpBack b k cr R) in *.
 assert (I:4<=firstIndex o h) by (clear -Ej H;unfold cpBase,nextEight,firstIndex in *;lia).
 assert (J:a'-2=i+2) by (unfold firstIndex in *;clear -I;lia).
 assert (Eq:Yq k (i+2) (2+t)=Y).
 { rewrite Ei. reflexivity. }
 assert (P5:(2^pK k<=5*Yq k (i+2) (2+t))%Z).
 { apply Z.nlt_ge. intro L. exact (Bad (proj2 (crossing_amount k (i+2) t K V2) L)). }
 assert (E2:expOK (i+2) (2+t)) by (unfold expOK in *;lia).
 destruct cp_turns as (Tu & Tu' & Ub & Tb).
 pose proof (lin3e105_model.Yq_shift k i (2+t) Ex) as Yi.
 assert (Price:(2^pK k<=1280*Yq k i (2+t))%Z) by (clear -Yi P5;lia).
 pose proof (Z.pow_pos_nonneg 2 (pK k) ltac:(lia) ltac:(unfold pK;lia)) as Pos.
 assert (Head:4<=u0<=P0K k /\ t<=P0K k) by (clear -Tu Ub Tb U4;destruct b;lia).
 destruct Head as (Head & Date).
 destruct direct eqn:Cut.
 - unfold cpNoDrop in Cut. apply Z.leb_le in Cut. rewrite <-Eq in Cut.
   destruct (slot_head o m h t w Rs src ltac:(lia) I N V1 V2 C Cut Sl) as (closed & gl & extra & p & tail & os & dst & First & Sum & P1 & Gl & Gl2 & Run & At).
   refine (landed Run At _).
   replace (u+4) with (u0+(if b then 3 else 1)) by (clear -Tu;destruct b;lia).
   exact (lin3yb2_route.crossing_land o m RT os _ t d gl extra p tail closed w R b cr eq_refl First Sum P1 Gl Gl2 Head Date Gs Paid).
 - pose proof Cut as Low. unfold cpNoDrop in Low. apply Z.leb_gt in Low. rewrite <-Eq in Low.
   pose proof (next_cap k (i+2) t K ltac:(lia) E2 ltac:(clear -Low Pos;lia)) as Cap.
   rewrite <-J in E2,Cap,P5,Low,V2. rewrite (Nat.add_comm 2 t) in V2.
   exact (dropped_hit R src cr Cut Paid
     (lin3xw6c_cross.cross_tailA o m b (lin3e709_walk.lastSide (rt_f RT) u1) h t w Rs src T3 N V1 V2 E2 Low P5 Cap Gs Sl)).
Qed.

(* At the merge the head is hidden. *)
Theorem cp_end x R src : stopAt k j d b x -> x<>Opening -> cpSite o m q b x R src -> cpHit R src.
Proof.
 intros Test Ne Site. destruct x;[contradiction (Ne eq_refl)|exact (cp_read R src Test Site)|].
 destruct (cp_tape o m q b Shorter R src K Test Ne Site) as (cr & w & Paid & Gap & Tape).
 assert (Cut:direct=false).
 { pose proof (proj1 (stop_merge k j d b Test)) as En. apply (proj1 (crossing_amount k _ _ K (proj1 En))) in En.
   pose proof (Z.pow_nonneg 2 (pK k) ltac:(lia)). unfold cpNoDrop,cpAmount. apply Z.leb_gt. lia. }
 set (side:=lin3e709_walk.lastSide (rt_f RT) (turnsLeftO o m (mergeHead b pairs))).
 assert (Data:lin3e448_cross.before_merge k (mergeIndex b j) (mergeAge b d) w
   (leftFrom k (firstIndex o (mergeHead b pairs)) (Lres m)) (lin3b2_rle.den (cpBack b k cr R) 0inf) src).
 { replace (mergeIndex b j) with (firstIndex o (if b then S (S pairs) else pairs)+2).
   - replace (mergeAge b d) with (S (if b then S d else d)) by (unfold mergeAge;destruct b;lia).
     replace (mergeHead b pairs) with (S (S (if b then S (S pairs) else pairs))) by (unfold mergeHead,pairSkip;destruct b;lia).
     exact Tape.
   - unfold mergeIndex,pairSkip,cpBase,nextEight,indexO,pairsO,firstIndex. destruct b,o;cbn [origin];lia. }
 assert (Band:lin3ya5_site.mergeBand k j d b side w).
 { destruct b;[|exact Gap]. split;[exact Gap|]. rewrite Gap.
   replace (mergeAge true d) with (S (S d)) by (unfold mergeAge;lia).
   apply (lin3xx5_num.drop_exact side k j d K);[| |exact Test].
   - unfold cpDate,twoExtra. lia.
   - unfold cpDate,twoExtra,countO,cpBase,nextEight,indexO. destruct o;cbn [origin];lia. }
 apply (dropped_hit R _ cr Cut Paid).
 exact (lin3ya5_site.merge_tail o m q b side w (cpBack b k cr R) src Room Test Band Data).
Qed.
End Band.
End lin3yb3_site.

Module lin3yb3_reg.
(* From either origin the first pair is four turns before the
   common reference point of the even crossings. *)
Import Individual62 lin3e137_cnt lin3e787_stop lin3h05_origin lin3h94_tail lin3xt6_route lin3yb2_site lin3yb3_site lin3xs4_stop.
Local Open Scope nat_scope.
Theorem pair_pass {c} o m q b x (RT:Route c o m) :
 let k:=S m+2 in
 2*pairsO o q+18<=cntA m o ->
 stopAt k (cpBase o q) (cpDate o q) b x -> x<>Opening -> passAt RT q.
Proof.
 intros k Space Test Ne rear src Start.
 assert (Width:widthAt RT q=exitW RT (cpTurns o m q+4) (cpDate o q)).
 { unfold widthAt. rewrite (turns_gap o m (pairsO o q) (pairsO o q+4) 4 eq_refl ltac:(lia)). reflexivity. }
 rewrite Width.
 destruct (lin3v20_arrive.stop_arrival o m q rear b x src ltac:(unfold lin3e223_cycle.fourMore;lia) Test (stop_opens _ _ _ _ _ Test (or_intror Ne)) Start)
   as (mid & Run & Site & _).
 exact (reaches_after _ _ _ _ _ _ (progress_evstep _ _ _ Run) (cp_end o m q b Space _ RT x rear mid Test Ne Site)).
Qed.
End lin3yb3_reg.

Module lin3ya5_stops.
Import lin3e221_loop lin3yb2_site lin3e787_stop.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurnO lin3e699_guard.firstAmount lin3e83_law.pK.
(* The root of every level passes its last turn, wherever it is refused:
   at an opening crossing (first_pass, older_pass), later in a half
   (pair_pass), or only at the date q+1 when all contacts are made. *)
Import lin3xs4_stop.
Theorem last_visit o n : let q:=lin3e699_guard.lastTurnO o (level n) in exists j,finalVisit o n q j.
Proof.
 intro q. set (k:=level n) in *. assert (K:4<=k) by (unfold k,level;lia).
 pose proof (proj1 (lin3xw9_base.root_dates o k K)) as Late. fold q in Late.
 pose proof (lin3e700_space.turn_room o k K) as Room. destruct (lin3e699_bound.turn_date o k K) as (Unpaid & Paid & _). fold k q in Room,Unpaid,Paid.
 pose proof (lin3e700_space.turn_limit o n q Room) as Space.
 destruct (turn_cases k (cpBase o q) (cpDate o q)) as [Full|(b & x & Stop)].
 { exists (S q). exact (lin3xs8_stop.full_visit o n q K Late Room Full Unpaid). }
 pose proof (lin3h70_root.origin_age o k K) as One.
 exists q. apply (lin3xs8_stop.short_visit o n q K Late (Paid (q-1) ltac:(lia))). intros c RT.
 destruct x;[|exact (lin3yb3_reg.pair_pass o (S n) q b _ RT ltac:(lia) Stop ltac:(discriminate))..].
 destruct b;[exact (older_pass _ o (S n) q RT ltac:(lia) Stop)|].
 exact (first_pass _ o (S n) q RT ltac:(lia) Stop).
Qed.
End lin3ya5_stops.
