(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e105_to_e707_train e115_to_e362_gate e131_to_f44_vnil e17_to_f74_low e184_to_e227_upper e197_to_e213_contact
 e20_to_ex5_tie e213_to_e220_choice e227_to_e335_child e232_to_e493_land e246_to_h10_exit e252_to_e391_range e259_to_i38_budget e308_factor_to_test
 e33_to_e115_p10 e395_to_e761_measure e448_to_f23_slots e450_to_xi2_site e457_to_i08_pass e477_to_f03_head e491_to_e706_join e499_to_e512_hit
 e56_to_e57_ev e697_to_e698_second e697_to_h22_four e708_to_x04_series e714_to_x04_gap e72_to_e76_stop e734_to_x03_tape e741_to_v11_wordall
 e742_to_v05_band e74_to_e196_spill e774_to_xf2_cut e786_to_v10_fold e82_to_e456_cap e83_to_e89_tokj e89_to_e701_range ex4_to_xv5_root
 ex6u_to_xb1_scan exv_to_exv_rows f14_to_v07_marg f15_to_w59_price f17_to_h93_rows h92_to_x75_band i02_to_v14_face i04_to_v06_grow i05_to_w59_pinchs
 i42_to_xy3_slot i47_to_v14_pinchs v04_band_to_bsite v06_to_v06_dates v08_to_xs8_ladmarg v14_to_v15_turn v16_foldg_to_modes v16_to_xt6_lser
 v18_to_w43_level v20_to_xm9_room v21_cthree_to_cthree w22_to_xh1_guard w26_to_xt4_ohead w41_to_xt7_root w60_to_xp0_stop x28_to_ya7_exit
 x48_to_xt6_reg xd9_to_xv3_route xi2_to_xt2_prod xp0_to_xt6_three xu9_to_xw6_site.
From L3 Require lin3xh4_strail.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3w60_band.
Import lin3e134_tok lin3e83_law lin3e224_class lin3e308_gate lin3e308_test lin3e368_origin lin3e525_relay lin3e699_guard lin3e92_inv lin3e308_factor
 lin3e699_bound lin3e699_space lin3e699_pin.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque Yq pK lin3e35_kap.P0K lin3e137_cnt.cntA lin3e696_room.lastRoom lastTurn.
Section Edges.
Variables a u z A : Z.
Hypothesis Ha : 1024<=a.
Hypothesis Hu : 0<=u<=a.
Hypothesis Hz : 0<=z.
Notation Y := (5*z+2).
Hypothesis HA : 3*A=7680*(a*a*a*Y)+384*(a*a*Y)-16*(a*Y)-96*a-256*u-4*z-60.
Lemma sw_pos : 0<=a*a*a /\ 1048576*a<=a*a*a /\ 1024*(a*Y)<=a*a*Y /\ 1024*(a*a*Y)<=a*a*a*Y /\ Y<=a*Y /\ 0<=a*Y.
Proof.
 assert (H2:1024*a<=a*a) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (H3:1024*(a*a)<=a*(a*a)) by (apply Z.mul_le_mono_nonneg_r;nia).
 assert (H3':a*(a*a)=a*a*a) by ring.
 assert (H5:1024*(a*Y)<=a*(a*Y)) by (apply Z.mul_le_mono_nonneg_r;[apply Z.mul_nonneg_nonneg;lia|lia]).
 assert (H5':a*(a*Y)=a*a*Y) by ring.
 assert (H6:1024*(a*a*Y)<=a*(a*a*Y)) by (apply Z.mul_le_mono_nonneg_r;[apply Z.mul_nonneg_nonneg;[nia|lia]|lia]).
 assert (H6':a*(a*a*Y)=a*a*a*Y) by ring.
 assert (H7:1*Y<=a*Y) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (H8:0<=a*Y) by (apply Z.mul_nonneg_nonneg;lia).
 lia.
Qed.
Lemma edge_sw_hi : 2401*Y<=472*a -> 15*A<=472*(16*(a*a*a*a)).
Proof.
 intro H. destruct sw_pos as (P0 & P1 & P2 & P3 & P4 & P5).
 assert (H1:a*a*a*(2401*Y)<=a*a*a*(472*a)) by (apply Z.mul_le_mono_nonneg_l;[exact P0|lia]).
 replace (a*a*a*(2401*Y)) with (2401*(a*a*a*Y)) in H1 by ring.
 replace (a*a*a*(472*a)) with (472*(a*a*a*a)) in H1 by ring.
 set (q3:=a*a*a*Y) in *. set (q2:=a*a*Y) in *. set (q1:=a*Y) in *.
 set (d4:=a*a*a*a) in *. set (d3:=a*a*a) in *. lia.
Qed.
Lemma edge_sw_lo : 421*a<2399*Y -> 421*(16*(a*a*a*a))<15*A.
Proof.
 intro H. destruct sw_pos as (P0 & P1 & P2 & P3 & P4 & P5).
 assert (H1:a*a*a*(421*a+1)<=a*a*a*(2399*Y)) by (apply Z.mul_le_mono_nonneg_l;[exact P0|lia]).
 replace (a*a*a*(421*a+1)) with (421*(a*a*a*a)+a*a*a) in H1 by ring.
 replace (a*a*a*(2399*Y)) with (2399*(a*a*a*Y)) in H1 by ring.
 set (q3:=a*a*a*Y) in *. set (q2:=a*a*Y) in *. set (q1:=a*Y) in *.
 set (d4:=a*a*a*a) in *. set (d3:=a*a*a) in *. lia.
Qed.
End Edges.
Definition switchFour k q :=
 let x:=1021*256*1021*measured k q in 2401*x<=472*2^pK k /\ 421*2^pK k<2399*x.
Theorem switch_band k : (6<=k)%nat -> switchFour k (lastTurn k) -> lin3w59_read.switchBand k (lastTurn k).
Proof.
 intros K H. unfold lin3w59_read.switchBand. cbv zeta.
 set (q:=lastTurn k) in *.
 pose proof (proj1 (turn_spec k K)). pose proof (mature_room k K).
 set (i:=(20+8*(q+2))%nat). set (t:=(3+2*(q+2))%nat).
 assert (A:largeExp k i t) by (apply current_range;fold q;lia).
 pose proof (four_valid _ _ _ A) as V.
 assert (Ej:(firstIndex false (18+4*q)+6=i+6)%nat) by (unfold i,firstIndex,origin;lia).
 rewrite Ej.
 pose proof (V (i+6)%nat (S (S t)) ltac:(lia)) as G.
 pose proof (valOKh_exp k ltac:(lia) _ _ G) as E.
 assert (Y:Yq k (i+6) (2+S (S t))=1021*256*1021*measured k q).
 { destruct (four_amounts k i t ltac:(lia) A) as (_ & _ & D & _).
   fold (amount k (i+6) (S (S t))). rewrite D.
   assert (U:amount k i t=measured k q) by apply meter_formula.
   rewrite U. reflexivity. }
 destruct (lin3v04_band.deficit_Y k (i+6) (2+S (S t)) ltac:(lia) ltac:(lia) E) as (z & Z0 & U & H3 & ->).
 rewrite Z0 in Y. unfold switchFour in H. cbv zeta in H. fold q in H. rewrite <-Y in H. destruct H as [Hi Lo].
 split.
 - exact (edge_sw_lo _ _ z _ (proj1 (A_big k ltac:(lia))) (u_le k ltac:(lia)) U H3 Lo).
 - exact (edge_sw_hi _ _ z _ (proj1 (A_big k ltac:(lia))) (u_le k ltac:(lia)) U H3 Hi).
Qed.
End lin3w60_band.

Module lin3xh4_pass.
(* The short merge as a stop of the last turn, for 352 < c <= 412; the parity of the last turn does not matter. *)
(* The lower edge of the short merge: 352 = 2400*11/75 in units of 4^PK/15. *)
Import lin3e83_law Znumtheory Zpow_facts lin3e92_inv lin3e35_kap lin3e221_loop lin3e227_relay lin3h05_origin lin3e137_cnt.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Opaque balanceAt.
Lemma edge_mid (a u z A:Z) : (1024<=a -> 0<=u<=a -> 0<=z ->
 3*A=7680*(a*a*a*(5*z+2))+384*(a*a*(5*z+2))-16*(a*(5*z+2))-96*a-256*u-4*z-60 -> 11*a<75*(5*z+2) -> 352*(16*(a*a*a*a))<15*A)%Z.
Proof.
 intros Ha Hu Hz HA H. destruct (lin3v04_band.edge_pos a u z A Ha Hu Hz HA) as (P3 & P4 & P5 & P6 & P7). set (Y:=(5*z+2)%Z) in *.
 assert (H1:(a*a*a*(11*a+1)<=a*a*a*(75*Y))%Z) by (apply Z.mul_le_mono_nonneg_l;[exact P3|clear - H;lia]).
 replace (a*a*a*(11*a+1))%Z with (11*(a*a*a*a)+a*a*a)%Z in H1 by ring.
 replace (a*a*a*(75*Y))%Z with (75*(a*a*a*Y))%Z in H1 by ring.
 set (q3:=(a*a*a*Y)%Z) in *. set (q2:=(a*a*Y)%Z) in *. set (q1:=(a*Y)%Z) in *.
 set (d4:=(a*a*a*a)%Z) in *. set (d3:=(a*a*a)%Z) in *. clearbody q3 q2 q1 d4 d3. lia.
Qed.
Section Short.
Variable (n:nat).
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation kk := (lin3h05_origin.pairsO true QL).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true QL)))).
Local Notation u2 := (lin3h94_tail.turnsLeftO true (S n) (S (S kk))).
Definition qeShort2 : nat := 3*PK ka+lin3xh4_strail.endPar (Nat.even u2)+u2*(PK ka+3)+S dd.
(* the size: the short size for an even last turn, one more for an odd one *)
Lemma size_short2 : lin3x07_short.qeShort n<=qeShort2<=lin3x07_short.qeShort n+8.
Proof. unfold lin3x07_short.qeShort,qeShort2,lin3xh4_strail.endPar. generalize (u2*(PK ka+3)). clear. intro. destruct (Nat.even u2);lia. Qed.
End Short.
Import lin3h92_meter lin3e27_geo lin3e308_gate lin3e308_test lin3e368_origin lin3e787_stop lin3e697_power lin3h17_e546_gate lin3h17_e546_cut
 lin3h68_root lin3w48_pow lin3w11_tests lin3y01g_num.
Local Open Scope Z_scope. Local Open Scope bool_scope.
Local Opaque pK P0K Yq Z.pow lastTurnL.
End lin3xh4_pass.

Module lin3xu9_reg.
(* The band dropTwo = 352 X < 15 A <= 511.17 X, R from 4.69519 to 6.818: all of MergeTwo above fullBand and CrossTwo from there on, no seam at R = 5, and the regular stop for the pinch and the fold,
   any rear (free, occupied, empty root), any parity of the last turn.  One proof over lin3xt6_reg.RegRoute. *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e137_cnt lin3e223_token lin3e368_origin lin3e36_res lin3e35_kap lin3e91_chain lin3e699_guard
 lin3e20_zone lin3e223_place lin3e456_mar lin3e705_end lin3f01_site lin3e787_stop lin3e700_space lin3e712_rest lin3i05_law lin3i08_pass lin3i03_meter
 lin3e731_render lin3e136_foldv lin3f01_enter lin3f15_child lin3e220_choice lin3v04_pass lin3e93_sweep lin3xt6_core lin3xt6_route lin3xt6_reg.
Local Notation uT := lin3v08_fold.uT.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation lowD := lin3e257_measured.lowD.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured previousGaps.
Local Transparent upperP.
Definition dropTwo k q := let x:=(1021*lin3e699_pin.measured k q)%Z in (19208*x<=4091*2^lin3e83_law.pK k /\ 11*2^lin3e83_law.pK k<75*x)%Z.
Lemma drop_two_stop k q : dropTwo k q -> lin3e787_stop.chooseStop k q=lin3e787_stop.MergeTwo \/ lin3e787_stop.chooseStop k q=lin3e787_stop.CrossTwo.
Proof.
 unfold dropTwo,lin3e787_stop.chooseStop. cbv zeta. intros [A B].
 assert (0<lin3e699_pin.measured k q)%Z by (pose proof (Z.pow_nonneg 2 (lin3e83_law.pK k) ltac:(lia));lia).
 destruct (Z.leb_spec (2^lin3e83_law.pK k) (5*lin3e699_pin.measured k q));[lia|].
 destruct (Z.leb_spec (2^lin3e83_law.pK k) (5*1021*lin3e699_pin.measured k q));[right;reflexivity|left].
 destruct (Z.leb_spec (2^lin3e83_law.pK k) (160*1021*lin3e699_pin.measured k q));[reflexivity|lia].
Qed.
(* The band 352..472 lies inside. *)

Lemma full_or_drop k q : (0<=lin3e83_law.pK k)%Z -> (2^lin3e83_law.pK k<=160*(1021*lin3e699_pin.measured k q))%Z -> (19208*(1021*lin3e699_pin.measured k q)<=4091*2^lin3e83_law.pK k)%Z ->
 lin3v04_band.fullBand k q \/ dropTwo k q.
Proof.
 intros P0 L U. unfold lin3v04_band.fullBand,dropTwo. cbv zeta. set (x:=(1021*lin3e699_pin.measured k q)%Z) in *.
 destruct (Z_lt_le_dec (75*x) (11*2^lin3e83_law.pK k)) as [A|A];[left;lia|right]. split;[exact U|].
 destruct (Z.eq_dec (11*2^lin3e83_law.pK k) (75*x)) as [E|E];[exfalso|lia].
 assert (M:(2^lin3e83_law.pK k mod 3=0)%Z).
 { assert (D:(2^lin3e83_law.pK k=3*(25*x-3*2^lin3e83_law.pK k)+2^lin3e83_law.pK k-(75*x-9*2^lin3e83_law.pK k)+0)%Z) by lia.
   assert (D2:(2^lin3e83_law.pK k=3*(-25*x+4*2^lin3e83_law.pK k))%Z) by lia. rewrite D2. rewrite Z.mul_comm. apply Z.mod_mul. lia. }
 clear - M P0. revert M. generalize (lin3e83_law.pK k) P0. clear. intros p P0.
 pattern p. apply natlike_ind;[discriminate| |exact P0]. intros y Hy IH M. apply IH.
 rewrite Z.pow_succ_r in M by exact Hy. pose proof (Z.div_mod (2*2^y) 3 ltac:(lia)). pose proof (Z.div_mod (2^y) 3 ltac:(lia)). pose proof (Z.mod_pos_bound (2^y) 3 ltac:(lia)). lia.
Qed.
Theorem drop_two_deficit k : 6<=k ->
 let q:=lastTurn k in let j:=firstIndex false (18+4*q) in let d:=3+2*(q+2) in
 dropTwo k q ->
 (352*4^Z.of_nat (PK k)<15*lin3e701_range.deficit k (j+2) (2+S d))%Z.
Proof.
 intros K q j d [Hi Lo]. destruct (lin3v04_band.pair_two_price k K) as [E Y]. fold q j d in E,Y.
 destruct (lin3v04_band.deficit_Y k (j+2) (2+S d) ltac:(lia) ltac:(lia) E) as (z & Z0 & U & H3 & ->).
 rewrite Z0 in Y. rewrite <-Y in Lo.
 exact (lin3xh4_pass.edge_mid _ _ z _ (proj1 (lin3e134_tok.A_big k ltac:(lia))) (lin3e134_tok.u_le k ltac:(lia)) U H3 Lo).
Qed.
Theorem drop_choice k : 6<=k -> dropTwo k (lastTurn k) -> lin3xu9_two.dropChoice k (lastTurn k).
Proof.
 intros K B. pose proof (drop_two_deficit k K B) as Lo. destruct (lin3v04_band.pair_two_price k K) as [_ Y]. cbv zeta in Lo,Y.
 replace (firstIndex false (18+4*lastTurn k)) with (20+8*(lastTurn k+2)) in Lo,Y by (unfold firstIndex;cbn [origin];lia).
 unfold lin3xu9_two.dropChoice. cbv zeta. destruct (drop_two_stop _ _ B) as [S|S];[left|right];(split;[exact S|]);[exact Lo|].
 unfold lin3xu9_two.twoBand. rewrite Y. exact (proj1 B).
Qed.
(* pair site to route exit, route a variable, origin false *)
Theorem drop_exit_route n (RT:Route false n) rear src : let m:=S n in let k:=level n in let q:=lastTurn k in let h:=18+4*q+2 in let u:=turnsLeft m h in
 6<=k -> dropTwo k q -> 4<=u -> lin3xs4_stop.siteR n rear src ->
 exists v R mid,src -[tm]->+ mid /\ (lin3e37_lean.L6K k<=v)%N /\ lin3f01_trail.tailAt n (lin3e96_ind.Lres m (Fb1R m)) h (lin3f01_enter.trailIndex k h) (S (3+2*(q+2))) v R mid /\
  rt_land RT (Fb1R m) h (lin3f01_enter.trailIndex k h) (S (3+2*(q+2))) v R (lin3xu9_route.dropsP RT u (S (3+2*(q+2)))) (lin3e20_zone.trailRuns (previousGaps k q) rear).
Proof.
 intros m k q h u K7 B U4 Site.
 pose proof (lin3xu9_two.choice_stop k q K7 eq_refl (drop_choice k K7 B)) as Test.
 destruct (lin3xu9_two.any_site n rear src K7 (drop_choice k K7 B) Site) as (v & vs & g & p & rest & Rt & mid & Run & Pay & Bv & Rear & At).
 fold k q in Pay,Bv,Rear,At.
 pose proof (lin3f01_site.last_room n K7) as Room2. fold k q in Room2.
 pose proof (proj1 (lin3e700_space.room_to_cross n K7)) as L. fold k q in L.
 pose proof (lin3xu9_two.any_drops false n RT (Fb1R m) q v vs g p rest Rt (lin3e20_zone.trailRuns (previousGaps k q) rear)) as T. cbv zeta in T. fold k in T.
 assert (Ej:lin3e227_relay.nextEight (lin3h05_origin.indexO false q+8)=20+8*(q+2)) by (unfold lin3e227_relay.nextEight,lin3h05_origin.indexO;cbn [origin];lia).
 assert (Ed:lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO false q)))=3+2*(q+2)) by (unfold lin3e227_relay.twoExtra,lin3h05_origin.countO;cbn [origin];lia).
 rewrite Ej,Ed in T.
 assert (Eh:h=S (S (18+4*q))) by (unfold h;clear;lia).
 assert (U4':4<=lin3h94_tail.turnsLeftO false (S n) (S (S (18+4*q)))) by (rewrite <-Eh;exact U4).
 specialize (T L Room2 Test U4' Pay Bv Rear).
 exists v,(lin3e20_zone.trailRuns (vs++[g]) Rt),mid. unfold u. rewrite Eh. split;[exact Run|]. split;[exact Pay|]. split;[exact At|]. exact T.
Qed.
Definition dropsQ n (RT:Route false n) := let k:=level n in lin3xu9_route.dropsW RT (uT n) (S (3+2*(lastTurn k+2))).
Theorem drop_reading_reg n RT M : RegRoute n RT M -> let k:=level n in let q:=lastTurn k in
 6<=k -> dropTwo k q -> 4<=uT n -> dropsQ n RT+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+1<=lin3e714_train.limit (upperP k) ->
 lin3xs4_stop.onePass n (M (Fb1R (S n))) lin3f27_link.F1 (dropsQ n RT).
Proof.
 intros [Er Ex Ld] k q K7 B U4 Lim. unfold lin3xs4_stop.onePass. cbv zeta. intros rear c Site.
 destruct (drop_exit_route n RT rear c K7 B U4 Site) as (v & R & mid & Run & Pay & At & T). fold k q in Run,Pay,At,T.
 destruct (Ld _ _ _ _ _ _ _ _ T mid At) as (dst & Run2 & At2).
 unfold lin3xu9_route.dropsP in At2. rewrite Er,Ex in At2.
 change (lin3xu9_route.dropsW RT (turnsLeft (S n) (18+4*q+2)) (S (3+2*(q+2)))) with (dropsQ n RT) in At2.
 pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tg0.
 pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(fold k;lia))) as Big.
 assert (Q64:64<=dropsQ n RT) by (unfold dropsQ,lin3xu9_route.dropsW,PK in *;clear - Sz Tg0 Big U4;lia).
 destruct (lin3xi9_pass.read_saved n _ _ rear dst K7 Q64 Lim At2) as (e & R3 & At3).
 exists e. split;[|exact At3]. exact (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ Run Run2) R3).
Qed.
Theorem drop_stop_reg n z RT M h : RegRoute n RT M -> let k:=level n in let q:=lastTurn k in
 k=z+7 -> dropTwo k q -> lin3ex4_pass.sizeP n z (M (Fb1R (S n))) lin3f27_link.F1 (dropsQ n RT) h -> lin3xs4_stop.onePass n (M (Fb1R (S n))) lin3f27_link.F1 (dropsQ n RT).
Proof.
 intros RG k q Kz B Sz. exact (drop_reading_reg n RT M RG ltac:(fold k;clear - Kz;lia) B (lin3v15_turn.turns_four_any n z Kz) (lin3xi9_pass.size_room n z _ _ _ _ Kz Sz)).
Qed.
(* The two regular routes with their sizes. *)
Lemma pinch_dropsQ n Ev Two : dropsQ n (route_odd n Ev Two)=lin3v14_twin.qeMP n.
Proof.
 rewrite lin3xi9_pass.pinch_qe. unfold dropsQ,lin3xu9_route.dropsW,route_odd. cbn [rt_w rt_f]. unfold lin3h94_tail.tailSeedO.
 change (lin3h94_tail.leftCountO false (S n)) with (lin3e705_end.leftCount (S n)). rewrite Ev,Two. unfold lin3e709_walk.lastSide.
 destruct (Nat.even (uT n));cbn [xorb];lia.
Qed.
Lemma fold_dropsQ n Ev One : dropsQ n (route_even false n Ev One)=lin3xi9_pass.qeSF n.
Proof.
 unfold dropsQ,lin3xu9_route.dropsW,route_even,lin3xi9_pass.qeSF,lin3v08_exit.shortSize. cbv zeta. cbn [rt_w rt_f]. unfold lin3h94_tail.tailSeedO.
 rewrite Ev,One. unfold lin3e709_walk.lastSide. destruct (Nat.even (uT n));cbn [xorb];lia.
Qed.
Theorem drop_stop_pinch n0 z : let n:=S n0 in let k:=level n in let q:=lastTurn k in k=z+7 -> 0<=z -> k mod 4=2 -> dropTwo k q -> lin3xs4_stop.StopOK n z (S q).
Proof.
 intros n k q Kz Z1 K4 B. assert (N4:3<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 pose proof (lin3ex4_pass.sweep_le n N4) as Sw. fold k in Sw.
 assert (Sz:lin3ex4_pass.sizeP n z (lin3i08_pass.startMeter (S n) (Fb1R (S n))) lin3f27_link.F1 (lin3v14_twin.qeMP n) (18+4*q+2)).
 { apply (lin3ex4_pass.size_of n z _ _ _ 2 (lin3e456_mar.sweep_size (S n)+3*PK k+9) (if Nat.even (uT n) then 8 else 7));[clear;lia|discriminate| | | | | |exact (lin3ex4_pass.cap_pinch n0 z K4 N4)];
   unfold lin3v14_twin.qeMP;cbv zeta;fold k q;change (turnsLeft (S n) (18+4*q+2)) with (uT n);destruct (Nat.even (uT n));try (clear;unfold lin3e456_mar.sweep_size,lin3e196_num.sizeC;lia);clear - Sw;lia. }
 pose proof (route_pinch n K4) as RT0. clear RT0.
 set (Ev:=proj1 (lin3i05_law.two_left n K4)). set (Two:=proj2 (lin3i05_law.two_left n K4)).
 do 4 eexists. split;[left;split;[reflexivity|]|exact Sz].
 rewrite <-(pinch_dropsQ n Ev Two) in Sz|-*. exact (drop_stop_reg n z _ _ _ (reg_pinch n Ev Two) Kz B Sz).
Qed.
Theorem drop_stop_fold n0 z : let n:=S n0 in let k:=level n in let q:=lastTurn k in k=z+7 -> 0<=z -> k mod 4=3 -> dropTwo k q -> lin3xs4_stop.StopOK n z (S q).
Proof.
 intros n k q Kz Z1 K4 B. assert (N4:3<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 assert (Sz:lin3ex4_pass.sizeP n z (lin3e395_band.initial_width (S n) (Fb1R (S n))) lin3f27_link.F1 (lin3xi9_pass.qeSF n) (18+4*q+2)).
 { apply (lin3ex4_pass.size_of n z _ _ _ 2 (3*PK k+10) (if Nat.even (uT n) then 7 else 8));[clear;lia|discriminate| | | | | |exact (lin3ex4_pass.cap_fold n0 z K4 N4)];
   unfold lin3xi9_pass.qeSF,lin3v08_exit.shortSize;cbv zeta;fold k q;change (turnsLeft (S n) (18+4*q+2)) with (uT n);destruct (Nat.even (uT n));clear;lia. }
 set (Ev:=proj1 (lin3i16_three.three_left n K4)). set (One:=proj2 (lin3i16_three.three_left n K4)).
 do 4 eexists. split;[left;split;[reflexivity|]|exact Sz].
 rewrite <-(fold_dropsQ n Ev One) in Sz|-*. exact (drop_stop_reg n z _ _ _ (reg_fold n Ev One) Kz B Sz).
Qed.
End lin3xu9_reg.

Module lin3xu9_line.
Import lin3e83_law Znumtheory Zpow_facts lin3e92_inv lin3e35_kap lin3e221_loop lin3e227_relay lin3h05_origin lin3e137_cnt.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Opaque balanceAt.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
(* The line (1 mod 4), 352 < 15 A/X <= 511.17 (MergeTwo above the full child, and CrossTwo with the cascade), through the route law lin3xu9_two.any_drops at route_even true.
   No condition on the parity of the last turn.  Same front and same exit size as lin3xh4_pass (qeShort2). *)
Section Short.
Variable (n:nat).
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation kk := (lin3h05_origin.pairsO true QL).
Local Notation jj := (lin3e227_relay.nextEight (lin3h05_origin.indexO true QL+8)).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true QL)))).
Local Notation hh := (S (S kk)).
Local Notation u2 := (lin3h94_tail.turnsLeftO true (S n) (S (S kk))).
Definition twoDrop : Prop :=
 lin3e221_blocks.enables ka jj dd /\ (19208*Yq ka (jj+2) (2+S dd)<=4091*2^pK ka)%Z /\ (11*2^pK ka<75*Yq ka (jj+2) (2+S dd))%Z.
Lemma date_large : lin3h05_origin.first_dateO true ka<=QL -> lin3e224_class.largeExp ka jj dd.
Proof. exact (lin3v20_tail4.large_line true n QL). Qed.
Lemma drop_bandL : 7<=ka -> lin3h05_origin.first_dateO true ka<=QL -> twoDrop -> lin3xu9_site.dropBandO n true QL.
Proof.
 intros K FD (_ & _ & Lo). unfold lin3xu9_site.dropBandO. cbv zeta.
 pose proof (lin3e308_test.four_valid _ _ _ (date_large FD) (jj+2) (S dd) ltac:(clear;lia)) as V.
 pose proof (lin3e92_inv.valOKh_exp ka ltac:(clear - K;lia) _ _ V) as E.
 destruct (lin3v04_band.deficit_Y ka (jj+2) (2+S dd) ltac:(clear - K;lia) ltac:(clear;lia) E) as (z & Z0 & U & H3 & ->).
 rewrite Z0 in Lo.
 exact (lin3xh4_pass.edge_mid _ _ z _ (proj1 (lin3e134_tok.A_big ka ltac:(clear - K;lia))) (lin3e134_tok.u_le ka ltac:(clear - K;lia)) U H3 Lo).
Qed.
Lemma drop_specL : 7<=ka -> lin3h05_origin.first_dateO true ka<=QL -> twoDrop -> lin3xu9_two.dropStop ka jj dd.
Proof.
 intros K FD Bd. pose proof (drop_bandL K FD Bd) as Lo352. destruct Bd as (A & Hi & Lo).
 pose proof (lin3e308_test.four_valid _ _ _ (date_large FD) (jj+2) (S dd) ltac:(clear;lia)) as V.
 pose proof (lin3e787_stop.crossing_amount ka (jj+2) (S dd) ltac:(clear - K;lia) V) as C. unfold lin3e308_gate.amount in C.
 destruct (Z_lt_le_dec (5*Yq ka (jj+2) (2+S dd)) (2^pK ka)) as [L|L];[left|right].
 - split;[|exact Lo352]. cbv beta iota zeta delta [lin3e787_stop.stopSpec]. split;[exact A|]. split;[exact (proj2 C L)|]. intro M.
   pose proof (proj1 (lin3e308_gate.merge_amount ka (jj+2) (S dd) ltac:(clear - K;lia) V) M) as P. unfold lin3e308_gate.amount in P.
   assert (0<2^pK ka)%Z by (apply Z.pow_pos_nonneg;unfold pK;clear;lia). clear - P Lo H. lia.
 - split;[|exact Hi]. cbv beta iota zeta delta [lin3e787_stop.stopSpec]. split;[exact A|]. intro T. pose proof (proj1 C T) as Q. clear - Q L. lia.
Qed.
Lemma drop_sizeL Ev Lc : lin3xu9_route.dropsW (lin3xt6_route.route_even true n Ev Lc) (lin3h94_tail.turnsLeftO true (S n) hh) (S dd)=lin3xh4_pass.qeShort2 n.
Proof.
 unfold lin3xu9_route.dropsW,lin3xt6_route.route_even,lin3xh4_pass.qeShort2,lin3xh4_strail.endPar. cbn [lin3xt6_route.rt_w lin3xt6_route.rt_f]. unfold lin3h94_tail.tailSeedO,lin3e709_walk.lastSide.
 rewrite Ev,Lc. change (S (S kk)) with hh. destruct (Nat.even (lin3h94_tail.turnsLeftO true (S n) hh)) eqn:E;cbn [xorb];ring_simplify;lia.
Qed.
Theorem pass_dropF : ka mod 4=1 -> 9<=ka -> lin3h05_origin.first_dateO true ka<=QL -> twoDrop ->
 lin3x07_site.passF n (wid n) lin3f27_link.F1 (lin3xh4_pass.qeShort2 n).
Proof.
 intros Irr K9 FD B FbN Rr c Bs.
 assert (K:7<=ka) by (clear - K9;lia).
 destruct (lin3v20_room.stop_room n Irr K9) as (Ev & Lc & Count & Room2 & Fit & U4 & _).
 pose proof (drop_specL K FD B) as Test.
 destruct (lin3xu9_two.any_line n FbN QL Rr c (PeanoNat.Nat.lt_le_incl _ _ K) FD Count Room2 Fit Test Bs)
   as (v & vs & g & p & rest & Rt & mid & Run & Pay & Bv & Rear & At).
 assert (N0:2*hh+4<=cntA (S n) true) by (clear - Room2;lia).
 assert (U2:4<=u2).
 { destruct (lin3h94_tail.turns_specO true (S n) hh N0) as (_ & L2).
   destruct (lin3h94_tail.turns_specO true (S n) (S hh) ltac:(clear - Room2;lia)) as (_ & L3).
   rewrite Lc in L2,L3. clear - L2 L3 U4. lia. }
 pose proof (lin3xu9_two.any_drops true n (lin3xt6_route.route_even true n Ev Lc) FbN QL v vs g p rest Rt Rr) as T. cbv zeta in T.
 specialize (T FD Room2 Test U2 Pay Bv Rear).
 destruct (T mid At) as (dst & Run2 & Md).
 unfold lin3xu9_route.dropsP in Md. rewrite drop_sizeL in Md.
 exists dst. exists 3. split;[exact (progress_trans _ _ _ _ Run Run2)|]. split;[left;reflexivity|].
 change (lin3x03_tape.slack lin3f27_link.F1) with 0. rewrite Nat.add_0_r.
 exact Md.
Qed.
End Short.
Import lin3h92_meter lin3e27_geo lin3e308_gate lin3e308_test lin3e368_origin lin3e787_stop.
Local Open Scope Z_scope.
Local Opaque pK P0K Yq Z.pow lastTurnL.
Theorem line_two_drop n :
 let k:=level n in let Q:=lastTurnL k in let y:=measuredL k Q in
 (7<=k)%nat -> (first_dateO true k<=Q)%nat ->
 0<y -> 19208*(1021*y)<=4091*2^pK k -> 11*2^pK k<75*(1021*y) ->
 twoDrop n.
Proof.
 intros k Q y K FD Y A B. unfold twoDrop. fold k. fold Q.
 pose proof (lin3v20_tail4.large_line true n Q FD) as Lg. fold k in Lg.
 set (i:=nextEight (indexO true Q+8)) in *. set (t:=twoExtra (S (S (countO true Q)))) in *.
 assert (Ei:i=(17+8*(Q+2))%nat) by (unfold i,nextEight,indexO;cbn [origin];clear;lia).
 assert (Et:t=(2+2*(Q+2))%nat) by (unfold t,twoExtra,countO;cbn [origin];clear;lia).
 pose proof (four_valid _ _ _ Lg) as Vd.
 destruct (lin3e308_factor.four_amounts k i t ltac:(clear - K;lia) Lg) as (B1 & _).
 assert (U:amount k i t=y) by (rewrite Ei,Et;exact (meter_formulaL k (Q+2))).
 split.
 - rewrite crossing_amount by (try (clear - K;lia);apply Vd;clear;lia). rewrite U. clear - Y A. generalize dependent (2^pK k). intros. lia.
 - assert (Yf:Yq k (i+2) (2+S t)=1021^1*2^0*(Yq k 17 4*lam2^Z.of_nat (Q+2))).
   { rewrite Ei,Et. apply lin3w08_flag.yq_line;clear;lia. }
   rewrite Yf. fold (measuredL k Q). fold y. change (1021^1*2^0) with 1021. split;[exact A|exact B].
Qed.
Import lin3e697_power lin3h17_e546_gate lin3h17_e546_cut lin3h68_root lin3w48_pow lin3w11_tests lin3y01g_num.
Local Open Scope bool_scope.
End lin3xu9_line.
