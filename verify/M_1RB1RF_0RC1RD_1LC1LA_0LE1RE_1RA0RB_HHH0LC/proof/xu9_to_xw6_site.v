(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 d0_to_e12_ret d31_to_e16_pi e105_to_e107_skel e105_to_e707_train e110_to_h08_path e115_to_e362_gate
 e126_to_e402_gate e12_to_e17_bval e17_to_f74_low e184_to_e227_upper e19_to_e21_chk e20_to_ex5_tie e213_to_e221_partial e227_to_e335_child
 e227_to_e610_mature e229_to_e549_four e232_to_e493_land e252_to_e391_range e259_to_i38_budget e267_to_e581_range e26_to_e485_digits e27_to_e28_merge
 e308_factor_to_test e30_to_e40_chk e33_to_e115_p10 e343_to_e695_law e36_to_e78_old e38_to_e772_index e39_to_w08_pow e424_to_e581_prices
 e448_to_f23_slots e450_to_xi2_site e477_to_f03_head e499_to_e512_hit e516_to_e715_compare e610_to_h07_all e648_to_x93_return e650_to_xv4_visit
 e708_to_x04_series e74_to_e196_spill e774_to_xf2_cut e775_to_xu2_fall e79_to_e455_front e83_to_e89_tokj e84_to_zq_form e89_to_e701_range
 e92_to_e509_factor f11_to_f80_f12_child f14_to_v04_gain f15_to_w59_price h92_to_x75_band h94_to_x28_fser m1_to_m2_reent v04_band_to_bsite
 v07_to_xb8_zeron v08_to_xs8_ladmarg v16_to_xt6_lser w45_to_w59_tail xd9_to_xv3_route xe0_to_xw6b_land xi2_to_xt2_prod xu9_to_ya5_route
 xv3_to_ya5_walk.
From L3 Require lin3xd9_tail.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xu9_site.
(* From the contact to the trail, stop MergeTwo with any dropped marker count: 352 X < 15 A and no upper band (X = 4^PK; MergeTwo itself gives 15 A <= 480 X, `cross_room`), for both origins of the pairs.
   drop_tail: from the merge's arrival; tail_drop_line: from the line's shift; tail_drop_pair: from the pair site of the three other routes (any rear). *)
Import lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3m2_ahalf lin3e13_turn lin3e20_asc lin3e93_sweep lin3h05_origin lin3h07_shift lin3e787_stop
 lin3e787_first lin3e787_after lin3e221_loop lin3e223_place lin3e223_token lin3e227_relay lin3h94_tail lin3e137_cnt lin3e326_tokens lin3e35_kap
 lin3e83_law lin3e92_inv lin3e92_crossz lin3e36_res lin3e36_resK lin3e96_ind lin3e368_origin lin3e37_lean lin3f01_tight.
Local Opaque lin3e525_bridge.freeAt upperP freeAtO.
Lemma gap_two ka i0 t0 j d s x : 3<=ka -> lin3e221_blocks.enables ka j d -> j=nextEight i0 -> d=twoExtra t0 -> lin3e224_rear.carryData ka i0 t0 s x -> lin3e223_cycle.gates ka i0 t0 ->
 (2*lin3e93_sweep.p4 (upperP ka)<=Z.of_nat (lowerGap ka j d (bigToken s x)))%Z -> lin3xu9_lift.gapSize ka (lowerGap ka j d (bigToken s x)).
Proof.
 intros K One -> -> C A Bound. set (j:=nextEight i0) in *. set (d:=twoExtra t0) in *. set (w:=lowerGap ka j d (bigToken s x)) in *.
 destruct (lin3f16_price.carried_token ka _ _ s x K A C) as ((T1 & T2) & T3).
 pose proof (lin3f16_price.enabled_rem ka j d K One) as X0. cbv zeta in X0.
 pose proof (lin3e38_sz.regP ka K) as R.
 pose proof (lin3e38_sz.L_A _ R) as EL. pose proof (lin3e38_sz.n_A _ R) as NA. pose proof (lin3e38_sz.A_big _ R) as AB.
 pose proof (lin3xu9_lift.upper_square ka K) as Uq. unfold lin3e774_residue.scale in Uq.
 split;[split;[exact Bound|]|].
   - unfold w,lowerGap. unfold w,lowerGap in Bound. set (Av:=(4^Z.of_nat (PK ka))%Z) in *.
     assert (AX:(Av<=Av*Av)%Z) by (rewrite <-(Z.mul_1_l Av) at 1;apply Z.mul_le_mono_nonneg_r;lia). lia.
   - assert (Ew:(Z.of_nat w=Z.of_N (bigToken s x)-2+(1-8*Z.of_N (LpN (PK ka))+3*Z.of_nat (PK ka)+lin3e92_inv.remT ka j (2+d))*4)%Z).
     { pose proof (lin3e93_sweep.p4_eq (upperP ka)) as Yp. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (upperP ka)) ltac:(clear;lia) ltac:(clear;lia)) as Yq0. unfold w,lowerGap. unfold w,lowerGap in Bound. lia. }
     rewrite Ew,Z.mod_add by lia. exact T3.
Qed.
Lemma room_numbers (a u z A:Z) : (1024<=a -> 0<=u<=a -> 0<=z ->
 3*A=7680*(a*a*a*(5*z+2))+384*(a*a*(5*z+2))-16*(a*(5*z+2))-96*a-256*u-4*z-60 -> 5*(5*z+2)<a -> 15*A<=480*(16*(a*a*a*a)))%Z.
Proof.
 intros Ha Hu Hz HA H. set (Y:=(5*z+2)%Z) in *.
 assert (P2:(0<a*a)%Z) by nia. assert (P3:(0<a*a*a)%Z) by (apply Z.mul_pos_pos;lia).
 assert (H1:(a*a*a*(5*Y+1)<=a*a*a*a)%Z) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (H2:(a*a*(5*Y)<=a*a*a)%Z) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (H3:(0<=a*Y)%Z) by (apply Z.mul_nonneg_nonneg;lia).
 replace (a*a*a*(5*Y+1))%Z with (5*(a*a*a*Y)+a*a*a)%Z in H1 by ring.
 replace (a*a*(5*Y))%Z with (5*(a*a*Y))%Z in H2 by ring.
 set (q3:=(a*a*a*Y)%Z) in *. set (q2:=(a*a*Y)%Z) in *. set (q1:=(a*Y)%Z) in *. set (d4:=(a*a*a*a)%Z) in *. set (d3:=(a*a*a)%Z) in *. clearbody q3 q2 q1 d4 d3. lia.
Qed.
(* a merge that is still enabled has room for the whole descent *)
Theorem cross_room ka i t : 3<=ka -> expOK i (2+t) -> lin3e221_blocks.enables ka i t -> (15*lin3e701_range.deficit ka i (2+t)<=480*4^Z.of_nat (PK ka))%Z.
Proof.
 intros K E (_ & C).
 destruct (lin3v04_band.deficit_Y ka i (2+t) K ltac:(lia) E) as (z & Z0 & U & H3 & ->).
 apply (lin3e134_tok.cross_Y ka K i (2+t) ltac:(lia) E) in C. rewrite Z0 in C.
 exact (room_numbers _ _ z _ (proj1 (lin3e134_tok.A_big ka K)) (lin3e134_tok.u_le ka K) U H3 ltac:(lia)).
Qed.
Definition dropBandO n o Q :=
 let ka:=level n in let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 (352*4^Z.of_nat (PK ka)<15*lin3e701_range.deficit ka (j+2) (2+S d))%Z.
Theorem drop_tail o n Fb Q (Rr:list run) s x :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S k) in let a:=trailIndexO ka o h in
 let w:=lowerGap ka j d (bigToken s x) in
 first_dateO o ka<=Q -> 2*k+12<=cntA (S n) o -> fitsK ka (pairBase ka o k+10) ->
 stopSpec ka j d MergeTwo -> dropBandO n o Q ->
 lin3e224_rear.carryData ka (indexO o Q+8) (S (S (countO o Q))) s x -> lin3e223_cycle.gates ka (indexO o Q+8) (S (S (countO o Q))) -> (2*p4 (upperP ka)<=Z.of_nat w)%Z ->
 lin3e448_cross.arrival_data ka (j+2) (S d) ->
 exists v vs g p rest Rt dst,lin3e448_cross.before_merge ka (j+2) (S d) w (restAt ka o (cntA (S n) o) (S (S k)) (Lres (S n) Fb)) (den Rr 0inf) -[tm]->+ dst /\
  (L6K ka<=v)%N /\ lin3e707_token.broad ka v /\
  lin3xu9_route.dropsRear ka vs g p rest Rt Rr /\
  tailAtO o n (Lres (S n) Fb) h a (S d) v (lin3e20_zone.trailRuns (vs++[g]) Rt) dst.
Proof.
 intros ka k j d h a w L Room2 F Test Band C A Bound Data.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 pose proof (index_line o Q) as Id.
 pose proof Test as (One & Two & NoPay).
 destruct (lin3xh4_ser.series_shortO2 o n Q (L6K ka) L Room2 Two NoPay (N.le_refl _))
  as ((_ & _ & _ & Ei) & (A4 & X & Ex & P2) & (V2 & V1 & Cap)).
 cbv zeta in Ei,A4,X,Ex,P2,V2,V1,Cap. fold ka k j d in Ei,A4,X,Ex,P2,V2,V1,Cap. fold h in Ei,A4,X,Ex,P2. fold a in Ei,A4,X,Ex,P2.
 assert (Ea:a<=pairBase ka o k+10).
 { pose proof L as L'. apply correct_dateO in L'. unfold a,trailIndexO,pairBase,h,firstIndex,k,pairsO,i0K in *.
   pose proof (Nat.Div0.mul_div_le ka 2). (clear - A4 Ei H K L' Og X j ka; lia). }
 set (left:=restAt ka o (cntA (S n) o) (S (S k)) (Lres (S n) Fb)) in *.
 pose proof (gap_two ka _ _ j d s x K One eq_refl eq_refl C A Bound) as Gs. fold w in Gs.
 pose proof (cross_room ka (j+2) (S d) K ltac:(rewrite <-Ei;exact Ex) Two) as Hi.
 destruct (lin3xu9_lift.base_drops ka (j+2) (S d) K V2 Data (conj Band Hi) left w Rr Gs)
   as (jj & J1 & v & vs & g & p & rest & Rt & Bs & Lv & Pay & Bv & Rear & HB & Gap & Path).
 pose proof (lin3e704_hidden.hidden_trail ka (pairBase ka o k+10) a (S d) v (lin3e20_zone.trailRuns (vs++[g]) Rt)
    left Bs (g+2)%N Rt K F ltac:((clear - A4 Ea a k ka; lia)) ltac:(clear - d;lia)) as Start.
 cbv zeta in Start. rewrite Ei in Start.
 specialize (Start V1 Cap HB ltac:(clear;lia) ltac:(replace (g+2-2)%N with g by (clear;lia);exact Gap)).
 assert (N:2*h+4<=cntA (S n) o) by (unfold h;(clear - Room2 k; lia)).
 assert (Pos:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;(first [clear - ka; lia | clear; lia | lia])).
 assert (Price:(2^pK ka<=1280*Yq ka (i0K ka+(a-2)) (2+S d))%Z) by lia.
 assert (Fits:headFitsO o n h (S d)).
 { unfold headFitsO. fold ka.
   set (m:=S n) in *. set (u:=turnsLeftO o m h) in *.
   assert (M:m+3=ka) by (unfold m,ka,level;(clear;lia)).
   destruct (turns_specO o m h N) as (U & Lc). fold u in U,Lc.
   set (i:=i0K ka+(a-2)) in *.
   assert (Z0:cntA m o+origin o=i0K ka+a+2*u+leftCountO o m) by (unfold firstIndex in X;(clear - A4 Lc X a h ka m u; lia)).
   pose proof (align_lastO o m i u ltac:(unfold i;(clear - A4 Z0 a ka m u; lia))) as Al. rewrite M in Al.
   destruct (seed_casesO o m) as (B & D). rewrite M in D.
   destruct u as [|v0];[(clear - U d ka m; lia)|]. replace (S v0-1) with v0 by (clear - A4 a; lia).
   apply slack_room. unfold firstCount.
   exact (lin3e705_price.count_room ka i (S d) _ _ v0 B D ltac:((clear - d; lia)) Ex Al P2). }
 destruct (finish_crossO o n (Lres (S n) Fb) h a (S d) v _ _ A4 ltac:(clear - d;lia) X N Ex Price Fits Pay Start)
   as (dst & Run & End).
 exists v. exists vs. exists g. exists p. exists rest. exists Rt. exists dst. split;[exact (progress_evstep_trans _ _ _ _ Path Run)|].
 split;[exact Pay|]. split;[exact Bv|]. split;[exact Rear|exact End].
Qed.
Theorem tail_drop_line o n Fb Q (Rr:list run) c :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S k) in let a:=trailIndexO ka o h in
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA (S n) o -> 2*k+12<=cntA (S n) o ->
 fitsK ka (pairBase ka o k+10) ->
 stopSpec ka j d MergeTwo -> dropBandO n o Q ->
 lin3i39_tail.beforeShiftO o n Fb Q (den Rr 0inf) c ->
 exists v vs g p rest Rt dst,c -[tm]->+ dst /\
  (L6K ka<=v)%N /\ lin3e707_token.broad ka v /\
  lin3xu9_route.dropsRear ka vs g p rest Rt Rr /\
  tailAtO o n (Lres (S n) Fb) h a (S d) v (lin3e20_zone.trailRuns (vs++[g]) Rt) dst.
Proof.
 intros ka k j d h a L Count Room2 F Test Band (A & s & x & Bs & a0 & R0 & C & G & Ge & Gap & ->).
 fold ka in A,C.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 destruct (next_date o Q) as (Nk & Ni & Nt).
 pose proof (index_line o Q) as Id.
 assert (H0:i0K ka+4<=firstIndex o k).
 { pose proof L as L'. apply correct_dateO in L'. unfold firstIndex,k,pairsO,i0K.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 rewrite Nk in Count. fold k in Count.
 pose proof Test as (One & Two & NoPay).
 rewrite <- (lin3e13_turn.rs_tl0_rep (N.to_nat (a0-2)) _) in Gap.
 assert (Ej:nextEight (indexO o Q+8)=firstIndex o k).
 { unfold relayIndex in Id. unfold nextEight,k. lia. }
 destruct (place_first n o k _ (indexO o Q+8) (S (S (countO o Q))) (Lres (S n) Fb) (den R0 0inf)
    s x (repeat Tp (S (N.to_nat (a0-2)))) Bs _
    H0 ltac:(unfold nextEight in Ej;(clear - Ej k;lia)) Count F (le_n _) A One C eq_refl G Gap) as (Bound & mid & Move & Placed).
 fold ka j d in Bound,Placed,Move.
 set (w:=lowerGap ka j d (bigToken s x)) in *.
 destruct (run_after_first n o k _ d w (Lres (S n) Fb) (den Rr 0inf) mid MergeTwo ltac:(fold ka;lia) Count F (le_n _)
   ltac:(fold ka;rewrite <-Ej;exact Test) ltac:(fold ka;rewrite <-Ej;exact One) Bound Placed) as (mid2 & Move2 & After).
 cbv beta iota zeta delta [afterFirst] in After. fold ka in After. rewrite <-Ej in After. fold j w in After.
 destruct After as (Data & ->).
 destruct (drop_tail o n Fb Q Rr s x L Room2 F Test Band C A Bound Data) as (v & vs & g & p & rest & Rt & dst & Path & Q0).
 exists v. exists vs. exists g. exists p. exists rest. exists Rt. exists dst. split;[|exact Q0].
 { refine (progress_trans _ _ _ _ (progress_evstep_trans _ _ _ _ _ Move2) Path).
   unfold Walk,freeLeftO. fold ka. rewrite (proj2 (Nat.ltb_ge _ _) L).
   unfold lin3w_wipe.CHr in Move.
   pose proof (lin3r_round.rs_repP (S (N.to_nat (a0-2))) [] (den R0 0inf)) as U.
   rewrite app_nil_r in U. rewrite U in Move.
   replace (N.to_nat a0) with (S (S (N.to_nat (a0-2)))) by lia.
   replace (S (S (S (S (countO o Q))))) with (twoExtra (S (S (countO o Q)))) by (unfold twoExtra;lia).
   exact Move. }
Qed.
(* the same from the pair site of the pinch, the fold and the child; r = the older markers and the rear behind them *)
Theorem tail_drop_pair n q rear c :
 let ka:=level n in let k:=18+4*q in let j:=firstIndex false k in let d:=3+2*(q+2) in
 let h:=S (S k) in let a:=trailIndexO ka false h in
 6<=ka -> q=lin3e699_guard.lastTurn ka -> stopSpec ka (20+8*(q+2)) (3+2*(q+2)) MergeTwo ->
 (352*4^Z.of_nat (PK ka)<15*lin3e701_range.deficit ka (j+2) (2+S d))%Z ->
 lin3e787_pair.pairSite n q rear MergeTwo c ->
 exists v vs g p rest Rt dst,c -[tm]->+ dst /\
  (L6K ka<=v)%N /\ lin3e707_token.broad ka v /\
  lin3xu9_route.dropsRear ka vs g p rest Rt (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps ka q) rear) /\
  tailAtO false n (Lres (S n) (lin3e91_chain.Fb1R (S n))) h a (S d) v (lin3e20_zone.trailRuns (vs++[g]) Rt) dst.
Proof.
 intros ka k j d h a K7 Eq Test Band (A & s & x & C & Bound & After). fold ka in A,C,Bound,After.
 pose proof (lin3e700_space.room_to_cross n K7) as Room. fold ka in Room. rewrite <-Eq in Room.
 pose proof (lin3f01_site.last_room n K7) as Cnt. fold ka in Cnt. rewrite <-Eq in Cnt.
 destruct (lin3f01_site.turn_facts n q Room) as (K & J & _ & _ & F & _). fold ka in K,J,F.
 pose proof (proj1 Room) as L. fold ka in L.
 cbv beta iota zeta delta [afterFirst] in After. fold ka in After. destruct After as (Data & ->).
 assert (Ej:nextEight (indexO false q+8)=j) by (unfold nextEight,indexO,j,k,firstIndex;cbn [origin];lia).
 assert (Ed:twoExtra (S (S (countO false q)))=d) by (unfold twoExtra,countO,d;cbn [origin];lia).
 assert (Ej2:20+8*(q+2)=j) by (unfold j,k,firstIndex;cbn [origin];lia).
 fold d in Test. rewrite Ej2 in Test.
 pose proof (drop_tail false n (lin3e91_chain.Fb1R (S n)) q (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps ka q) rear) s x) as W.
 cbv zeta in W. unfold dropBandO in W. cbv zeta in W. fold ka in W. rewrite Ej,Ed in W.
 exact (W ltac:(exact L) Cnt F Test Band C A Bound Data).
Qed.
End lin3xu9_site.

Module lin3xu9_two.
(* The stop CrossTwo whose closing gap takes the cascade (480 X < 15 A, R from 4.69519 to 5; the sixth label of every such stop is the lean gap 6 LpN P), for both origins of the pairs.
   two_tail : from the slot behind the crossing; two_line : from the line's shift; two_pair : from the pair site of the three other routes (any rear).
   Same conclusion as lin3xu9_site.drop_tail, so every reading of a MergeTwo stop serves CrossTwo unchanged.
   series_high : the trail behind it is whole. *)
Import lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3m2_ahalf lin3e13_turn lin3e20_asc lin3e93_sweep lin3h05_origin lin3h07_shift lin3e787_stop
 lin3e787_first lin3e787_after lin3e221_loop lin3e223_place lin3e223_token lin3e227_relay lin3h94_tail lin3e137_cnt lin3e326_tokens lin3e35_kap
 lin3e83_law lin3e92_inv lin3e92_crossz lin3e36_res lin3e96_ind lin3e368_origin lin3e37_lean lin3f01_tight lin3e221_place lin3e224_rear lin3e223_cycle
 lin3e35_hcr lin3e21_res lin3e36_deb lin3e36_resK lin3e451_pairs lin3e26_step lin3e30_gen lin3e108_l1s lin3f01_enter.
Local Opaque lin3e525_bridge.freeAt upperP freeAtO lin3xu9_band.high_window.
Lemma rest_split ka o N h a l : 3<=ka -> firstIndex o h=i0K ka+a -> 2*h+2<=N ->
 restAt ka o N h l=resS26 (restAt ka o N (S h) l) (chks (P0K ka) (dK ka) (G0K ka) a 1).
Proof.
 intros K X H. unfold restAt. rewrite X. replace (N-2*h) with (2*1+(N-2*S h)) by lia. rewrite (pair_suffix ka l 1 a (N-2*S h) K).
 replace (firstIndex o (S h)) with (i0K ka+(a+2*1)) by (unfold firstIndex in *;lia). reflexivity.
Qed.
Definition twoBand ka i t := (19208*Yq ka i t<=4091*2^pK ka)%Z.
(* what the two enabled tests of the stop say about the index two on *)
Lemma high_gate ka j d : 3<=ka -> lin3e224_class.largeExp ka j d -> ~lin3e221_blocks.enables ka (j+2) (S d) -> twoBand ka (j+2) (2+S d) ->
 (2^pK ka<=5*Yq ka (j+2) (2+S d))%Z /\ (capK ka<=tokJ ka (j+2) (S d+1))%Z.
Proof.
 intros K Lg Bad Bd. pose proof (lin3e308_test.four_valid _ _ _ Lg) as V. unfold twoBand in Bd.
 pose proof (V (j+2) (S d) ltac:(lia)) as V2.
 assert (Ex:expOK (j+2) (2+S d)) by (unfold lin3e224_class.largeExp in Lg;unfold expOK;lia).
 split.
 - pose proof (lin3e787_stop.crossing_amount ka (j+2) (S d) K V2) as C. unfold lin3e308_gate.amount in C.
   destruct (Z_lt_le_dec (5*Yq ka (j+2) (2+S d)) (2^pK ka)) as [L|L];[exfalso;exact (Bad (proj2 C L))|exact L].
 - unfold lin3e224_class.largeExp in Lg.
   pose proof (lin3e134_tok.Yq_j1 ka K (j+2) (2+d) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as J1. replace (S (2+d)) with (2+S d) in J1 by lia.
   pose proof (lin3e92_inv.Yq_pos ka K (j+2) (2+S d) ltac:(lia) Ex) as Y0.
   apply (proj2 (lin3e134_tok.cross_Y ka K (j+2) (S d+1) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia))).
   replace (S d+1) with (2+d) by lia. lia.
Qed.
(* the trail behind a crossing or a merge whose next index pays *)
Theorem series_high o n Q g :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S k) in let t:=S d in let a:=trailIndexO ka o h in let u:=turnsLeftO o m h in let i:=i0K ka+(a-2) in
 first_dateO o ka<=Q -> 2*k+12<=cntA m o ->
 (2^pK ka<=160*Yq ka (j+2) (2+t))%Z -> (capK ka<=tokJ ka (j+2) (t+1))%Z -> (L6K ka<=g)%N ->
 (lin3f11_walk.seriesW ka g t (tailSeedO o m+1) u (trlO ka i t g [] (lin3h94_fold.finalPlanO o n h)) /\
  1<=u /\ 2*t+2*u<=cntA m o+2 /\ i=j+2) /\
 (4<=a /\ firstIndex o h=i0K ka+a /\ expOK i (2+t) /\ headFitsO o n h t).
Proof.
 intros ka m k j d h t a u i L Room2 P2 C Pay.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];(clear; lia)).
 assert (Facts:4<=a /\ firstIndex o h=i0K ka+a /\ i=j+2 /\ 2*t<=firstIndex o h+2).
 { apply correct_dateO in L.
   unfold i,a,t,trailIndexO,pairBase,firstIndex,h,k,pairsO,j,nextEight,indexO,i0K,d,twoExtra,countO.
   pose proof (Nat.Div0.mul_div_le ka 2). (clear - H L Og ka; lia). }
 destruct Facts as (A4 & X & Ei & Td).
 assert (Lg:lin3e224_class.largeExp ka j d).
 { apply correct_dateO in L. unfold lin3e224_class.largeExp,j,d,nextEight,twoExtra,indexO,countO. lia. }
 unfold lin3e224_class.largeExp in Lg.
 assert (Ex:expOK i (2+t)) by (unfold expOK,t;lia).
 rewrite <-Ei in P2,C.
 assert (Pos:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 assert (N:2*h+4<=cntA m o) by (unfold h;lia).
 assert (M:m+3=ka) by (unfold m,ka,level;lia).
 destruct (turns_specO o m h N) as (U & Lc). fold u in U,Lc.
 assert (Z:cntA m o+origin o=i0K ka+a+2*u+leftCountO o m) by (unfold firstIndex in X;(clear - A4 Lc X a h ka m u;lia)).
 pose proof (align_lastO o m i u ltac:(unfold i;lia)) as H. rewrite M in H.
 destruct (seed_casesO o m) as (B & D). rewrite M in D.
 assert (Fits:headFitsO o n h t).
 { unfold headFitsO. fold ka m u. destruct u as [|v0];[(clear - U ka m t; lia)|]. replace (S v0-1) with v0 by (clear - A4 a;lia).
   apply lin3f01_tight.slack_room. unfold lin3f01_tight.firstCount.
   exact (lin3e705_price.count_room ka i t _ _ v0 B D ltac:(unfold t;lia) Ex H P2). }
 split;[|exact (conj A4 (conj X (conj Ex Fits)))].
 split;[|split;[exact U|split;[unfold firstIndex in *;lia|exact Ei]]].
 unfold lin3h94_fold.finalPlanO. fold m ka u.
 destruct u as [|v] eqn:Eu;[(clear - U i ka m t;lia)|]. replace (S v-1) with v by (clear - A4 a;lia).
 assert (Tight:(2^pK ka<=1280*Yq ka i (2+t))%Z) by lia.
 pose proof (lin3f01_tight.count_tight ka i t _ _ v B D Ex H Tight) as Ct.
 assert (Sl:lin3f01_tight.firstCount ka (tailOffsetO o m) (tailSeedO o m) v+2<=t).
 { unfold lin3f01_tight.firstCount. exact (lin3e705_price.count_room ka i t _ _ v B D ltac:(unfold t;(clear - d;lia)) Ex H P2). }
 assert (Ex1:expOK i (t+1)) by (unfold expOK in *;lia).
 exact (lin3f11_trail.plan_seriesW ka _ _ v i t g K B D Ct (or_introl Sl) H Ex1 Pay C).
Qed.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn lin3i38_kept.cutFields lin3b1_jump.LpN lin3e93_sweep.p4
 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e573_land.hitAt lin3e580_sound.allGate lin3e573_order.capital lin3e9_inv.mZ
 lin3e516_order.odd_at lin3e38_lvl.PL lin3e570_row.rowFund lin3e270_range.span lin3e584_row.profile.
Theorem two_tail o n Fb Q (Rr:list run) s x c :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S k) in let a:=trailIndexO ka o h in
 let w:=lowerGap ka j d (bigToken s x) in
 first_dateO o ka<=Q -> 2*k+12<=cntA (S n) o -> fitsK ka (pairBase ka o k+10) ->
 lin3e787_stop.stopSpec ka j d lin3e787_stop.CrossTwo -> twoBand ka (j+2) (2+S d) ->
 lin3e224_rear.carryData ka (indexO o Q+8) (S (S (countO o Q))) s x -> lin3e223_cycle.gates ka (indexO o Q+8) (S (S (countO o Q))) -> (2*p4 (upperP ka)<=Z.of_nat w)%Z ->
 slot n o (S k) (S d) (Placed w) (Lres (S n) Fb) (den Rr 0inf) c ->
 exists vs g p rest Rt dst,c -[tm]->+ dst /\ 2<=length vs+1 /\
  lin3xu9_route.dropsRear ka vs g p rest Rt Rr /\
  tailAtO o n (Lres (S n) Fb) h a (S d) (L6K ka) (lin3e20_zone.trailRuns (vs++[g]) Rt) dst.
Proof.
 intros ka k j d h a w L Room2 F (One & Bad) Band C A Bound Sl.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 assert (Lg:lin3e224_class.largeExp ka j d).
 { pose proof L as L'. apply correct_dateO in L'. unfold lin3e224_class.largeExp,j,d,nextEight,twoExtra,indexO,countO. lia. }
 destruct (high_gate ka j d K Lg Bad Band) as (P5 & Cap).
 pose proof (lin3e308_test.four_valid _ _ _ Lg) as V.
 assert (Pos:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 destruct (series_high o n Q (L6K ka) L Room2 ltac:(fold ka j d;lia) Cap (N.le_refl _)) as ((_ & _ & _ & Ei) & (A4 & X & Ex & Fits)).
 fold ka k j d in Ei,A4,X,Ex,Fits. fold h in Ei,A4,X,Ex,Fits. fold a in Ei,A4,X,Ex.
 set (a1:=trailIndexO ka o (S k)).
 assert (Fa:i0K ka+4<=firstIndex o (S k) /\ 4<=a1 /\ firstIndex o (S k)=i0K ka+a1 /\ i0K ka+(a1-2)=j /\ a1+2=a /\ a1<=pairBase ka o k+10 /\ a1+2<=pairBase ka o k+10+1).
 { pose proof L as L'. apply correct_dateO in L'. unfold a1,a,trailIndexO,pairBase,h,firstIndex,k,pairsO,j,nextEight,indexO,i0K.
   pose proof (Nat.Div0.mul_div_le ka 2). (clear - H L' Og ka; lia). }
 destruct Fa as (I1 & A1 & X1 & E1 & Ea & Fn & Fn1).
 assert (V1:valOKh ka (i0K ka+(a1-2)) (S d+1)) by (rewrite E1;replace (S d+1) with (2+d) by (clear - d;lia);apply V;(clear - d j;lia)).
 destruct (placed_trailO o n (S k) (S d) w (Lres (S n) Fb) Rr c (pairBase ka o k+10) I1 F Fn ltac:(lia) V1 Sl) as (_ & Start).
 fold ka a1 in Start.
 assert (Hc:2*S k+2<=cntA (S n) o) by lia.
 rewrite (rest_split ka o _ (S k) a1 _ K X1 Hc) in Start. fold h in Start.
 rewrite lin3f12_gap.six_gap in Start.
 assert (E6:L6K ka=(6*lin3b1_jump.LpN (PK ka))%N) by (rewrite <-lin3e0_fastphi.LpF_eq;reflexivity).
 rewrite E6 in Start.
 (* the numbers *)
 assert (Ex2:expOK (j+2) (2+S d)) by (rewrite <-Ei;exact Ex).
 destruct (lin3xu9_band.high_window ka (j+2) (2+S d) K ltac:(lia) Ex2 Band P5) as (Lo & Up & i0 & I2 & Str).
 pose proof (lin3xu9_site.gap_two ka _ _ j d s x K One eq_refl eq_refl C A Bound) as Gs. fold w in Gs.
 replace (2+S d) with (d+3) in Lo,Up,Str,Ex2 by (clear - d; lia). rewrite <-E1 in Lo,Up,Str,Cap.
 assert (Exi:expOK (i0K ka+(a1-2)) (S d+1)) by (rewrite E1;unfold expOK in *;(clear - A1 A4 E1 Ex2 a a1 d j ka; lia)).
 assert (V2:valOKh ka (i0K ka+(a1-2)+2) (d+3)) by (rewrite E1;replace (d+3) with (2+S d) by (clear - d; lia);apply V;(clear - d j; lia)).
 replace (S d+1) with (d+2) in Cap by (clear - d; lia).
 destruct (lin3xu9_hstep.high_step ka (pairBase ka o k+10) K F i0 a1 d w Rr _ c A1 Fn1 ltac:(unfold d,twoExtra;lia) Exi Cap V2 Lo Up ltac:(clear - I2 K;pose proof (lin3xu9_lift.drops_h ka K) as Dh;unfold PK in Dh;lia) Str (lin3xu9_lift.gap_wide ka w K Gs) Start)
   as (vs & g & p & rest & Rt & c1 & Run1 & Lv & Rear & At1).
 rewrite Ea in At1. replace (d+1) with (S d) in At1 by (clear - d; lia).
 assert (N:2*h+4<=cntA (S n) o) by (unfold h;(clear - Room2 k; lia)).
 assert (Price:(2^pK ka<=1280*Yq ka (i0K ka+(a-2)) (2+S d))%Z) by (rewrite Ei;(clear - A1 A4 P5 Pos a a1 d j ka; lia)).
 destruct (finish_crossO o n (Lres (S n) Fb) h a (S d) (L6K ka) _ _ A4 ltac:(lia) X N Ex Price Fits (N.le_refl _) At1) as (dst & Run & End).
 exists vs. exists g. exists p. exists rest. exists Rt. exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run1 Run)|].
 split;[(clear - A1 A4 Lv a a1; lia)|]. split;[exact Rear|exact End].
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn lin3i38_kept.cutFields lin3b1_jump.LpN lin3e93_sweep.p4
 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e573_land.hitAt lin3e580_sound.allGate lin3e573_order.capital lin3e9_inv.mZ
 lin3e516_order.odd_at lin3e38_lvl.PL lin3e570_row.rowFund lin3e270_range.span lin3e584_row.profile.
Theorem two_line o n Fb Q (Rr:list run) c :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S k) in let a:=trailIndexO ka o h in
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA (S n) o -> 2*k+12<=cntA (S n) o -> fitsK ka (pairBase ka o k+10) ->
 lin3e787_stop.stopSpec ka j d lin3e787_stop.CrossTwo -> twoBand ka (j+2) (2+S d) ->
 lin3i39_tail.beforeShiftO o n Fb Q (den Rr 0inf) c ->
 exists vs g p rest Rt dst,c -[tm]->+ dst /\ 2<=length vs+1 /\
  lin3xu9_route.dropsRear ka vs g p rest Rt Rr /\
  tailAtO o n (Lres (S n) Fb) h a (S d) (L6K ka) (lin3e20_zone.trailRuns (vs++[g]) Rt) dst.
Proof.
 intros ka k j d h a L Count Room2 F Test Band Bs.
 destruct (lin3v20_cross2.cross_shift o n Fb Q Rr c L Count F (proj1 Test) Bs) as (c0 & Run & (A & s & x & C & Bound & Sl)).
 destruct (two_tail o n Fb Q Rr s x c0 L Room2 F Test Band C A Bound Sl) as (vs & g & p & rest & Rt & dst & Run2 & Q0).
 exists vs. exists g. exists p. exists rest. exists Rt. exists dst. split;[exact (progress_trans _ _ _ _ Run Run2)|exact Q0].
Qed.
Theorem two_pair n q rear c :
 let ka:=level n in let k:=18+4*q in let j:=firstIndex false k in let d:=3+2*(q+2) in
 let h:=S (S k) in let a:=trailIndexO ka false h in
 6<=ka -> q=lin3e699_guard.lastTurn ka -> lin3e787_stop.stopSpec ka (20+8*(q+2)) (3+2*(q+2)) lin3e787_stop.CrossTwo -> twoBand ka (j+2) (2+S d) ->
 lin3e787_pair.pairSite n q rear lin3e787_stop.CrossTwo c ->
 exists vs g p rest Rt dst,c -[tm]->+ dst /\ 2<=length vs+1 /\
  lin3xu9_route.dropsRear ka vs g p rest Rt (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps ka q) rear) /\
  tailAtO false n (Lres (S n) (lin3e91_chain.Fb1R (S n))) h a (S d) (L6K ka) (lin3e20_zone.trailRuns (vs++[g]) Rt) dst.
Proof.
 intros ka k j d h a K7 Eq Test Band (A & s & x & C & Bound & After). fold ka in A,C,Bound,After.
 pose proof (lin3e700_space.room_to_cross n K7) as Room. fold ka in Room. rewrite <-Eq in Room.
 pose proof (lin3f01_site.last_room n K7) as Cnt. fold ka in Cnt. rewrite <-Eq in Cnt.
 destruct (lin3f01_site.turn_facts n q Room) as (K & J & _ & _ & F & _). fold ka in K,J,F.
 pose proof (proj1 Room) as L. fold ka in L.
 cbv beta iota zeta delta [lin3e787_after.afterFirst] in After. fold ka in After.
 assert (Ej:nextEight (indexO false q+8)=j) by (unfold nextEight,indexO,j,k,firstIndex;cbn [origin];lia).
 assert (Ed:twoExtra (S (S (countO false q)))=d) by (unfold twoExtra,countO,d;cbn [origin];lia).
 assert (Ej2:20+8*(q+2)=j) by (unfold j,k,firstIndex;cbn [origin];lia).
 fold d in Test. rewrite Ej2 in Test.
 pose proof (two_tail false n (lin3e91_chain.Fb1R (S n)) q (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps ka q) rear) s x c) as W.
 cbv zeta in W. fold ka in W. rewrite Ej,Ed in W.
 exact (W ltac:(exact L) Cnt F Test Band C A Bound After).
Qed.
(* The two stops together: 352 X < 15 A <= 511.17 X, i.e. R from 4.69519 to 6.818, no seam at R = 5 *)
Definition dropStop ka j d :=
 lin3e787_stop.stopSpec ka j d lin3e787_stop.MergeTwo /\ (352*4^Z.of_nat (PK ka)<15*lin3e701_range.deficit ka (j+2) (2+S d))%Z \/
 lin3e787_stop.stopSpec ka j d lin3e787_stop.CrossTwo /\ twoBand ka (j+2) (2+S d).
Lemma lean_broad ka : 6<=ka -> lin3e707_token.broad ka (L6K ka).
Proof.
 intro K. pose proof (lin3e38_sz.regP ka ltac:(lia)) as Rg. pose proof (lin3e38_sz.L_A _ Rg) as LA. pose proof (p4_eq (PK ka)) as Ep. pose proof (p4_eq (P0K ka)) as Eo.
 assert (E:Z.of_N (L6K ka)=(6*Z.of_N (LpN (PK ka)))%Z) by (rewrite lin3e0_fastphi.LpF_eq;lia).
 pose proof (Z.pow_le_mono_r 4 (Z.of_nat (P0K ka)) (Z.of_nat (PK ka)) ltac:(lia) ltac:(unfold PK;lia)) as Mo.
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (P0K ka)) ltac:(lia) ltac:(lia)) as Po.
 unfold lin3e707_token.broad. rewrite E,?Ep,?Eo. lia.
Qed.
Theorem any_line n Fb Q (Rr:list run) c : let o:=true in
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S k) in let a:=trailIndexO ka o h in
 6<=ka -> first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA (S n) o -> 2*k+12<=cntA (S n) o -> fitsK ka (pairBase ka o k+10) ->
 dropStop ka j d -> lin3i39_tail.beforeShiftO o n Fb Q (den Rr 0inf) c ->
 exists v vs g p rest Rt dst,c -[tm]->+ dst /\ (L6K ka<=v)%N /\ lin3e707_token.broad ka v /\
  lin3xu9_route.dropsRear ka vs g p rest Rt Rr /\
  tailAtO o n (Lres (S n) Fb) h a (S d) v (lin3e20_zone.trailRuns (vs++[g]) Rt) dst.
Proof.
 intros o ka k j d h a K7 L Count Room2 F [(Test & Band)|(Test & Band)] Bs.
 - exact (lin3xu9_site.tail_drop_line o n Fb Q Rr c L Count Room2 F Test Band Bs).
 - destruct (two_line o n Fb Q Rr c L Count Room2 F Test Band Bs) as (vs & g & p & rest & Rt & dst & Run & _ & Rear & At).
   exists (L6K ka). exists vs. exists g. exists p. exists rest. exists Rt. exists dst. split;[exact Run|]. split;[apply N.le_refl|]. split;[exact (lean_broad ka K7)|exact (conj Rear At)].
Qed.
Definition dropChoice ka q := let j:=20+8*(q+2) in let d:=3+2*(q+2) in
 lin3e787_stop.chooseStop ka q=lin3e787_stop.MergeTwo /\ (352*4^Z.of_nat (PK ka)<15*lin3e701_range.deficit ka (j+2) (2+S d))%Z \/
 lin3e787_stop.chooseStop ka q=lin3e787_stop.CrossTwo /\ twoBand ka (j+2) (2+S d).
Lemma choice_stop ka q : 6<=ka -> lin3e699_guard.lastTurn ka=q -> dropChoice ka q -> dropStop ka (20+8*(q+2)) (3+2*(q+2)).
Proof.
 intros K Q D. pose proof (lin3e787_stop.stop_exact ka q K Q) as E. destruct D as [(Em & B)|(Em & B)];rewrite Em in E;[left|right];exact (conj E B).
Qed.
Theorem any_site n rear c :
 let ka:=level n in let q:=lin3e699_guard.lastTurn ka in let k:=18+4*q in let j:=20+8*(q+2) in let d:=3+2*(q+2) in
 let h:=S (S k) in let a:=trailIndexO ka false h in
 6<=ka -> dropChoice ka q -> lin3xs4_stop.siteR n rear c ->
 exists v vs g p rest Rt dst,c -[tm]->+ dst /\ (L6K ka<=v)%N /\ lin3e707_token.broad ka v /\
  lin3xu9_route.dropsRear ka vs g p rest Rt (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps ka q) rear) /\
  tailAtO false n (Lres (S n) (lin3e91_chain.Fb1R (S n))) h a (S d) v (lin3e20_zone.trailRuns (vs++[g]) Rt) dst.
Proof.
 intros ka q k j d h a K7 Ds (Test0 & Site). fold ka q in Test0,Site. fold j d in Test0.
 assert (Ej:firstIndex false k=j) by (unfold firstIndex,k,j;cbn [origin];lia).
 unfold dropChoice in Ds. cbv zeta in Ds. fold j d in Ds.
 destruct Ds as [(Em & Band)|(Em & Band)];rewrite Em in Test0,Site;rewrite <-Ej in Band.
 - exact (lin3xu9_site.tail_drop_pair n q rear c K7 eq_refl Test0 Band Site).
 - destruct (two_pair n q rear c K7 eq_refl Test0 Band Site) as (vs & g & p & rest & Rt & dst & Run & _ & Rear & At).
   exists (L6K ka). exists vs. exists g. exists p. exists rest. exists Rt. exists dst. split;[exact Run|]. split;[apply N.le_refl|]. split;[exact (lean_broad ka K7)|exact (conj Rear At)].
Qed.
(* the reading, any route *)
Theorem any_drops o n (RT:lin3xt6_route.Route o n) Fb Q v vs g p rest R Rr :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S k) in let a:=trailIndexO ka o h in let u:=turnsLeftO o (S n) h in
 first_dateO o ka<=Q -> 2*k+12<=cntA (S n) o -> dropStop ka j d -> 4<=u ->
 (L6K ka<=v)%N -> lin3e707_token.broad ka v -> lin3xu9_route.dropsRear ka vs g p rest R Rr ->
 lin3xt6_route.rt_land RT Fb h a (S d) v (lin3e20_zone.trailRuns (vs++[g]) R) (lin3xu9_route.dropsP RT u (S d)) Rr.
Proof.
 intros ka k j d h a u L Room2 [(Test & _)|((_ & Bad) & Band)] U4 Pay Bv Rear.
 - exact (lin3xu9_route.merge_drops o n RT Fb Q v vs g p rest R Rr L Room2 Test U4 Pay Bv Rear).
 - assert (K:3<=ka) by (unfold ka,level;lia).
   assert (Lg:lin3e224_class.largeExp ka j d).
   { pose proof L as L'. apply correct_dateO in L'. unfold lin3e224_class.largeExp,j,d,nextEight,twoExtra,indexO,countO. destruct o;cbn [origin] in *;lia. }
   destruct (high_gate ka j d K Lg Bad Band) as (P5 & Cap).
   assert (Pos:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
   destruct (series_high o n Q v L Room2 ltac:(fold ka j d;lia) Cap Pay) as ((Ser & _ & Sm & _) & (A4 & Xa & _ & _)).
   cbv zeta in Ser,Sm,A4,Xa. fold ka k j d in Ser,Sm,A4,Xa. fold h in Ser,Sm,A4,Xa. fold a u in Ser,Sm,A4,Xa.
   pose proof (lin3h96_series.count_smallO o n) as Cs. fold ka in Cs.
   exact (lin3xu9_route.drops_route o n RT Fb h a (S d) v vs g p rest R Rr A4 Xa ltac:(unfold h;clear - Room2;lia) Ser ltac:(fold u;fold ka;clear - Sm Cs U4;lia) ltac:(fold ka;clear - Sm Cs U4;lia) Bv Rear).
Qed.
End lin3xu9_two.

Module lin3xv3_cross.
(* A crossing in the six-gap that takes the cascade, for any slot (origin o, height h, count t) and any gap w behind the train from 256 X^2 cells on.
   cross_series: the trail one turn later is whole (lin3f11_walk.seriesW). *)
Import lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3m2_ahalf lin3e13_turn lin3e20_asc lin3e93_sweep lin3h05_origin lin3h07_shift lin3e787_stop
 lin3e787_first lin3e787_after lin3e221_loop lin3e223_place lin3e223_token lin3e227_relay lin3h94_tail lin3e137_cnt lin3e326_tokens lin3e35_kap
 lin3e83_law lin3e92_inv lin3e92_crossz lin3e36_res lin3e96_ind lin3e368_origin lin3e37_lean lin3f01_tight lin3e221_place lin3e224_rear lin3e223_cycle
 lin3e35_hcr lin3e21_res lin3e36_deb lin3e36_resK lin3e451_pairs lin3e26_step lin3e30_gen lin3e108_l1s lin3f01_enter lin3xv3_num lin3xu9_two.
Local Opaque lin3e525_bridge.freeAt upperP freeAtO lin3xu9_band.high_window.
Theorem cross_series o n h t g :
 let ka:=level n in let m:=S n in let a:=trailIndexO ka o h in let u:=turnsLeftO o m h in let i:=i0K ka+(a-2) in
 4<=a -> firstIndex o h=i0K ka+a -> 2*h+4<=cntA m o -> 3<=t -> expOK i (2+t) ->
 (2^pK ka<=160*Yq ka i (2+t))%Z -> (capK ka<=tokJ ka i (t+1))%Z -> (L6K ka<=g)%N ->
 lin3f11_walk.seriesW ka g t (tailSeedO o m+1) u (trlO ka i t g [] (lin3h94_fold.finalPlanO o n h)) /\ 1<=u /\ headFitsO o n h t.
Proof.
 intros ka m a u i A4 X N T3 Ex P2 C Pay.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Pos:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 assert (M:m+3=ka) by (unfold m,ka,level;lia).
 destruct (turns_specO o m h N) as (U & Lc). fold u in U,Lc.
 assert (Z:cntA m o+origin o=i0K ka+a+2*u+leftCountO o m) by (unfold firstIndex in X;lia).
 pose proof (align_lastO o m i u ltac:(unfold i;lia)) as H. rewrite M in H.
 destruct (seed_casesO o m) as (B & D). rewrite M in D.
 assert (Fits:headFitsO o n h t).
 { unfold headFitsO. fold ka m u. destruct u as [|v0];[lia|]. replace (S v0-1) with v0 by lia.
   apply lin3f01_tight.slack_room. unfold lin3f01_tight.firstCount.
   exact (lin3e705_price.count_room ka i t _ _ v0 B D ltac:(lia) Ex H P2). }
 split;[|exact (conj U Fits)].
 unfold lin3h94_fold.finalPlanO. fold m ka u.
 destruct u as [|v] eqn:Eu;[lia|]. replace (S v-1) with v by lia.
 assert (Tight:(2^pK ka<=1280*Yq ka i (2+t))%Z) by lia.
 pose proof (lin3f01_tight.count_tight ka i t _ _ v B D Ex H Tight) as Ct.
 assert (Sl:lin3f01_tight.firstCount ka (tailOffsetO o m) (tailSeedO o m) v+2<=t).
 { unfold lin3f01_tight.firstCount. exact (lin3e705_price.count_room ka i t _ _ v B D ltac:(lia) Ex H P2). }
 assert (Ex1:expOK i (t+1)) by (unfold expOK in *;lia).
 exact (lin3f11_trail.plan_seriesW ka _ _ v i t g K B D Ct (or_introl Sl) H Ex1 Pay C).
Qed.
End lin3xv3_cross.

Module lin3xv3_lsite.
(* The site law of a late CrossFour stop at depth e0 (counterpart of lin3xe0_site.tail_two_late at the CrossFour slot of lin3v09_site.tail_four_room).
   Premises: the mode, the lean unit does not fit (60 w < 13 A), and the late window lateWin at depth e0 on the head token.  Out: the late trail, the train A one marker shorter, the gap `produced`, the older word with a payable gap. *)
Import lin3e221_loop lin3r_rules lin3e20_zone lin3e712_rest lin3e37_lean lin3e137_cnt lin3e223_token lin3e223_place lin3e308_test lin3e368_origin
 lin3e36_res lin3e92_inv lin3e83_law lin3e700_space lin3e787_after lin3e787_site lin3e96_ind lin3e224_class lin3e91_chain lin3e787_stop lin3e787_pair
 lin3f01_trail lin3f01_enter lin3f01_site lin3v09_head lin3e227_relay lin3e93_sweep lin3e705_end lin3e92_crossz lin3e224_rear lin3e35_kap lin3e17_val
 lin3b1_jump lin3e774_residue lin3xd9_head lin3xd9_step lin3xd9_tail lin3e222_pair lin3e223_cycle lin3h94_tail lin3xu9_two lin3xv3_num lin3xv3_cross.
Local Opaque upperP lin3e699_guard.lastTurn lin3e787_visit.lastRear previousGaps lin3e786_switch.secondToll trainRuns olderRuns trailIndex tailAt
 headFits.
Lemma four_mode k q : chooseStop k q=CrossFour -> (5*256*1021*lin3e699_pin.measured k q<2^pK k /\ 2^pK k<=5*1021*256*1021*lin3e699_pin.measured k q)%Z.
Proof.
 unfold chooseStop. cbv zeta. set (y:=lin3e699_pin.measured k q). set (A:=(2^pK k)%Z).
 destruct (Z.leb_spec A (5*y));[discriminate|]. destruct (Z.leb_spec A (5*1021*y));[discriminate|].
 destruct (Z.leb_spec A (160*1021*y));[discriminate|]. destruct (Z.leb_spec A (5*256*1021*y));[discriminate|].
 destruct (Z.leb_spec A (5*1021*256*1021*y));[intros _;split;lia|discriminate].
Qed.
End lin3xv3_lsite.

Module lin3xw6_site.
(* The site law of a nested late CrossFour stop, any nesting depth m.
   Out: the nested late trail, train A m+1 markers shorter (shortTrainN), the gap `produced`, the older word with a payable gap. *)
(* train A without its first n markers, then the word gap w and the older rows *)
Import lin3e221_loop lin3r_rules lin3e20_zone lin3e712_rest lin3e37_lean lin3e137_cnt lin3e223_token lin3e223_place lin3e308_test lin3e368_origin
 lin3e36_res lin3e92_inv lin3e83_law lin3e700_space lin3e787_after lin3e787_site lin3e96_ind lin3e224_class lin3e91_chain lin3e787_stop lin3e787_pair
 lin3f01_trail lin3f01_enter lin3f01_site lin3v09_head lin3e227_relay lin3e93_sweep lin3e705_end lin3e92_crossz lin3e224_rear lin3e35_kap lin3e17_val
 lin3b1_jump lin3e774_residue lin3xd9_head lin3xd9_step lin3xd9_tail lin3e222_pair lin3e223_cycle lin3h94_tail lin3xu9_two lin3xv3_num lin3xv3_cross.
Local Notation tailLate := lin3xe0_trail.tailLate.
Local Notation lateObjs := lin3xe0_trail.lateObjs.
Local Notation seriesL := lin3xe0_trail.seriesL.
Local Notation fallObjE := lin3xv8_fstep.fallObjE.
Local Notation four_mode := lin3xv3_lsite.four_mode.
Local Opaque upperP lin3e699_guard.lastTurn lin3e787_visit.lastRear previousGaps lin3e786_switch.secondToll trainRuns olderRuns trailIndex tailAt
 headFits.
Definition shortTrainN k (n w:nat) (O:list lin3b2_rle.run) : list lin3b2_rle.run :=
 lin3e20_den.trainRunsN (dtsN (PK k-n)) ([(S1,12%N);(S0,1%N);(S1,2%N)]++(S0,N.of_nat w)::O).
Lemma dts_split n : forall p,n<=p -> dtsN p=firstn n (dtsN p)++dtsN (p-n).
Proof.
 induction n as [|n IH];intros p H;[cbn;rewrite Nat.sub_0_r;reflexivity|].
 destruct p as [|p];[lia|]. cbn [dtsN firstn app]. f_equal. replace (S p-S n) with (p-n) by lia. apply IH. lia.
Qed.
Lemma runs_app xs : forall ys Rr,lin3b2_rle.den (lin3e20_den.trainRunsN (xs++ys) Rr) 0inf=lin3e9_inv.trailR xs (lin3b2_rle.den (lin3e20_den.trainRunsN ys Rr) 0inf).
Proof. induction xs as [|x xs IH];intros ys Rr;[reflexivity|]. cbn [app lin3e20_den.trainRunsN lin3e9_inv.trailR]. rewrite <-IH. reflexivity. Qed.
Lemma train_firstN k n w O : n<=PK k ->
 lin3b2_rle.den (trainRuns (PK k) w O) 0inf=lin3e9_inv.trailR (firstn n (dtsN (PK k))) (lin3b2_rle.den (shortTrainN k n w O) 0inf).
Proof.
 intro H.
Local Transparent trainRuns.
unfold trainRuns,shortTrainN.
Local Opaque trainRuns.
rewrite (dts_split n (PK k) H) at 1. apply runs_app.
Qed.
Theorem tail_four_fall m bs Lf g n q rear c :
 let ka:=level n in let k:=18+4*q in let j:=firstIndex false k in let d:=3+2*(q+2) in let h:=S (S (S k)) in let a:=trailIndex ka h in
 6<=ka -> q=lin3e699_guard.lastTurn ka -> chooseStop ka q=CrossFour -> (60*(1021*256*1021*lin3e699_pin.measured ka q)<13*2^pK ka)%Z ->
 S m<=PK ka -> (expOK (j+6) (S (S d)+2) -> lin3xw6_chain.headOK ka (tokJ ka (j+6) (S (S d)+2)) (firstn (S m) (dtsN (PK ka))) bs Lf g) -> pairSite n q rear CrossFour c ->
 exists dst cr w,c -[tm]->* dst /\ lin3f15_child.rearPrice ka cr /\ lin3e105_skel.rN (N.of_nat cr-lin3e51_wakef.bneed (2*PK ka+3))=3 /\ gapSizeR ka w /\
  tailLate n (Lres (S n) (Fb1R (S n))) h a (S (S d))
   (fallObjE ka (tokJ ka (j+6) (S (S d)+2)) bs Lf g [] (shortTrainN ka (S m) w (olderRuns ka cr (trailRuns (previousGaps ka q) rear)))) dst /\ seriesL ka (S (S d)) (tailSeed (S n)+1) (turnsLeft (S n) h) (lateObjs n h a (S (S d))) /\ 4<=a /\ firstIndex false h=i0K ka+a /\ i0K ka+(a-2)=j+4 /\ expOK (j+6) (S (S d)+2).
Proof.
 intros ka k j d h a K7 Eq Stop Lo Mb Win (A & s & mm & C & Bound & After).
 pose proof (lin3e700_space.room_to_cross n K7) as Room. fold ka in Room. rewrite <-Eq in Room.
 pose proof (lin3f01_site.last_room n K7) as Cnt. fold ka in Cnt. rewrite <-Eq in Cnt.
 pose proof (stop_exact ka q K7 (eq_sym Eq)) as Test. rewrite Stop in Test.
 destruct (four_mode ka q Stop) as (M3 & _).
 destruct (turn_facts n q Room) as (K & J & E & I0 & F & Count).
 fold ka in K,J,E,I0,F,A,C,Bound,After.
 destruct (lin3f16_price.rear_price ka q s mm K7 (eq_sym Eq) (proj1 Room) Stop C) as (RP & RN).
 fold k in J,I0,Cnt. rewrite <-J in Test. fold j in Test.
 cbv zeta in RP,RN. fold k j d in RP,RN.
 cbv beta iota zeta delta [stopSpec] in Test. destruct Test as (_ & En2 & En4 & Bad).
 cbv beta iota zeta delta [afterFirst] in After. fold ka in After. destruct After as (_ & After).
 pose proof (four_valid _ _ _ E) as V. change (firstIndex false (18+4*q)) with j in V.
 destruct (index_facts ka k 3 I0) as (I1 & A4 & X & Ei & Ea).
 replace (k+3) with h in I1,A4,X,Ei,Ea by (unfold h;(clear - k;lia)). fold a in A4,X,Ei,Ea.
 set (O:=trailRuns (previousGaps ka q) rear) in *.
 set (w0:=lowerGap ka j d (bigToken s mm)) in *.
 rewrite <-older_runs in After.
 set (cr:=cycleRear ka j d w0) in *. set (w:=produced ka j d) in *.
 set (i:=i0K ka+(a-2)) in *. assert (Ej:i=j+4) by (unfold i;(clear - A4 Ei a i j k ka;lia)).
 set (l:=Lres (S n) (Fb1R (S n))) in *.
 assert (V1:valOKh ka i (S (S d)+1)).
 { rewrite Ej. replace (S (S d)+1) with (2+S d) by lia. apply V. unfold j,k,d. lia. }
 destruct (placed_trail n h (S (S d)) w l (olderRuns ka cr O) c (pairBase ka false k+10) I1 F
    ltac:(change (a<=pairBase ka false k+10);(clear - Ea a k ka;lia)) ltac:(clear - d;lia) V1 After) as (Pay & Start).
 fold ka a in Pay,Start. rewrite lin3f12_gap.six_gap in Start.
 unfold largeExp in E.
 assert (Ex:expOK i (2+S (S d))) by (rewrite Ej;unfold expOK;(clear - A4 Eq I0 J a d j k ka;lia)).
 assert (Price:(2^pK ka<=1280*Yq ka i (2+S (S d)))%Z).
 { apply (cross_fail ka i (S (S d)) K);[|exact Ex|].
   - replace (i+2) with (j+6) by (clear - A4 Ei Ej a i j k;lia). apply V. lia.
   - replace (i+2) with (j+6) by (clear - A4 Ei Ej a i j k;lia). exact Bad. }
 assert (U:Yq ka j (2+d)=lin3e699_pin.measured ka q) by (unfold j;rewrite J;exact (lin3e699_guard.meter_formula ka (q+2))).
 pose proof (lin3e134_tok.Yq_j1 ka K j (2+d) ltac:(clear - d;lia) ltac:(unfold lin3e134_tok.expZ;(clear - A4 Eq I0 J a d j k ka;lia))) as B0.
 assert (Up6:forall y,(0<=lin3e134_tok.expZ j y)%Z -> Yq ka (j+6) y=(16777216*Yq ka j y)%Z).
 { intros y Hy. replace (j+6) with (j+2+2+2) by lia.
   rewrite !(lin3e134_tok.Yq_i2 ka K) by (unfold lin3e134_tok.expZ in *;(clear - Hy j;lia)). clear - j ka;lia. }
 assert (Mp:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;(clear - ka;lia)).
 assert (Cp:(capK ka<=tokJ ka (i+2) (S (S d)+1))%Z).
 { replace (i+2) with (j+6) by (clear - A4 Ei Ej a i j k;lia). replace (S (S d)+1) with (S (2+d)) by lia.
   apply (proj2 (lin3e134_tok.cross_Y ka K (j+6) (S (2+d)) ltac:(clear - d;lia) ltac:(unfold lin3e134_tok.expZ;(clear - A4 Eq I0 J a d j k ka;lia)))).
   rewrite Up6 by (unfold lin3e134_tok.expZ;lia). clear - A4 B0 Lo Mp U a d j ka;lia. }
 destruct (lin3f14_gap.cycle_band ka j d K En2 En4) as ((G1 & G2) & G3). fold w in G1,G2,G3.
 assert (Gs:gapSizeR ka w).
 { pose proof (lin3xu9_lift.upper_square ka K) as Uq. unfold lin3e774_residue.scale in Uq. rewrite <-!lin3e93_sweep.p4_eq in Uq. unfold gapSizeR. split;[|exact G3]. split;[exact G1|]. clear - A4 G2 G3 Uq a ka w;lia. }
 assert (Wn:lin3xw6_chain.headOK ka (tokJ ka (i+2) (S (S d)+2)) (firstn (S m) (dtsN (PK ka))) bs Lf g) by (replace (i+2) with (j+6) by (clear - A4 Ei Ej a i j k;lia);apply Win;unfold expOK in *;(clear - A4 Eq I0 J a d j k ka;lia)).
 destruct (lin3xw6_trail.finish_cross_fallE _ bs Lf g n l h a (S (S d)) _ (shortTrainN ka (S m) w (olderRuns ka cr O)) c K7 A4 ltac:(clear - d;lia) X ltac:(unfold h;(clear - Cnt k;lia)) Ex Price Cp
   Wn (train_firstN ka (S m) w _ Mb) Start) as (dst & Run & End & Ser).
 fold ka in End,Ser. replace (i0K ka+(a-2)+2) with (j+6) in End by (clear - A4 Ei a i j k ka;lia).
 exists dst,cr,w. split;[exact Run|]. split;[exact RP|]. split;[exact RN|]. split;[exact Gs|]. split;[exact End|]. split;[exact Ser|].
 split;[exact A4|]. split;[exact X|]. split;[exact Ej|unfold expOK in *;(clear - A4 Eq I0 J a d j k ka;lia)].
Qed.
End lin3xw6_site.
