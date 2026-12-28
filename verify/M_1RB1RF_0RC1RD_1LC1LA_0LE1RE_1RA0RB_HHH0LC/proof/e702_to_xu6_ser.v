(* 19 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c4_to_e30_gen d0_to_e18_cycle d25_to_s5_absorb e0_to_e0_fastphi e112_to_e216_room e121_to_e202_path e131_to_f79_base
 e134_to_i06_rear e137_to_e293_walk e15_to_e17_bval e17_to_e54_endl e206_to_e482_bill e206_to_e618_low e20_to_xh4_ser e210_to_e690_price e21_to_e196_balance
 e221_to_e308_gate e225_to_e226_exit e227_to_e373_lift e235_to_x75_room e237_to_xx0_contact e270_to_e615_leaf e27_to_e38_up e28_to_e28_merge
 e311_to_e525_entry e318_to_i23_rows e326_to_e326_convert e331_to_e709_stage e33_to_e509_amount e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge
 e39_to_w48_pow e445_to_i49_final e448_to_e450_trail e450_to_xw2_fold e478_to_e478_gen e478_to_f03_fits e488_to_e607_rise e494_to_h10_route e556_to_i44_tape
 e573_to_e601_four e702_to_xd9_head e708_to_v21_tight e74_to_e96_ind e83_to_e105_model e89_to_e493_accept e89_to_e701_range e9_to_e16_pi f01_to_f03_head
 r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e786_ready.
Import Individual62 lin3e34_tr lin3e437_six lin3e554_source lin3e650_second lin3e695_line lin3e695_low lin3e550_first lin3e570_block lin3e596_link
 lin3e647_price lin3e729_row.
Local Open Scope nat_scope.
Local Opaque initialUpper.
Lemma second_ready k x m :
 let d:=secondD k in let r:=initialUpper k in
 6<=k -> firstPrice k x -> x<=m -> priceStop d r (S m) x /\ readyRow d r 1 x (S m).
Proof.
 intros d r K X L.
 destruct (second_loss k x K X) as [Viable Fail].
 split.
 - split;[lia|]. split;[right;exact Fail|].
   intros i I. exact (proj2 (price_bounds _ _ _ (regular_paid3 k x i ltac:(lia) X I))).
 - refine (lin3e729_row.ready_marked d r 1 x (S m)
     Viable eq_refl _
     (second_lined k (lin3r_rules.le_4_6 _ K)) (second_marks k x K X)).
   apply lin3e318_three.middle_rapid;lia.
Qed.
End lin3e786_ready.

Module lin3v04_gain.
Import lin3e20_zone lin3e35_kap lin3e38_sz lin3e38_lvl lin3e42_fast lin3e223_place lin3e722_cap lin3e722_gap lin3e105_skel lin3e92_inv lin3f14_gap
 lin3e220_merge lin3e220_choice lin3e93_sweep lin3e221_blocks lin3e92_crossz.
Local Open Scope Z_scope.
Local Opaque p4.
Theorem gain_res k i t :
 (3<=k)%nat -> enables k i t ->
 let g:=N.of_nat (countM k i (2+t)+3) in
 rN g=3%nat /\ 128*(p4 (PK k)*p4 (PK k))<=Z.of_N g<=64*p4 (upperP k).
Proof.
 intros K E g. destruct (lin3f16_price.enabled_rem _ _ _ K E) as (Lo & Hi).
 pose proof (lin3e492_rem.rem_four k i (2+t) K ltac:(lia)
    ltac:(destruct E;unfold expOK,valOK in *;lia)) as Digit.
 pose proof (regA_PL k 0 K) as R. change (PL k 0) with (PK k) in R.
 pose proof (og_digit _ R (scale_four k K)) as Od.
 pose proof (og_full _ R) as Og. cbv zeta in Og.
 pose proof (proj1 R) as L. pose proof (A_big _ L) as A.
 pose proof (paid_space (PK k) ltac:(destruct L;lia)) as Sp. rewrite p4_eq in Sp.
 change (Pnx (PK k)) with (upperP k) in Sp. rewrite p4_eq.
 unfold g,countM,gainM. set (x:=remT k i (2+t)) in *. set (a:=4^Z.of_nat (PK k)) in *.
 pose proof (Z.mul_nonneg_nonneg a x ltac:(lia) Lo).
 pose proof (Z.mul_le_mono_nonneg_l _ _ a ltac:(lia) Hi).
 assert (a<=a*a) by (clear - A;nia).
 split;[|lia]. apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod.
 change (Z.of_N 4) with 4. change (Z.of_nat 3) with 3. lia.
Qed.
End lin3v04_gain.

Module lin3v08_bill.
(* The two prices need just the enabled gates, independently of which
   test or cutoff ended the scan. *)
Import lin3e35_kap lin3e223_place lin3e105_skel lin3e221_blocks lin3e223_token lin3e51_wakef lin3e220_choice lin3e93_sweep lin3e223_cycle lin3e224_rear
 lin3v04_gain.
Local Open Scope Z_scope.
Local Opaque p4.
Theorem full_price k i t j d s m :
 (3<=k)%nat -> gates k i t -> carryData k i t s m ->
 enables k j d -> enables k (j+2) (S d) ->
 let p:=(2*PK k+3)%nat in
 let g:=N.of_nat (countM k (j+2) (2+S d)+3) in
 let cr:=N.of_nat (cycleRear k j d (lowerGap k j d (bigToken s m))) in
 rN g=3%nat /\ Z.of_N g<=64*p4 (upperP k) /\ bchk p cr=true /\
 p4 (upperP k)<=Z.of_N (cr-bneed p)<=64*p4 (upperP k) /\ rN (cr-bneed p)=3%nat.
Proof.
 intros K G C One Two.
 destruct (gain_res _ _ _ K Two) as (D & _ & U).
 destruct (lin3f16_price.rear_price_range _ _ _ _ K (lin3f16_price.carried_token _ _ _ _ _ K G C) One Two)
   as ((B & T) & R).
 exact (conj D (conj U (conj B (conj T R)))).
Qed.
End lin3v08_bill.

Module lin3h94_cross.
Import lin3e93_sweep lin3e96_ind lin3h05_origin lin3e223_cycle lin3e368_origin lin3e221_place lin3e221_loop lin3e223_place lin3e223_token
 lin3e224_rear lin3e227_relay.
Local Open Scope nat_scope.
Local Opaque upperP.
Definition crossAt (o:bool) n Fb Q (out:side) dst :=
 let ka:=level n in let k:=pairsO o Q in
 let b:=indexO o Q+8 in let u:=S (S (countO o Q)) in
 let j:=nextEight b in let d:=twoExtra u in
 gates ka b u /\ exists s m,carryData ka b u s m /\
 let w:=lowerGap ka j d (bigToken s m) in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 slot n o (S k) (S d) (Placed w) (Lres (S n) Fb) out dst.
End lin3h94_cross.

Module lin3v20_cross2.
Import lin3e526_path lin3r_rules lin3r_round lin3b2_rle lin3e13_turn lin3e20_asc lin3h05_origin lin3e787_first lin3e221_loop lin3e227_relay lin3h94_cross
 lin3e221_blocks lin3e137_cnt lin3e36_res lin3e36_resK lin3e96_ind lin3e368_origin.
Local Open Scope nat_scope.
Theorem cross_shift o n Fb Q Rr c :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA (S n) o ->
 fitsK ka (pairBase ka o k+10) -> enables ka j d ->
 lin3i39_tail.beforeShiftO o n Fb Q (den Rr 0inf) c ->
 exists dst,c -[tm]->+ dst /\ lin3h94_cross.crossAt o n Fb Q (den Rr 0inf) dst.
Proof.
 intros ka k j d L Count F En (A & s & x & Bs & a0 & R0 & C & G & Ge & Gap & ->).
 fold ka in A,C.
 destruct (next_date o Q) as (Nk & Ni & Nt).
 pose proof (index_line o Q) as Id.
 assert (H0:i0K ka+4<=firstIndex o k).
 { pose proof L as L'. apply correct_dateO in L'. unfold firstIndex,k,pairsO,i0K.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 rewrite Nk in Count. fold k in Count.
 rewrite <- (lin3e13_turn.rs_tl0_rep (N.to_nat (a0-2)) _) in Gap.
 assert (Ej:nextEight (indexO o Q+8)=firstIndex o k).
 { unfold relayIndex in Id. unfold nextEight,k. lia. }
 destruct (place_first n o k _ (indexO o Q+8) (S (S (countO o Q))) (Lres (S n) Fb) (den R0 0inf)
    s x (repeat Tp (S (N.to_nat (a0-2)))) Bs _
    H0 ltac:(unfold nextEight in Ej;lia) Count F (le_n _) A En C eq_refl G Gap) as (Bound & mid & Move & Placed).
 fold ka j d in Bound,Placed,Move.
 exists mid. split.
 - unfold Walk,freeLeftO. fold ka. rewrite (proj2 (Nat.ltb_ge _ _) L).
   unfold lin3w_wipe.CHr in Move.
   pose proof (lin3r_round.rs_repP (S (N.to_nat (a0-2))) [] (den R0 0inf)) as U.
   rewrite app_nil_r in U. rewrite U in Move.
   replace (N.to_nat a0) with (S (S (N.to_nat (a0-2)))) by lia.
   replace (S (S (S (S (countO o Q))))) with (twoExtra (S (S (countO o Q)))) by (unfold twoExtra;lia).
   exact Move.
 - unfold lin3h94_cross.crossAt. fold ka. split;[exact A|]. exists s,x. split;[exact C|].
   cbv zeta. fold j d k. split;[exact Bound|exact Placed].
Qed.
End lin3v20_cross2.

Module lin3v20_arrive.
(* From the shift of date Q to the state after the contact, for every kind of stop. *)
Import Individual62 lin3r_rules lin3b2_rle lin3e227_relay lin3h05_origin lin3e221_loop lin3e221_blocks lin3e137_cnt lin3e36_res lin3e36_resK lin3e93_sweep
 lin3e96_ind lin3e368_origin lin3e223_cycle lin3e223_place lin3e223_token lin3e224_rear lin3e787_stop lin3e787_after.
Local Open Scope nat_scope.
Local Opaque upperP.
Theorem stop_arrival o n Fb Q Rr mode c :
 let ka:=level n in let k:=pairsO o Q in let b:=indexO o Q+8 in let u:=S (S (countO o Q)) in
 let j:=nextEight b in let d:=twoExtra u in
 first_dateO o ka<=Q -> 2*k+12<=cntA (S n) o -> fitsK ka (pairBase ka o k+10) ->
 stopSpec ka j d mode -> enables ka j d -> lin3i39_tail.beforeShiftO o n Fb Q (den Rr 0inf) c ->
 gates ka b u /\ exists s x dst,c -[tm]->+ dst /\ carryData ka b u s x /\
  let w:=lowerGap ka j d (bigToken s x) in
  (2*p4 (upperP ka)<=Z.of_nat w)%Z /\ afterFirst n o k d w (Lres (S n) Fb) (den Rr 0inf) mode dst /\ firstIndex o k=j.
Proof.
 intros ka k b u j d L Room F Test En Bf.
 destruct (lin3v20_cross2.cross_shift o n Fb Q Rr c L ltac:(unfold k,pairsO in *;lia) F En Bf) as (mid & Move & A & s & x & C & Bound & Sl).
 split;[exact A|]. fold ka k b u j d in C,Bound,Sl.
 assert (Ej:firstIndex o k=j).
 { apply correct_dateO in L. unfold firstIndex,k,pairsO,j,nextEight,b,indexO. destruct o;cbn [origin];lia. }
 assert (H0:i0K ka+2<=firstIndex o k).
 { apply correct_dateO in L. unfold firstIndex,k,pairsO,i0K. pose proof (Nat.Div0.mul_div_le ka 2). destruct o;cbn [origin] in *;lia. }
 rewrite <-Ej in Test,En.
 destruct (run_after_first n o k _ d _ (Lres (S n) Fb) (den Rr 0inf) mid mode H0 ltac:(unfold fourMore;fold k in Room;lia)
   F (le_n _) Test En Bound Sl) as (dst & Move2 & After).
 exists s,x,dst. exact (conj (progress_evstep_trans _ _ _ _ Move Move2) (conj C (conj Bound (conj After Ej)))).
Qed.
End lin3v20_arrive.

Module lin3w24_room.
Import lin3e0_fastphi lin3e37_lean lin3e134_tok lin3e36_res lin3e83_law lin3e35_kap lin3e92_crossz.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma room_alg a u y w L : 64<=a -> 0<=u<=a -> 0<y -> 5*y<=1021*a -> 13*a<=60*y -> 5*w<=320*u+103+y -> 3*L=384*(a*a*a*a)-6 ->
 3*(a*a)+4*(512*(a*a*a*a)+24*a-y*(1920*(a*a*a)+96*(a*a)-4*a)+w-14)+36<=3*L.
Proof.
 intros A U Y Y5 H W E.
 assert (C3:0<=a*a*a) by nia.
 assert (T1:416*(a*a*a*a)<=y*(1920*(a*a*a))) by nia.
 assert (T2:1*(96*(a*a)-4*a)<=y*(96*(a*a)-4*a)) by (apply Z.mul_le_mono_nonneg_r;nia).
 assert (T3:y*(1920*(a*a*a)+96*(a*a)-4*a)=y*(1920*(a*a*a))+y*(96*(a*a)-4*a)) by ring.
 assert (T4:(13*a)*(96*(a*a)-4*a)<=(60*y)*(96*(a*a)-4*a)) by (apply Z.mul_le_mono_nonneg_r;[(clear - A E H T1 T2 Y Y5;nia)|exact H]).
 assert (T5:64*(a*a)<=a*(a*a)) by (apply Z.mul_le_mono_nonneg_r;nia).
 assert (T6:64*a<=a*a) by (clear - A H T1 T2 T4 T5 Y Y5;nia).
 rewrite T3. clear T3 C3. rewrite E.
 lia.
Qed.
Lemma six_value k : 3*Z.of_N (L6K k)=384*(2^pK k*2^pK k*2^pK k*2^pK k)-6.
Proof.
 pose proof (f_equal Z.of_N (lin3e0_fastphi.LpN_q (PK k))) as Q. rewrite <-lin3e0_fastphi.LpF_eq in Q.
 rewrite N2Z.inj_add,N2Z.inj_mul,N2Z.inj_pow in Q. change (Z.of_N 3) with 3 in Q. change (Z.of_N 1) with 1 in Q. change (Z.of_N 4) with 4 in Q.
 rewrite nat_N_Z in Q.
 assert (E:4^Z.of_nat (S (PK k))=64*(2^pK k*2^pK k*2^pK k*2^pK k)).
 { change 4 with (2^2) at 1. rewrite <-Z.pow_mul_r by lia. rewrite <-!Z.pow_add_r by (unfold pK;lia). change 64 with (2^6). rewrite <-Z.pow_add_r by (unfold pK;lia).
   f_equal. unfold PK,pK. lia. }
 rewrite E in Q. rewrite N2Z.inj_mul. change (Z.of_N 6) with 6. revert Q. generalize (Z.of_N (lin3e0_fastphi.LpF (PK k))). clear. intros. lia.
Qed.
Lemma token_form k i j : (1<=k)%nat -> let a:=2^pK k in let y:=Yq k i j in
 tokJ k i j=512*(a*a*a*a)+24*a-y*(1920*(a*a*a)+96*(a*a)-4*a)+(320*uK k+103+y)/5.
Proof.
 intros K a y. unfold tokJ. cbv zeta. fold y. unfold Bq. cbv zeta. rewrite !p2_pow.
 assert (P:0<=pK k) by (unfold pK;lia).
 assert (E4:2^(4*pK k+9)=512*(a*a*a*a)).
 { unfold a. rewrite <-!Z.pow_add_r by lia. change 512 with (2^9). rewrite <-Z.pow_add_r by lia. f_equal. lia. }
 assert (E3:2^(3*pK k+7)=128*(a*a*a)).
 { unfold a. rewrite <-!Z.pow_add_r by lia. change 128 with (2^7). rewrite <-Z.pow_add_r by lia. f_equal. lia. }
 assert (E2:2^(2*pK k+5)=32*(a*a)).
 { unfold a. rewrite <-!Z.pow_add_r by lia. change 32 with (2^5). rewrite <-Z.pow_add_r by lia. f_equal. lia. }
 rewrite E4,E3,E2,!(Z.pow_add_r 2 (pK k)) by lia. fold a. change (2^3) with 8. change (2^2) with 4. ring.
Qed.
(* The room behind the lean unit in the gap (i,t), from two bounds on the meter y there. *)
Theorem gap_room k i t : let y:=Yq k (i+2) (t+2) in
 (3<=k)%nat -> 0<y -> 5*y<=1021*2^pK k -> 13*2^pK k<=60*y -> lin3e93_sweep.p4 (P0K k)<=Z.of_N (lin3v21_fser.leanGap k i t (L6K k)).
Proof.
 intros y K Yp Low Edge. unfold lin3v21_fser.leanGap. rewrite (token_form k _ _ ltac:(lia)). fold y. pose proof (six_value k) as Six. set (a:=2^pK k) in *.
 assert (Ap:6<=pK k) by (pose proof (proj1 (lin3e707_token.large_scale k K));unfold pK;lia).
 assert (Up:0<=uK k<=a).
 { pose proof (lin3e92_crossz.uK_l k ltac:(lia)) as Q1. pose proof (lin3e92_crossz.pK_l k) as Q2. pose proof (Z.pow_gt_lin_r 2 (pK k) ltac:(clear;lia) ltac:(clear - Ap;lia)) as Q3. fold a in Q3. lia. }
 assert (A64:64<=a) by (unfold a;change 64 with (2^6);apply Z.pow_le_mono_r;[lia|exact Ap]).
 assert (Dv:5*((320*uK k+103+y)/5)<=320*uK k+103+y) by (apply Z.mul_div_le;lia).
 pose proof (room_alg a (uK k) y ((320*uK k+103+y)/5) (Z.of_N (L6K k)) A64 Up Yp Low Edge Dv Six) as Alg.
 rewrite lin3e93_sweep.p4_eq. replace (4^Z.of_nat (P0K k)) with (a*a) by (unfold a;rewrite <-Z.pow_add_r by (clear - Ap;lia);change 4 with (2^2);rewrite <-Z.pow_mul_r by (clear;lia);f_equal;unfold pK;clear;lia).
 match goal with |- _<=Z.of_N (Z.to_N (_-4*(?u/3)-12)) => pose proof (Z.mul_div_le u 3 ltac:(clear;lia)) as D3;revert D3;generalize (u/3) end.
 intros w D3. assert (Fin:a*a<=Z.of_N (L6K k)-4*w-12) by (clear - Alg D3;lia).
 rewrite Z2N.id by (pose proof (Z.square_nonneg a);clear - Fin H;lia). exact Fin.
Qed.
End lin3w24_room.

Module lin3w26_lean.
Import lin3e221_loop lin3e699_pin lin3e699_guard lin3e134_tok lin3e308_test lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e35_kap lin3e224_class
 lin3e787_stop lin3f01_enter lin3e137_cnt lin3e700_space lin3e478_ratio lin3e478_gen lin3e478_seed lin3e705_end lin3f01_tight lin3f01_site.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lastTurn trailIndex.
Lemma price_split k i t x : expOK i (2+t) -> x+8=pK k+6-4*Z.of_nat i -> 0<=x ->
 exists e,0<2^e /\ 2^pK k=256*(limit x t*2^e) /\ 5*Yq k i (2+t)=price (cqK k) t*2^e.
Proof.
 intros E X Z0. set (e:=4*Z.of_nat i-6-8*Z.of_nat (2+t-2)). exists e.
 assert (P:0<=e) by (unfold e,expOK in *;lia).
 split;[apply Z.pow_pos_nonneg;lia|]. split.
 - unfold limit. rewrite <-Z.pow_add_r by lia. change 256 with (2^8). rewrite <-Z.pow_add_r by lia. f_equal. unfold e. lia.
 - unfold Yq,price. rewrite p2_pow. fold e. replace (Z.of_nat (2+t-2)) with (Z.of_nat t) by lia. ring.
Qed.
Lemma count_above k i t y a v :
 (1<=a<8)%nat -> bracket (cqK k) (start_at k y) a -> (1<=t)%nat -> expOK i (2+t) ->
 start_at k y+8*Z.of_nat (S v)=pK k+6-4*Z.of_nat i -> 1280*Yq k i (1+t)<2^pK k -> (t<firstCount k y a v+2)%nat.
Proof.
 intros A B T1 E X D.
 destruct (all_schedules k y a v A B) as (_ & (H & _ & U) & _).
 assert (E1:expOK i (2+(t-1))) by (unfold expOK in *;lia).
 destruct (price_split k i (t-1) (start_at k y+8*Z.of_nat v) E1 ltac:(lia) H) as (e & P & Q1 & Q2).
 replace (2+(t-1))%nat with (1+t)%nat in Q2 by lia.
 set (x:=start_at k y+8*Z.of_nat v) in *. unfold firstCount. set (m:=final_count (cqK k) (start_at k y) a v) in *.
 assert (L:price (cqK k) (t-1)<limit x (t-1)).
 { apply (Z.mul_lt_mono_pos_r (2^e) _ _ P). lia. }
 destruct (le_lt_dec (m+2) t) as [J|J];[exfalso|exact J].
 pose proof (below_price _ _ (m+1) (t-1) H ltac:(lia) L) as F.
 rewrite lift_limit,lift_price in F by exact H. change (1021^Z.of_nat 1) with 1021 in F. change (256^Z.of_nat 1) with 256 in F.
 clear - F U. lia.
Qed.
Lemma tag_lean c p x m : 3*price c (m+1)<4*limit x (m+1) -> 0<=x -> tag c p x m<>None.
Proof.
 intros H X. unfold tag,lin3e134_fast.vSW.
 replace (p2 (x+8*Z.of_nat (m+1)+2)) with (4*limit x (m+1)).
 2:{ rewrite p2_pow. unfold limit. replace (x+8*Z.of_nat (m+1)+2) with (2+(x+8*Z.of_nat (m+1))) by lia.
     rewrite (Z.pow_add_r 2 2) by lia. reflexivity. }
 replace (22185*c*(1021*1021^Z.of_nat m)) with (3*price c (m+1)).
 2:{ unfold price. rewrite Nat2Z.inj_add,Z.pow_add_r by lia. change (1021^Z.of_nat 1) with 1021. ring. }
 destruct (Z.leb_spec (4*limit x (m+1)) (3*price c (m+1)));[lia|discriminate].
Qed.
Section Three.
Variable n : nat.
Let k := level n.
Let q := lastTurn k.
Let j := firstIndex false (18+4*q).
Let d := (3+2*(q+2))%nat.
Hypothesis K7 : (6<=k)%nat.
Hypothesis Stop : lin3e787_stop.chooseStop k q=lin3e787_stop.CrossThree.
Lemma three_low : 160*1021*lin3e699_pin.measured k q<2^pK k<=5*256*1021*lin3e699_pin.measured k q.
Proof.
 pose proof Stop as S0. unfold lin3e787_stop.chooseStop in S0. cbv zeta in S0.
 repeat (match type of S0 with context[Z.leb ?x ?y]=>destruct (Z.leb_spec x y) end;try discriminate). lia.
Qed.
Lemma three_prices : let M:=lin3e699_pin.measured k q in
 Yq k (j+2) (2+d)=256*M /\ Yq k (j+2) (2+S d)=1021*M /\ Yq k (j+4) (2+S d)=256*1021*M /\
 expOK (j+2) (2+S d) /\ valOKh k (j+2) (2+S d) /\ (trailIndex k (18+4*q+2)-2+i0K k=j+2)%nat.
Proof.
 intro M.
 destruct (lin3f01_site.turn_facts n q (lin3e700_space.room_to_cross n K7)) as (K & J & E & I0 & _). fold k in K,J,E,I0.
 destruct (lin3f01_site.index_facts k (18+4*q) 2 I0) as (_ & _ & _ & Ei & _). fold j in Ei,J,I0. fold d in E.
 pose proof (lin3e308_test.four_valid _ _ _ E) as V.
 assert (U:Yq k j (2+d)=M) by (rewrite J;exact (lin3e699_guard.meter_formula k (q+2))).
 unfold largeExp in E.
 assert (I2:forall i c,(0<=lin3e134_tok.expZ i c)%Z -> Yq k (i+2) c=(256*Yq k i c)%Z) by (intros i' c;apply (lin3e134_tok.Yq_i2 k K)).
 assert (J1:forall i c,(2<=c)%nat -> (0<=lin3e134_tok.expZ i (S c))%Z -> (256*Yq k i (S c)=1021*Yq k i c)%Z) by (intros i' c;apply (lin3e134_tok.Yq_j1 k K)).
 pose proof (I2 j (2+d)%nat ltac:(unfold lin3e134_tok.expZ;lia)) as A.
 pose proof (J1 (j+2)%nat (2+d)%nat ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B. change (S (2+d)) with (2+S d)%nat in B.
 pose proof (I2 (j+2)%nat (2+S d)%nat ltac:(unfold lin3e134_tok.expZ;lia)) as C. replace (j+2+2)%nat with (j+4)%nat in C by lia.
 split;[lia|]. split;[lia|]. split;[lia|]. split;[unfold expOK;lia|]. split;[apply V;lia|lia].
Qed.
Theorem lean_head : 15*256*1021*lin3e699_pin.measured k q<4*2^pK k -> lin3v21_three.leanHead n (18+4*q+2) (S d).
Proof.
 intro Edge. destruct three_low as (Lo & Up). destruct three_prices as (Y1 & Y2 & _ & Ex & _ & Ix). cbv zeta in Y1,Y2.
 pose proof (lin3f01_site.last_room n K7) as N0. fold k in N0. fold q in N0.
 destruct (lin3f01_site.turn_facts n q (lin3e700_space.room_to_cross n K7)) as (_ & _ & _ & I0 & _). fold k in I0.
 destruct (lin3f01_site.index_facts k (18+4*q) 2 I0) as (_ & A4 & Xa & _).
 unfold lin3v21_three.leanHead. cbv zeta. fold k.
 set (m:=S n) in *. set (h:=(18+4*q+2)%nat) in *. set (a:=trailIndex k h) in *. set (u:=turnsLeft m h) in *.
 assert (Em:(m+3)%nat=k) by (unfold m,k,level;lia).
 destruct (turns_spec m h ltac:(unfold h;(clear - N0 m q;lia))) as (U1 & Cn). fold u in U1,Cn.
 assert (Z:cntA m false=((j+2)+2+2*u+leftCount m)%nat) by (unfold firstIndex,origin in Xa;lia).
 pose proof (align_last m (j+2) u Z) as H. rewrite Em in H.
 destruct (seed_cases m) as (B & D). rewrite Em in D.
 destruct u as [|v];[lia|]. replace (S v-1)%nat with v by (clear - A4 a;lia).
 pose proof (count_above k (j+2) (S d) _ _ v B D ltac:(clear - d;lia) Ex H ltac:(change (1+S d)%nat with (2+d)%nat;rewrite Y1;(clear - A4 Edge Up a k q;lia))) as Low.
 pose proof (count_tight k (j+2) (S d) _ _ v B D Ex H ltac:(rewrite Y2;lia)) as High.
 split;[exact Low|]. unfold firstTag.
 destruct (all_schedules k (tailOffset m) (tailSeed m) v B D) as (_ & (X0 & _) & _).
 apply tag_lean;[|exact X0].
 replace (firstCount k (tailOffset m) (tailSeed m) v+1)%nat with (S d) by lia.
 destruct (price_split k (j+2) (S d) (start_at k (tailOffset m)+8*Z.of_nat v) Ex ltac:(lia) X0) as (e & P & Q1 & Q2).
 apply (Z.mul_lt_mono_pos_r (2^e) _ _ P). rewrite Y2 in Q2. lia.
Qed.
End Three.
End lin3w26_lean.

Module lin3f03_guard.
Import lin3e221_loop lin3e134_tok lin3e137_cnt lin3e308_gate lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e700_space lin3e224_class
 lin3e787_stop lin3f01_trail lin3f01_enter lin3e699_guard lin3e699_pin lin3f01_site lin3f01_guard lin3f03_head.
Local Open Scope nat_scope.
Local Opaque trailIndex headFits measured.
Definition tailFour k q mode :=
 let y:=measured k q in let a:=(2^pK k)%Z in
 match mode with
 | CrossOne=>(1021*a<=1280*y \/ a<=4*y)%Z
 | CrossTwo=>(a<=1280*y \/ a<=4*1021*y)%Z
 | CrossThree=>(a<=1280*256*y \/ a<=4*256*1021*y)%Z
 | CrossFour=>(a<=1280*256*1021*y \/ a<=4*1021*256*1021*y)%Z
 | MergeTwo=>(28*1021*y<a)%Z
 | MergeFour=>False
 end.
Lemma fits_four n q x t :
 let ka:=level n in let k:=18+4*q in let j:=firstIndex false k in
 partialSpace n q -> 2*(18+4*q)+12<=cntA (S n) false -> x<=3 -> 1<=t ->
 forall i,i+2=j+2*x -> expOK i (2+t) ->
 ((2^pK ka<=1280*Yq ka i (1+t))%Z \/ (2^pK ka<=1024*Yq ka i (2+t))%Z) ->
 headFits n (k+x) t.
Proof.
 intros ka k j Room Room2 X T i I E Y.
 destruct (turn_facts n q Room) as (K & J & _ & I0 & F & Count).
 fold ka in K,I0. fold k in I0,Count,Room2. fold j in J.
 destruct (index_facts ka k x I0) as (_ & A4 & Xa & Ei & _). fold j in Ei.
 assert (Eq:i0K ka+(trailIndex ka (k+x)-2)=i) by lia.
 refine (head_four n (k+x) (trailIndex ka (k+x)) t A4 T Xa ltac:(lia) _ _);
   fold ka;rewrite Eq;assumption.
Qed.
Theorem four_guard n q mode :
 let k:=level n in
 partialSpace n q -> 2*(18+4*q)+12<=cntA (S n) false ->
 tailFour k q mode -> tailGuard n q mode.
Proof.
 intros ka Room Room2 H.
 destruct (turn_facts n q Room) as (K & J & E & _).
 fold ka in K,J,E.
 set (k:=18+4*q) in *. set (d:=3+2*(q+2)) in *. set (j:=firstIndex false k) in *.
 assert (U:Yq ka j (2+d)=measured ka q).
 { rewrite J. exact (meter_formula ka (q+2)). }
 unfold largeExp in E.
 assert (I2:forall i c,(0<=lin3e134_tok.expZ i c)%Z -> Yq ka (i+2) c=(256*Yq ka i c)%Z)
   by (intros i c;apply (lin3e134_tok.Yq_i2 ka K)).
 assert (J1:forall i c,2<=c -> (0<=lin3e134_tok.expZ i (S c))%Z ->
   (256*Yq ka i (S c)=1021*Yq ka i c)%Z) by (intros i c;apply (lin3e134_tok.Yq_j1 ka K)).
 cbv beta iota zeta delta [tailFour] in H. fold ka in H. rewrite <-U in H.
 destruct mode;cbv beta iota zeta delta [tailGuard];fold ka k d j.
 -
   replace k with (k+0) by lia.
   assert (Ej:j=(j-2)+2) by (unfold j,firstIndex,origin,k;lia).
   pose proof (I2 (j-2) (2+d) ltac:(unfold lin3e134_tok.expZ;lia)) as A.
   pose proof (J1 (j-2) (1+d) ltac:(unfold d;lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B.
   rewrite <-Ej in A. change (S (1+d)) with (2+d) in B.
   apply (fits_four n q 0 d Room Room2 ltac:(clear;lia) ltac:(unfold d;(clear - Ej J j;lia)) (j-2) ltac:(fold k j;(clear - Ej J j;lia))).
   + unfold expOK. lia.
   + fold ka. destruct H as [H|H];[left|right];lia.
 -
   replace (S k) with (k+1) by lia.
   pose proof (J1 j (2+d) ltac:(clear - d;lia) ltac:(unfold lin3e134_tok.expZ;(clear - J d j;lia))) as B.
   change (S (2+d)) with (2+S d) in B.
   apply (fits_four n q 1 (S d) Room Room2 ltac:(lia) ltac:(lia) j ltac:(fold k j;lia)).
   + unfold expOK. lia.
   + fold ka. change (1+S d) with (2+d). destruct H as [H|H];[left|right];(clear - B H U d j ka;lia).
 -
   pose proof (J1 j (2+d) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B.
   pose proof (I2 j (2+S d) ltac:(unfold lin3e134_tok.expZ;lia)) as A.
   change (S (2+d)) with (2+S d) in B.
   unfold lin3e308_gate.amount. lia.
 -
   replace (S (S k)) with (k+2) by lia.
   pose proof (I2 j (2+d) ltac:(unfold lin3e134_tok.expZ;lia)) as A.
   pose proof (J1 (j+2) (2+d) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B.
   change (S (2+d)) with (2+S d) in B.
   apply (fits_four n q 2 (S d) Room Room2 ltac:(lia) ltac:(lia) (j+2) ltac:(fold k j;lia)).
   + unfold expOK. clear - J;lia.
   + fold ka. change (1+S d) with (2+d). destruct H as [H|H];[left|right];lia.
 -
   replace (S (S (S k))) with (k+3) by lia.
   pose proof (J1 j (2+d) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B0.
   change (S (2+d)) with (2+S d) in B0.
   pose proof (I2 j (2+S d) ltac:(unfold lin3e134_tok.expZ;lia)) as A0.
   pose proof (I2 (j+2) (2+S d) ltac:(unfold lin3e134_tok.expZ;lia)) as A1.
   replace (j+2+2) with (j+4) in A1 by lia.
   pose proof (J1 (j+4) (2+S d) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B.
   change (S (2+S d)) with (2+S (S d)) in B.
   apply (fits_four n q 3 (S (S d)) Room Room2 ltac:(lia) ltac:(lia) (j+4) ltac:(fold k j;lia)).
   + unfold expOK. clear - J d j;lia.
   + fold ka. change (1+S (S d)) with (2+S d). destruct H as [H|H];[left|right];lia.
 - exact H.
Qed.
Theorem last_four n :
 let k:=level n in let q:=lastTurn k in
 6<=k -> tailFour k q (chooseStop k q) -> tailGuard n q (chooseStop k q).
Proof.
 intros k q K H. exact (four_guard n q _ (room_to_cross n K) (last_room n K) H).
Qed.
Lemma arith_four k q mode : tailArith k q mode -> tailFour k q mode.
Proof.
 destruct mode;cbv beta iota zeta delta [tailArith tailFour];try (intro H;exact H);
   (intros [H|H];[left;exact H|right;lia]).
Qed.
End lin3f03_guard.

Module lin3e702_fund.
Import lin3e92_crossz lin3e92_inv lin3e221_place lin3e222_pair lin3e699_pin.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma fourth_length ka i t :
 3<=ka -> fourthFailure ka i t -> 4100<=produced ka i t.
Proof.
 intros K (_ & ((V & C) & _) & (U & D) & _).
 change (valOK ka (i+2) (S (2+t))) in V.
 destruct (remT_range ka K (i+2) (S (2+t)) (Nat.le_trans 2 (2+t) (S (2+t)) ltac:(lia) ltac:(lia))
   ltac:(unfold expOK,valOK in *;lia) C) as (A & _).
 assert (Y:(0<=remT ka (i+2) (S (2+t)))%Z) by lia.
 pose proof (carry_funds _ _ _ K Y) as F.
 destruct (remT_range ka K (i+4) (2+S t) ltac:(lia)
   ltac:(unfold expOK,valOK in *;lia) D) as (B & _).
 exact (proj1 (can_place ka (i+4) (S t) _ F ltac:(lia))).
Qed.
End lin3e702_fund.

Module lin3xs8_carry.
(* the climb of the merged register over the older word up to its true edge 15*Y < 44*4^(size) (crossing ratio 75/11). *)
Import Individual62 lin3r_rules lin3e34_tr lin3e222_pair lin3e35_kap lin3e28_cert lin3e222_guard lin3e703_open lin3e703_bound lin3e37_lean lin3e92_inv
 lin3e94_reg lin3e83_law lin3e92_crossz lin3e26_step lin3e35_hcr lin3e38_l1c.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition childWide ka i j w :=
 let Y:=childTest ka i j w in
 0<=Y /\ 15*Y<44*4^Z.of_nat (2*S (PK ka)+2) /\
 winC (2*S (PK ka)+2) (ka+4) (ka+4) 0 (Z.to_N Y mod 4^N.of_nat (S (ka+4)))=true.
Theorem expanded_edge ka (Hk:(3<=ka)%nat) u : 0 <= u -> 15*(D0K ka + 4 * reOf (crK ka) (reOf (crK ka) (256 * u + crK ka))) <= 352*m4K ka -> 15 * YzFK ka u < 44*4^Z.of_nat (2*S (PK ka)+2).
Proof.
  intros Hu Hb. pose proof (hcr0_K ka Hk) as Hc.
  pose proof (YzF_upper (crK ka) (KKv ka) (UKKv ka) (AvK ka) (OGK ka) (PEK ka) (PE8K ka) u ltac:(lia) Hc Hu) as HU.
  pose proof (Br_le ka Hk) as HB.
  set (t := reOf (crK ka) (reOf (crK ka) (256 * u + crK ka))) in *.
  assert (E5 : 4 ^ Z.of_nat (2 * S (PK ka) + 2) = 256 * (4 ^ Z.of_nat (PK ka) * 4 ^ Z.of_nat (PK ka))).
  { replace (Z.of_nat (2 * S (PK ka) + 2)) with (4 + (Z.of_nat (PK ka) + Z.of_nat (PK ka))) by lia.
    rewrite !Z.pow_add_r by lia. reflexivity. }
  rewrite E5. set (a := 4 ^ Z.of_nat (PK ka)) in *.
  assert (Hat : a * (15*(4 * t) + 240) <= a * (352*a)) by (apply Z.mul_le_mono_nonneg_l; lia).
  replace (a * (15*(4*t)+240)) with (15*(a*(4*t))+240*a) in Hat by ring. replace (a*(352*a)) with (352*(a*a)) in Hat by ring.
  replace (128 * a * t) with (32 * (a * (4 * t))) in HU by ring.
  lia.
Qed.
Theorem edge_test ka i j w :
 (3<=ka)%nat -> (2<=j)%nat ->
 valOKh ka i j -> capK ka<=tokJ ka i j ->
 15*(D0K ka + 4*remT ka (i+6) (S (S j)))<=352*m4K ka ->
 Z.of_nat w=cycleGap ka i j ->
 childWide ka (i+6) (S (S j)) w.
Proof.
 intros K J V C H W. destruct (test_core ka i j w K J V C W) as (x & T & L & Y & N0 & Win). rewrite L in H.
 split;[exact N0|]. split;[rewrite Y;exact (expanded_edge ka K x T H)|exact Win].
Qed.
Definition carryWide ka i t :=
 baseGates ka i t /\ childWide ka (i+6) (S (S (2+t))) (produced ka i t).
Lemma edge_gates ka i t :
 (3<=ka)%nat -> baseGates ka i t ->
 15*(12*Z.of_nat (PK ka)+16+4*remT ka (i+6) (2+S (S t)))<=352*4^Z.of_nat (PK ka) ->
 carryWide ka i t.
Proof.
 intros K A D. split;[exact A|].
 destruct A as (((_ & C) & V & _) & (M & _) & H).
 exact (edge_test ka i (2+t) _ K ltac:(lia) V C D (computed_gap ka i t K M H)).
Qed.
End lin3xs8_carry.

Module lin3xs8_bal.
(* The balance after a full merge with the wide child test. *)
Import lin3e35_cst lin3e35_kap lin3e212_merge lin3e92_inv lin3e9_unit lin3e38_l1c lin3e38_cyc lin3e222_guard lin3e222_child lin3e16_turn lin3e223_return
 lin3e223_eight lin3e224_balance lin3e224_rear lin3e703_open lin3e703_balance lin3xs8_carry.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem carry_balance_w ka i t j d s m u v :
 (3<=ka)%nat -> carryGates ka i t -> carryWide ka j d ->
 carryData ka i t s m -> carryData ka j d u v ->
 (Z.of_nat (afterChild ka (newGap ka j d s m))-Z.of_N (bOf (above ka) u)=
 upperBalance ka (remT ka i (2+t)) (remT ka j (2+d)))%Z.
Proof.
 intros K H J A B.
 destruct (base_data _ _ _ _ _ K H A) as (L & X & _).
 assert (U:(15*Z.of_N (bOf (above ka) u)=outputPsi ka (remT ka j (2+d))-15*psiO0K ka+15*uEcQK ka)%Z).
 { destruct (base_child _ _ _ K (proj1 J)) as (P & _).
   destruct B as (U' & T & _). rewrite (bOf_psi _ _ U'),<-P,<-T. unfold above,childWidth. lia. }
 pose proof (affine_balance ka _ (remT ka j (2+d)) _ K X) as R.
 unfold newGap,upperReturn. rewrite (base_rear _ _ _ _ K (proj1 J) L).
 clear - U R. lia.
Qed.
End lin3xs8_bal.

Module lin3xs8_full.
(* the full fourth merge whose merged register climbs over the older word, for every crossing ratio above 75/11. *)
Import Individual62 lin3r_rules lin3r13_psi lin3t_round lin3e34_tr lin3e701_range lin3e223_place lin3e35_kap lin3e213_pair lin3e36_deb lin3e222_guard
 lin3e222_values lin3e92_inv lin3e94_reg lin3e38_l1c lin3e213_train lin3e223_token lin3e221_blocks lin3e699_pin lin3e93_sweep lin3xs8_carry lin3e216_room
 lin3e20_zone.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition mergeFull k i t :=
 fourthFailure k i t /\ valOKh k (i+6) (2+S (S t)) /\ 15*deficit k (i+6) (2+S (S t))<=352*4^Z.of_nat (PK k).
Lemma full_input k i t : (3<=k)%nat -> mergeFull k i t -> carryWide k i t.
Proof. intros K ((A & B & C & _) & V & D). exact (edge_gates k i t K (conj A (conj B C)) D). Qed.
Lemma token_value ka i j w s m : childNumbers ka i j w s m ->
 15*(Z.of_N (bigToken s m)-6)=childPsi15 ka i j w+5*childMass3 ka i j w.
Proof. intros (S1 & E & M). unfold psi in E. unfold bigToken. clear - E M. lia. Qed.
Lemma token_floor ka i j w s m : (3<=ka)%nat ->
 childWide ka i j w -> childNumbers ka i j w s m ->
 9*4^Z.of_nat (PK ka)+20<=Z.of_N (bigToken s m).
Proof.
 intros K (_ & B & _) N. pose proof (token_slack _ _ _ _ _ _ K N) as T.
 rewrite <- (proj2 (width_eq ka)),<-p4_eq in B. cbv zeta in T.
 pose proof (compare_p4 (S (S (S (PK ka)))) (sizeM ka) ltac:(unfold sizeM,PEof;lia)) as R.
 rewrite !fourS,p4_eq in R.
 pose proof (width_large ka K) as A.
 assert (Q:5<=Z.of_nat (sizeM ka)) by (unfold sizeM,PEof,PK;lia).
 clear - T B R A Q. set (a:=p4 (sizeM ka)) in *.
 assert (H:1<=44*a-15*childTest ka i j w) by lia.
 pose proof (Z.mul_le_mono_nonneg_l _ _ (8*a) ltac:(lia) H).
 lia.
Qed.
End lin3xs8_full.

Module lin3xs8_cap.
(* ascent, price ceiling and exact gap of the full fourth merge for every crossing ratio above 75/11. *)
Import Individual62 lin3r_rules lin3e221_blocks lin3e223_place lin3e224_rear lin3e92_inv lin3e222_child lin3e222_pair lin3e448_cross lin3e222_guard
 lin3e220_choice lin3e702_fund lin3e703_open lin3e35_kap lin3e213_train lin3e38_cyc lin3f16_price lin3e724_tok lin3f14_gap lin3e20_zone lin3e224_balance
 lin3e37_lean lin3e38_sz lin3e38_l1c lin3e27_law lin3e93_sweep lin3v04_base lin3e701_range lin3xs8_full lin3e35_hcr lin3e26_step.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem full_ascend k i t l r g :
 (3<=k)%nat -> mergeFull k i t -> p4 (upperP k)<=2*Z.of_nat (afterChild k g) ->
 arrival_data k (i+6) (S (S t)) ->
 let w:=produced k i t in let y:=S (S t) in
 0<signedM k (i+6) (2+y) w /\
 exists s m, carryData k i t s m /\
 before_merge k (i+6) y w l (olderGap k g r) -[tm]->+
 ascent k l (blocks k (i+6) y) s m g r.
Proof.
 intros K H G Data w y.
 pose proof (proj2 (full_input k i t K H)) as C.
 destruct H as (A & V & D).
 pose proof (lin3e702_fund.fourth_length k i t K A) as W.
 assert (O:ccUK k<=Z.of_nat g).
 { pose proof (four_pos (upperP k)). unfold afterChild,childWidth in G. lia. }
 destruct (base_merge k (i+6) y K V Data ltac:(change (2+y)%nat with (2+S (S t))%nat;exact D)
   l w (olderGap k g r) W) as (u & x & P1 & P2 & P3 & _ & R1).
 destruct C as (L & B & V0).
 destruct (lin3e222_values.carry_checked k (i+6) (2+y) w u x g l (blocks k (i+6) y) r
   (k+4) (k+4) 0 K W (conj P1 (conj P2 P3)) L B V0 O) as (Pos & s & m & T & R2).
 split;[exact Pos|]. exists s,m. exact (conj T (progress_trans _ _ _ _ R1 R2)).
Qed.
Theorem full_ceiling k i t :
 (3<=k)%nat -> mergeFull k i t ->
 let x:=remT k i (2+t) in
 outputPsi k x+5*outputMass k x+60<=15*(64*p4 (upperP k)).
Proof.
 intros K H x. pose proof (proj1 (full_input k i t K H)) as C.
 destruct (base_rem _ _ _ K C) as (B1 & B2 & B3).
 destruct C as (_ & M & E).
 destruct (merged_rem _ _ _ K M) as (b0 & b1 & _).
 pose proof (enabled_rem _ _ _ K E) as c0.
 destruct H as (_ & _ & F). unfold deficit in F.
 change (2+S t)%nat with (S (2+t)) in *. change (2+S (S t))%nat with (S (S (2+t))) in F.
 rewrite B1 in b0,b1. rewrite B2 in c0. rewrite B3 in F. fold x in b0,b1,c0,F.
 pose proof (lin3e42_fast.regA_PL k 0 K) as R. change (lin3e38_lvl.PL k 0) with (PK k) in R.
 assert (X:0<=childR k x<=6*4^Z.of_nat (PK k)).
 { pose proof (hcr0_K k K). split;[unfold childR;lia|lia]. }
 pose proof (contact_line (PK k) _ _ _ (outputPsi k x+5*outputMass k x) R
   (scale_four k K) b0 b1 c0 X) as Q.
 cbv zeta in Q. destruct Q as (_ & U & _).
 - unfold outputPsi,outputMass,deltaIn,lin3e229_hit.hitCost,lin3e227_upper.tollL,lin3e237_value.pc3. ring.
 - change (Pnx (PK k)) with (upperP k) in U. pose proof (four_pos (upperP k)). lia.
Qed.
Theorem full_cap k i t s m :
 (3<=k)%nat -> mergeFull k i t -> carryData k i t s m ->
 (L6K k<=bigToken s m-2)%N /\ Z.of_N (bigToken s m-2)<=64*p4 (upperP k).
Proof.
 intros K H C. pose proof (full_input k i t K H) as G.
 pose proof (full_ceiling k i t K H) as X. cbv zeta in X.
 pose proof (token_floor _ _ _ _ _ _ K (proj2 G) C) as F.
 pose proof (token_value _ _ _ _ _ _ C) as V.
 destruct (base_child _ _ _ K (proj1 G)) as (P & M). rewrite P,M in V.
 split.
 - rewrite lin3e0_fastphi.LpF_eq. pose proof (lin3e17_law.LpN_Z (PK k)) as L. rewrite Nat2Z.inj_succ,Z.pow_succ_r in L by lia. pose proof (Z.pow_nonneg 4 (Z.of_nat (PK k)) ltac:(lia)). lia.
 - pose proof (Z.pow_nonneg 4 (Z.of_nat (PK k)) ltac:(lia)). lia.
Qed.
End lin3xs8_cap.

Module lin3xs8_ftail.
Import lin3e526_path lin3r_rules lin3r_round lin3b2_rle lin3e9_inv lin3e20_asc lin3e20_zone lin3e672_lean lin3e93_sweep lin3h05_origin lin3e223_cycle
 lin3e700_cross lin3e787_stop lin3e787_after lin3e221_loop lin3e223_place lin3e223_token lin3e227_relay lin3h94_tail lin3e704_hidden lin3e703_open
 lin3e221_blocks lin3e137_cnt lin3e83_law lin3e224_class lin3e92_inv lin3e36_res lin3e36_resK lin3e96_ind lin3e368_origin lin3e37_lean lin3e222_child
 lin3e224_balance.
Local Open Scope nat_scope.
Local Opaque upperP.
Lemma left_next o n Fb Q : let ka:=level n in let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 first_dateO o ka<=S Q ->
 freeLeftO o n Fb (S Q)=ls (restAt ka o (cntA (S n) o) (fourMore (pairsO o Q)) (Lres (S n) Fb)) (btoks (blocks ka (j+6) (S (S d)))).
Proof.
 intros ka j d L2. destruct (next_date o Q) as (Nk & Ni & Nt).
 unfold freeLeftO. fold ka. rewrite (proj2 (Nat.ltb_ge _ _) L2). cbv zeta. rewrite Nk.
 replace (indexO o (S Q)+8+6) with (j+6) by (rewrite Ni;unfold j,nextEight;lia).
 replace (S (S (S (S (countO o (S Q)))))) with (S (S d)) by (rewrite Nt;unfold d,twoExtra;lia).
 reflexivity.
Qed.
Lemma balance_next o ka Q g b : gates ka (indexO o Q+8) (S (S (countO o Q))) -> 3<=ka ->
 (g-b=upperBalance ka (remT ka (indexO o Q+8) (2+S (S (countO o Q)))) (remT ka (nextEight (indexO o Q+8)) (2+twoExtra (S (S (countO o Q))))))%Z ->
 g=(atDateO o ka (S Q)+b)%Z.
Proof.
 intros A K D. destruct (next_date o Q) as (Nk & Ni & Nt).
 unfold atDateO. rewrite Ni,Nt. unfold balanceAt,balanced.
 rewrite <-(lin3e224_class.cycle_shift ka (nextEight (indexO o Q)) (twoExtra (countO o Q)) K A).
 unfold nextEight,twoExtra in *. lia.
Qed.
(* From the pair's site to the trail for the full merge, for any origin (pinch, fold, child: false; line: true). *)
Theorem tail_fullO o n Fb Q (Rr Y T:list run) z post c :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S (S (S k))) in let a:=trailIndexO ka o h in
 first_dateO o ka<=Q -> 2*k+12<=cntA (S n) o ->
 fitsK ka (pairBase ka o k+10) ->
 lin3xs8_full.mergeFull ka j d ->
 lin3i39_tail.beforeShiftO o n Fb Q (den Rr 0inf) c ->
 den Rr 0inf=denZ (upperP ka) z Y ->
 walks (upperP ka) (atDateO o ka (S Q)) z Y post T ->
 exists g dst,c -[tm]->+ dst /\ (L6K ka<=g)%N /\ (Z.of_N g<=64*p4 (upperP ka))%Z /\
  tailAtO o n (Lres (S n) Fb) h a (S (S d)) g (runsZ (upperP ka) post T) dst.
Proof.
 intros ka k j d h a L Room2 F Lift Bf Er W.
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (proj1 Lift) as Test.
 destruct (lin3v20_arrive.stop_arrival o n Fb Q Rr MergeFour c L Room2 F Test (proj1 (proj1 (proj1 Lift))) Bf)
  as (A & s & x & mid2 & Path0 & C & Bound & After & Ej).
 fold ka k j d in A,C,Bound,After,Ej. set (w:=lowerGap ka j d (bigToken s x)) in *.
 cbv beta iota zeta delta [afterFirst lin3e700_cross.fourthArrival] in After. fold ka in After. rewrite Ej in After. fold j w in After.
 destruct After as (Funded & Data & ->).
 set (g0:=cycleRear ka j d w) in *.
 set (left:=restAt ka o (cntA (S n) o) (fourMore k) (Lres (S n) Fb)) in *.
 destruct (lin3xs8_cap.full_ascend ka j d left (den Rr 0inf) g0 K Lift Funded Data) as (Pos & v & y & Cv & Asc).
 pose proof (lin3xs8_full.full_input ka j d K Lift) as H1.
 pose proof (lin3xs8_bal.carry_balance_w ka _ _ j d s x v y K (ordinary_gates _ _ _ K A) H1 C Cv) as D.
 unfold lin3e223_eight.newGap,lin3e223_return.upperReturn in D. fold w in D. fold g0 in D.
 pose proof (balance_next o ka Q _ _ A K D) as D2. clear D.
 pose proof (proj1 Cv) as I. rewrite upperSize in D2,I.
 destruct (lin3xs8_cap.full_cap ka j d v y K Lift Cv) as (Pay & Cap).
 assert (L2:first_dateO o ka<=S Q) by lia.
 rewrite Er in Asc,Path0.
 unfold ascent in Asc. rewrite upperSize in Asc.
 specialize (W (Z.of_N (bigToken v y)) (N.of_nat (afterChild ka g0)) v y I eq_refl
   ltac:(rewrite nat_N_Z;exact D2)).
 rewrite N2Z.id in W.
 destruct (W (lin3e526_path.freeLeftO o n Fb (S Q))) as (Bs2 & b2 & R2 & Run2 & Ge2 & B2 & Gap2).
 assert (Ec:freeLeftO o n Fb (S Q)=ls left (btoks (blocks ka (j+6) (S (S d))))).
 { exact (left_next o n Fb Q L2). }
 rewrite Ec in Run2.
 destruct (lin3h96_stop.stop_index o n Q 4 h (S (S d)) L ltac:(unfold h;fold k;lia) ltac:(fold d;lia) ltac:(fold d;lia)) as (_ & A4 & X & Ei8 & _ & _ & Exp).
 fold ka a j d in A4,X,Ei8,Exp.
 assert (Facts:i0K ka+(a-2)=j+6 /\ a<=pairBase ka o k+10) by (unfold pairBase;rewrite Ej;clear - A4 Ei8;lia).
 destruct Facts as (Ei & Ea).
 destruct Lift as ((_ & _ & _ & En & NoPay) & V & _).
 assert (V1:valOKh ka (j+6) (S (S d)+1)) by (unfold valOKh in *;lia).
 pose proof (proj2 (lin3e221_blocks.enable_down ka (j+6) _ (S (S d)+1) K En ltac:(clear - d;lia))) as CapT.
 pose proof (hidden_trail ka (pairBase ka o k+10) a (S (S d)) (bigToken v y-2)%N (runsZ (upperP ka) post T)
    left Bs2 b2 R2 K F ltac:(clear - A4 Ea a k ka;lia) ltac:(clear - d;lia)) as Start.
 cbv zeta in Start. rewrite Ei in Start. specialize (Start V1 CapT Ge2 B2 Gap2).
 destruct (lin3h96_stop.stop_price ka (j+6) (S (S d)) K V NoPay) as (P0 & P160).
 rewrite <-Ei in P160.
 assert (N:2*h+4<=cntA (S n) o) by (unfold h;(clear - Room2 k;lia)).
 assert (Price:(2^pK ka<=1280*Yq ka (i0K ka+(a-2)) (2+S (S d)))%Z) by (clear - A4 P0 P160 a d ka;lia).
 pose proof (lin3h96_stop.stop_fits o n h (S (S d)) A4 X N ltac:(clear;lia) Exp P160) as Fits.
 destruct (lin3v09_head.cross_core o n (Lres (S n) Fb) h a (S (S d)) _ _ _ A4 ltac:(clear - d;lia) X N Exp Price (or_introl Fits) Pay Start)
   as (dst & Run & End).
 exists (bigToken v y-2)%N,dst.
 split;[|split;[exact Pay|split;[exact Cap|exact End]]].
 refine (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ (progress_trans _ _ _ _ Path0 Asc) _) Run).
 unfold Arr in Run2. rewrite Nat2N.id,lin3d31_orbit.phiO_N in Run2. exact Run2.
Qed.
End lin3xs8_ftail.

Module lin3xt6_gap.
(* The room estimate depends on the two indices and the size of Yq.
   It applies to the last contact of level four as well as later routes. *)
Import lin3e35_kap lin3e37_lean lin3e83_law lin3e92_crossz lin3e92_inv lin3e93_sweep lin3e220_choice.
Local Open Scope Z_scope.
Section Gap.
Variables (k i t:nat).
Hypothesis K : (3<=k)%nat.
Hypothesis Vh : valOKh k i (2+t).
Hypothesis Cap : capK k<=tokJ k i (2+t).
Let g := N.of_nat (countM k i (2+t)+3).
Lemma gap_any : 128*(p4 (PK k)*p4 (PK k))<=Z.of_N g.
Proof.
 exact (proj1 (proj2 (lin3v04_gain.gain_res k i t K (conj (valOKh_valOK k K _ _ Vh) Cap)))).
Qed.
Hypothesis T1 : (1<=t)%nat.
Hypothesis Low : 2^pK k<=1280*Yq k i (2+t).
Theorem room_any : lin3v09_head.exactRoom k i t g /\ p4 (P0K k)<=Z.of_N (lin3v21_three.leanGap k i t g).
Proof.
 pose proof (lin3x75_room.refused_token k i t K T1 (valOKh_exp k K _ _ Vh) Low) as C.
 rewrite lin3x75_room.cap_small in C. pose proof gap_any as G.
 unfold lin3v09_head.exactRoom,lin3v21_three.leanGap.
 pose proof (Z.mul_div_le (tokJ k (i+2) (t+2)-14) 3 ltac:(lia)) as D.
 pose proof (lin3e216_room.compare_p4 (P0K k) (PK k) ltac:(unfold PK;lia)) as U.
 assert (F4:4096<=p4 (PK k)).
 { pose proof (lin3e216_room.compare_p4 6 (PK k) ltac:(unfold PK;pose proof (proj1 (lin3e707_token.large_scale k K));lia)) as V. change (p4 6) with 4096 in V. exact V. }
 assert (Bg:11*p4 (PK k)+64+p4 (P0K k)<=Z.of_N g) by (clear - G F4 U;nia).
 pose proof (proj1 (proj2 (lin3e707_token.large_scale k K))) as F0. clear - C D Bg F4 U F0. split;[lia|]. rewrite Z2N.id by lia. lia.
Qed.
Theorem pay_any : (L6K k<=g)%N.
Proof.
 pose proof gap_any as Hg. destruct (lin3e707_token.last_gap k K) as (Br & _). destruct Br as (_ & Br).
 destruct (lin3e707_token.large_scale k K) as (_ & B1 & B2).
 clear - Hg B1 B2 Br. nia.
Qed.
End Gap.
End lin3xt6_gap.

Module lin3zl4_gap.
(* Level 4 uses the same gap estimate as later levels. Only the two
   bounds on Yq and the room at the head depend on this contact. *)
Import lin3f01_tight lin3e83_law lin3e92_inv lin3e93_sweep lin3e35_kap.
Local Open Scope Z_scope.
Lemma gap4 : lin3f01_site.threeRoom 0 49 /\
 p4 (P0K 4)<=Z.of_N (lin3v21_three.leanGap 4 430 106
   (N.of_nat (lin3e220_choice.countM 4 430 108+3))).
Proof.
 assert (V:valOKh 4 430 108) by (vm_compute;discriminate).
 assert (L:2^pK 4<=1280*Yq 4 430 108) by (vm_compute;discriminate).
 assert (U:5*Yq 4 430 108<2^pK 4) by (vm_compute;reflexivity).
 pose proof (lin3e134_tok.cross_Y 4 ltac:(clear;lia) 430 108 ltac:(clear;lia)
   (valOKh_exp 4 ltac:(clear;lia) _ _ V)) as C.
 destruct (lin3xt6_gap.room_any 4 430 106 ltac:(clear;lia) V (proj2 C U) ltac:(clear;lia) L) as (Room & Gap).
 split; [right;exact Room|exact Gap].
Qed.
Local Open Scope nat_scope.
Lemma head4 : 106<firstCount 4 21%Z 1 26+2 /\ firstTag 4 21%Z 1 26<>None.
Proof. split; [apply Nat.ltb_lt; vm_compute; reflexivity|vm_compute; discriminate]. Qed.
End lin3zl4_gap.

Module lin3xe0_num.
(* The powers of 4 at PK and P0K in a = 2^pK k: 4^PK = 16 a^4, 4^P0K = a^2 (p4PK, p4P0), for every level. *)
Import Individual62 lin3e35_kap lin3e83_law lin3e92_crossz lin3e93_sweep.
Local Open Scope Z_scope.
Section Num.
Variable k : nat.
Hypothesis K7 : (6<=k)%nat.
Notation a := (2^pK k).
Lemma a_big : 1048576<=a /\ 64*pK k<=a.
Proof.
 pose proof (pK_big k ltac:(lia)) as P.
 split;[change 1048576 with (2^20);apply Z.pow_le_mono_r;lia|].
 replace (pK k) with (6+(pK k-6)) at 2 by lia. rewrite Z.pow_add_r by lia. change (2^6) with 64.
 assert (Q:pK k-20<=2^(pK k-20)) by (apply Z.lt_le_incl,Z.pow_gt_lin_r;lia).
 replace (pK k-6) with (14+(pK k-20)) by lia. rewrite Z.pow_add_r by lia. change (2^14) with 16384. lia.
Qed.
Lemma four_pow n : Z.of_nat n=2*pK k+0 -> 4^Z.of_nat n=a*a*a*a.
Proof.
 intro E. rewrite E. change 4 with (2^2). rewrite <-Z.pow_mul_r by (unfold pK;lia). rewrite <-!Z.pow_add_r by (unfold pK;lia). f_equal. ring.
Qed.
Lemma p4PK : p4 (PK k)=16*(a*a*a*a).
Proof. rewrite p4_eq. replace (Z.of_nat (PK k)) with (Z.of_nat (2+2*P0K k)) by (unfold PK;lia). rewrite Nat2Z.inj_add,Z.pow_add_r by lia. rewrite (four_pow (2*P0K k)) by (unfold pK;lia). reflexivity. Qed.
Lemma p4P0 : p4 (P0K k)=a*a.
Proof. rewrite lin3e123_chk.p4_powz. rewrite <-Z.pow_add_r by (unfold pK;lia). f_equal. unfold pK. lia. Qed.

End Num.
End lin3xe0_num.

Module lin3xu6_ser.
(* The trail head is lean and the trail is a lean series, from the price of the tail pair alone: 960*Y < 2^pK <= 1280*Y with Y = Yq k i (2+t) at the pair's own indices (this is 15/4 < R <= 5 at every Cross stop),
   and 4^P0 cells left behind the lean unit.  Both origins use the same calculation. *)
Import lin3e221_loop lin3r_rules lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e35_kap
 lin3e92_crossz lin3e478_moves lin3f01_tight lin3e93_sweep lin3e707_token lin3v21_tight lin3h94_tail.
Local Open Scope nat_scope.
Local Notation leanGap := lin3v21_fser.leanGap.
Lemma room_exact ka i t g : 3<=ka -> (p4 (P0K ka)<=Z.of_N (leanGap ka i t g))%Z -> lin3v09_head.exactRoom ka i t g.
Proof. intros K H. pose proof (proj1 (proj2 (lin3e707_token.large_scale ka ltac:(lia)))) as Big. unfold lin3v09_head.exactRoom. unfold leanGap in H. lia. Qed.
Theorem series_lean_at o n h a t g :
 let k:=level n in let m:=S n in let u:=turnsLeftO o m h in let i:=i0K k+(a-2) in
 3<=k -> 4<=a -> firstIndex o h=i0K k+a -> 2*h+4<=cntA m o -> 2<=t -> expOK i (2+t) ->
 (960*Yq k i (2+t)<2^pK k)%Z -> (2^pK k<=1280*Yq k i (2+t))%Z ->
 (capK k<=tokJ k i (t+1))%Z -> (L6K k<=g)%N -> (lin3e93_sweep.p4 (P0K k)<=Z.of_N (leanGap k i t g))%Z ->
 seriesT k (leanGap k i t g) t (tailSeedO o m+1) u (trlO k i t g [] (plan k (tailOffsetO o m) (u-1))) /\ (14<tokJ k (i+2) (t+2))%Z.
Proof.
 intros k m u i K A4 Xa N T2 Ex Lo Hi C Pay Lr.
 assert (M:m+3=k) by (unfold m,k,level;lia).
 destruct (turns_specO o m h N) as (Up & L). fold u in Up,L.
 assert (Z:cntA m o+origin o=i+2+2*u+leftCountO o m) by (unfold firstIndex in Xa;unfold i;lia).
 pose proof (align_lastO o m i u Z) as H. rewrite M in H.
 destruct (seed_casesO o m) as (B & D). rewrite M in D.
 pose proof (lin3e134_tok.Yq_j1 k K i (1+t) ltac:(lia) ltac:(unfold lin3e134_tok.expZ,expOK in *;(clear - A4 Ex L T2 Z i m u; lia))) as J. change (S (1+t)) with (2+t) in J.
 destruct u as [|v] eqn:Eu;[lia|]. replace (S v-1) with v in * by (clear - A4; lia).
 pose proof (lin3w26_lean.count_above k i t _ _ v B D ltac:(lia) Ex H ltac:(lia)) as Low.
 pose proof (count_tight k i t _ _ v B D Ex H Hi) as Ct.
 assert (Exp:expOK i (t+1)) by (unfold expOK in *;lia).
 assert (Tg:firstTag k (tailOffsetO o m) (tailSeedO o m) v<>None).
 { unfold firstTag.
   destruct (lin3e478_seed.all_schedules k (tailOffsetO o m) (tailSeedO o m) v B D) as (_ & (X0 & _) & _).
   apply lin3w26_lean.tag_lean;[|exact X0].
   replace (firstCount k (tailOffsetO o m) (tailSeedO o m) v+1)%nat with t by lia.
   destruct (lin3w26_lean.price_split k i t (lin3e478_seed.start_at k (tailOffsetO o m)+8*Z.of_nat v) Ex ltac:(lia) X0) as (e & P & Q1 & Q2).
   apply (Z.mul_lt_mono_pos_r (2^e) _ _ P). (clear - A4 H Lo Q1 Q2 X0 i k m; lia). }
 destruct (firstTag k (tailOffsetO o m) (tailSeedO o m) v) as [p|] eqn:Tp;[|exfalso;exact (Tg eq_refl)].
 pose proof (room_exact k i t g K Lr) as Rm.
 exact (plan_seriesT k _ _ v i t g p K B D ltac:(lia) Tp (or_intror Rm) H Exp Pay C).
Qed.
End lin3xu6_ser.
