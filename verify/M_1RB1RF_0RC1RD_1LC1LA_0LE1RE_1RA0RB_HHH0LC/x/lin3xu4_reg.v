From BusyCoq Require Individual62 TM.
From L3 Require lin3xp0_site lin3xp0_three.
From L3 Require lin3b2_rle lin3e136_foldv lin3e137_cnt lin3e20_zone lin3e220_choice lin3e221_loop lin3e223_place lin3e223_token lin3e35_kap lin3e368_origin lin3e36_res lin3e456_mar lin3e699_guard lin3e700_space lin3e705_end lin3e712_rest lin3e731_render lin3e787_stop lin3e91_chain lin3e93_sweep lin3f01_enter lin3f01_site lin3f15_child lin3i03_meter lin3i05_law lin3i08_pass lin3r_rules lin3v04_pass lin3v09_site lin3v16_threes lin3v21_three.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e712_rest lin3e137_cnt lin3e220_choice lin3e223_token lin3e223_place lin3e368_origin lin3e36_res lin3e35_kap lin3e700_space lin3e705_end lin3e91_chain lin3e787_stop lin3f01_enter lin3e699_guard lin3f01_site lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3e705_end lin3f01_site lin3e136_foldv lin3e731_render lin3e699_guard lin3e712_rest lin3f15_child lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque previousGaps.
From L3 Require Import lin3e20_zone lin3e223_place lin3e456_mar lin3e705_end lin3f01_site lin3e787_stop lin3e700_space lin3e712_rest lin3i05_law lin3i08_pass lin3i03_meter lin3e731_render lin3e136_foldv lin3f01_enter lin3f15_child lin3e220_choice lin3v04_pass lin3e93_sweep.
Local Open Scope nat_scope.
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e196_num lin3e196_train lin3e20_zone lin3e212_short lin3e221_loop lin3e223_place lin3e227_relay lin3e257_measured lin3e35_kap lin3e395_band lin3e456_mar lin3e504_hist lin3e56_memo lin3e659_bound lin3e671_law lin3e699_guard lin3e700_space lin3e705_end lin3e707_token lin3e712_rest lin3e714_train lin3e715_saved lin3e72_ind lin3e787_stop lin3e83_law lin3e91_chain lin3e93_sweep lin3f01_guard lin3f01_site lin3f27_link lin3h97_link lin3i03_front lin3i03_meter lin3i08_pass lin3i08_root lin3i18_cap lin3i47_metfront lin3r_rules lin3v04_band lin3v04_pass lin3v05_end lin3v05_step lin3v06_coarse lin3v08_exit lin3v08_fold lin3v08_size lin3v09_site lin3v14_cross lin3v14_face lin3v14_pinchs lin3v14_twin lin3v15_faceg lin3v15_last lin3v15_turn lin3v16_cthree lin3v16_four lin3v16_modes lin3v21_cthree lin3v21_four lin3w23_marker lin3w24_room lin3w26_lean lin3w48_c_w16_fold lin3w48_c_w20_pinch30 lin3w48_c_w23_pinch1 lin3w48_c_w24_fold lin3x05_last lin3x05_merge lin3x05_pass lin3x05_site lin3y03_num.
From L3 Require lin3xp0_stop lin3xn0_fold lin3xq9_fold lin3e36_res lin3f01_enter lin3ex4_pass lin3w48_c_w16_fold lin3xp0_site lin3xp0_read lin3v21_cthree lin3v15_turn lin3e715_saved.
From L3 Require lin3xt6_core lin3xt6_route lin3xt6_three lin3xp0_three lin3xp0_threes lin3xp0_read lin3xp0_stop lin3xq9_fold lin3xq9_stop lin3i47_metfront lin3v04_pass lin3i08_pass lin3e395_band lin3e456_mar lin3xn0_fold lin3v21_cthree.
From L3 Require Import lin3xt6_core lin3xt6_route lin3xt6_three.
Local Notation uT := lin3v08_fold.uT.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation lowD := lin3e257_measured.lowD.
Local Open Scope nat_scope.
Local Transparent upperP.
From L3 Require Import lin3xt6_reg.
From L3 Require lin3xu4_site lin3xu4_route lin3xu4_walk lin3xs4_stop lin3xi9_pass lin3xh4_pass lin3w60_band lin3v04_band lin3e701_range lin3e699_pin lin3e134_tok lin3v08_exit lin3ex4_pass lin3e37_lean lin3e96_ind lin3f01_trail lin3f01_enter lin3e20_zone lin3h05_origin lin3e227_relay lin3e700_space lin3f01_site.
(* lin3xu4_reg: THE BAND wordTwo (352 < 15 A/X <= 472, R from 5.085 to 6.818; it meets fullBand with nothing between) AND THE REGULAR STOP for the pinch and the fold,
   any rear (free, occupied, empty root), any parity of the last turn.  One proof over lin3xt6_reg.RegRoute. *)
Definition wordTwo k q := let x:=(1021*lin3e699_pin.measured k q)%Z in (2401*x<=472*2^lin3e83_law.pK k /\ 11*2^lin3e83_law.pK k<75*x)%Z.
Lemma word_two_stop k q : wordTwo k q -> lin3e787_stop.chooseStop k q=lin3e787_stop.MergeTwo.
Proof.
 unfold wordTwo,lin3e787_stop.chooseStop. cbv zeta. intros [A B].
 assert (0<lin3e699_pin.measured k q)%Z by (pose proof (Z.pow_nonneg 2 (lin3e83_law.pK k) ltac:(lia));lia).
 repeat match goal with |- context [(?x <=? ?y)%Z] => destruct (Z.leb_spec x y);[lia|] end.
 destruct (Z.leb_spec (2^lin3e83_law.pK k) (160*1021*lin3e699_pin.measured k q));[reflexivity|lia].
Qed.
(* the old bands are inside; and nothing is left between the full merge and this band *)
Lemma short_in k q : lin3xi9_pass.shortTwo k q -> wordTwo k q.
Proof.
 pose proof (Z.pow_nonneg 2 (lin3e83_law.pK k) ltac:(lia)) as P.
 unfold wordTwo. intros [[A B]|[A B]];cbv zeta in A,B |- *;split;lia.
Qed.
Lemma full_or_word k q : (0<=lin3e83_law.pK k)%Z -> (2^lin3e83_law.pK k<=160*(1021*lin3e699_pin.measured k q))%Z -> (2401*(1021*lin3e699_pin.measured k q)<=472*2^lin3e83_law.pK k)%Z ->
 lin3v04_band.fullBand k q \/ wordTwo k q.
Proof.
 intros P0 L U. unfold lin3v04_band.fullBand,wordTwo. cbv zeta. set (x:=(1021*lin3e699_pin.measured k q)%Z) in *.
 destruct (Z_lt_le_dec (75*x) (11*2^lin3e83_law.pK k)) as [A|A];[left;lia|right]. split;[exact U|].
 destruct (Z.eq_dec (11*2^lin3e83_law.pK k) (75*x)) as [E|E];[exfalso|lia].
 assert (M:(2^lin3e83_law.pK k mod 3=0)%Z).
 { assert (D:(2^lin3e83_law.pK k=3*(25*x-3*2^lin3e83_law.pK k)+2^lin3e83_law.pK k-(75*x-9*2^lin3e83_law.pK k)+0)%Z) by lia.
   assert (D2:(2^lin3e83_law.pK k=3*(-25*x+4*2^lin3e83_law.pK k))%Z) by lia. rewrite D2. rewrite Z.mul_comm. apply Z.mod_mul. lia. }
 clear - M P0. revert M. generalize (lin3e83_law.pK k) P0. clear. intros p P0.
 pattern p. apply natlike_ind;[discriminate| |exact P0]. intros y Hy IH M. apply IH.
 rewrite Z.pow_succ_r in M by exact Hy. pose proof (Z.div_mod (2*2^y) 3 ltac:(lia)). pose proof (Z.div_mod (2^y) 3 ltac:(lia)). pose proof (Z.mod_pos_bound (2^y) 3 ltac:(lia)). lia.
Qed.
Theorem word_two_deficit k : 7<=k ->
 let q:=lastTurn k in let j:=firstIndex false (18+4*q) in let d:=3+2*(q+2) in
 wordTwo k q ->
 (352*4^Z.of_nat (PK k)<15*lin3e701_range.deficit k (j+2) (2+S d)<=472*4^Z.of_nat (PK k))%Z.
Proof.
 intros K q j d [Hi Lo]. destruct (lin3v04_band.pair_two_price k K) as [E Y]. fold q j d in E,Y.
 destruct (lin3v04_band.deficit_Y k (j+2) (2+S d) ltac:(lia) ltac:(lia) E) as (z & Z0 & U & H3 & ->).
 rewrite Z0 in Y. rewrite <-Y in Lo,Hi.
 split.
 - exact (lin3xh4_pass.edge_mid _ _ z _ (proj1 (lin3e134_tok.A_big k ltac:(lia))) (lin3e134_tok.u_le k ltac:(lia)) U H3 Lo).
 - exact (lin3w60_band.edge_sw_hi _ _ z _ (proj1 (lin3e134_tok.A_big k ltac:(lia))) (lin3e134_tok.u_le k ltac:(lia)) U H3 Hi).
Qed.
(* pair site to route exit, route a variable, origin false *)
Theorem word_exit_route n (RT:Route false n) rear src : let m:=S n in let k:=level n in let q:=lastTurn k in let h:=18+4*q+2 in let u:=turnsLeft m h in
 7<=k -> wordTwo k q -> 4<=u -> lin3xs4_stop.siteR n rear src ->
 exists v R mid,src -[tm]->+ mid /\ (lin3e37_lean.L6K k<=v)%N /\ lin3f01_trail.tailAt n (lin3e96_ind.Lres m (Fb1R m)) h (lin3f01_enter.trailIndex k h) (S (3+2*(q+2))) v R mid /\
  rt_land RT (Fb1R m) h (lin3f01_enter.trailIndex k h) (S (3+2*(q+2))) v R (lin3xu4_route.wordP RT u (S (3+2*(q+2)))) (lin3e20_zone.trailRuns (previousGaps k q) rear).
Proof.
 intros m k q h u K7 B U4 Site.
 pose proof (word_two_stop _ _ B) as Stop.
 destruct (lin3xu4_site.site_word n rear src K7 Stop (word_two_deficit k K7 B) Site) as (v & g & rest & Rt & mid & Run & Pay & Bv & Bg & Rg & HR & At & Wp).
 fold k q in Pay,Bv,Bg,HR,At,Wp.
 pose proof Site as (Test & _). fold k q in Test. rewrite Stop in Test.
 pose proof (lin3f01_site.last_room n K7) as Room2. fold k q in Room2.
 pose proof (proj1 (lin3e700_space.room_to_cross n K7)) as L. fold k q in L.
 pose proof (lin3xu4_route.word_route false n RT (Fb1R m) q v g rest Rt (lin3e20_zone.trailRuns (previousGaps k q) rear)) as T. cbv zeta in T. fold k in T.
 assert (Ej:lin3e227_relay.nextEight (lin3h05_origin.indexO false q+8)=20+8*(q+2)) by (unfold lin3e227_relay.nextEight,lin3h05_origin.indexO;cbn [origin];lia).
 assert (Ed:lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO false q)))=3+2*(q+2)) by (unfold lin3e227_relay.twoExtra,lin3h05_origin.countO;cbn [origin];lia).
 rewrite Ej,Ed in T.
 assert (Eh:h=S (S (18+4*q))) by (unfold h;clear;lia).
 assert (U4':4<=lin3h94_tail.turnsLeftO false (S n) (S (S (18+4*q)))) by (rewrite <-Eh;exact U4).
 specialize (T L Room2 Test U4' Pay Bv Bg Rg HR Wp).
 exists v,(lin3e20_zone.trailRuns [g] Rt),mid. unfold u. rewrite Eh. split;[exact Run|]. split;[exact Pay|]. split;[exact At|]. exact T.
Qed.
Definition wordQ n (RT:Route false n) := let k:=level n in lin3xu4_route.wordW RT (uT n) (S (3+2*(lastTurn k+2))).
Theorem word_reading_reg n RT M : RegRoute n RT M -> let k:=level n in let q:=lastTurn k in
 7<=k -> wordTwo k q -> 4<=uT n -> wordQ n RT+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+1<=lin3e714_train.limit (upperP k) ->
 lin3xs4_stop.onePass n (M (Fb1R (S n))) lin3f27_link.F1 (wordQ n RT).
Proof.
 intros [Er Ex Ld] k q K7 B U4 Lim. unfold lin3xs4_stop.onePass. cbv zeta. intros rear c Site.
 destruct (word_exit_route n RT rear c K7 B U4 Site) as (v & R & mid & Run & Pay & At & T). fold k q in Run,Pay,At,T.
 destruct (Ld _ _ _ _ _ _ _ _ T mid At) as (dst & Run2 & At2).
 unfold lin3xu4_route.wordP in At2. rewrite Er,Ex in At2.
 change (lin3xu4_route.wordW RT (turnsLeft (S n) (18+4*q+2)) (S (3+2*(q+2)))) with (wordQ n RT) in At2.
 pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tg0.
 pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(fold k;lia))) as Big.
 assert (Q64:64<=wordQ n RT) by (unfold wordQ,lin3xu4_route.wordW,PK in *;clear - Sz Tg0 Big U4;lia).
 destruct (lin3xi9_pass.read_saved n _ _ rear dst K7 Q64 Lim At2) as (e & R3 & At3).
 exists e. split;[|exact At3]. exact (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ Run Run2) R3).
Qed.
Theorem word_stop_reg n z RT M h : RegRoute n RT M -> let k:=level n in let q:=lastTurn k in
 k=z+7 -> wordTwo k q -> lin3ex4_pass.sizeP n z (M (Fb1R (S n))) lin3f27_link.F1 (wordQ n RT) h -> lin3xs4_stop.onePass n (M (Fb1R (S n))) lin3f27_link.F1 (wordQ n RT).
Proof.
 intros RG k q Kz B Sz. exact (word_reading_reg n RT M RG ltac:(fold k;clear - Kz;lia) B (lin3v15_turn.turns_four_any n z Kz) (lin3xi9_pass.size_room n z _ _ _ _ Kz Sz)).
Qed.
(* the two regular routes with their sizes (the sizes of the old laws) *)
Lemma pinch_wordQ n Ev Two : wordQ n (route_odd n Ev Two)=lin3v14_twin.qeMP n.
Proof.
 rewrite lin3xi9_pass.pinch_qe. unfold wordQ,lin3xu4_route.wordW,route_odd. cbn [rt_w rt_f]. unfold lin3h94_tail.tailSeedO.
 change (lin3h94_tail.leftCountO false (S n)) with (lin3e705_end.leftCount (S n)). rewrite Ev,Two. unfold lin3e709_walk.lastSide.
 destruct (Nat.even (uT n));cbn [xorb];lia.
Qed.
Lemma fold_wordQ n Ev One : wordQ n (route_even false n Ev One)=lin3xi9_pass.qeSF n.
Proof.
 unfold wordQ,lin3xu4_route.wordW,route_even,lin3xi9_pass.qeSF,lin3v08_exit.shortSize. cbv zeta. cbn [rt_w rt_f]. unfold lin3h94_tail.tailSeedO.
 rewrite Ev,One. unfold lin3e709_walk.lastSide. destruct (Nat.even (uT n));cbn [xorb];lia.
Qed.
Theorem word_stop_pinch n0 z : let n:=S n0 in let k:=level n in let q:=lastTurn k in k=z+7 -> 1<=z -> k mod 4=2 -> wordTwo k q -> lin3xs4_stop.StopOK n z (S q).
Proof.
 intros n k q Kz Z1 K4 B. assert (N4:4<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 pose proof (lin3ex4_pass.sweep_le n N4) as Sw. fold k in Sw.
 assert (Sz:lin3ex4_pass.sizeP n z (lin3i08_pass.startMeter (S n) (Fb1R (S n))) lin3f27_link.F1 (lin3v14_twin.qeMP n) (18+4*q+2)).
 { apply (lin3ex4_pass.size_of n z _ _ _ 2 (lin3e456_mar.sweep_size (S n)+3*PK k+9) (if Nat.even (uT n) then 8 else 7));[clear;lia|discriminate| | | | | |exact (lin3ex4_pass.cap_pinch n0 z K4 N4)];
   unfold lin3v14_twin.qeMP;cbv zeta;fold k q;change (turnsLeft (S n) (18+4*q+2)) with (uT n);destruct (Nat.even (uT n));try (clear;unfold lin3e456_mar.sweep_size,lin3e196_num.sizeC;lia);clear - Sw;lia. }
 pose proof (route_pinch n K4) as RT0. clear RT0.
 set (Ev:=proj1 (lin3i05_law.two_left n K4)). set (Two:=proj2 (lin3i05_law.two_left n K4)).
 do 4 eexists. split;[left;split;[reflexivity|]|exact Sz].
 rewrite <-(pinch_wordQ n Ev Two) in Sz|-*. exact (word_stop_reg n z _ _ _ (reg_pinch n Ev Two) Kz B Sz).
Qed.
Theorem word_stop_fold n0 z : let n:=S n0 in let k:=level n in let q:=lastTurn k in k=z+7 -> 1<=z -> k mod 4=3 -> wordTwo k q -> lin3xs4_stop.StopOK n z (S q).
Proof.
 intros n k q Kz Z1 K4 B. assert (N4:4<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 assert (Sz:lin3ex4_pass.sizeP n z (lin3e395_band.initial_width (S n) (Fb1R (S n))) lin3f27_link.F1 (lin3xi9_pass.qeSF n) (18+4*q+2)).
 { apply (lin3ex4_pass.size_of n z _ _ _ 2 (3*PK k+10) (if Nat.even (uT n) then 7 else 8));[clear;lia|discriminate| | | | | |exact (lin3ex4_pass.cap_fold n0 z K4 N4)];
   unfold lin3xi9_pass.qeSF,lin3v08_exit.shortSize;cbv zeta;fold k q;change (turnsLeft (S n) (18+4*q+2)) with (uT n);destruct (Nat.even (uT n));clear;lia. }
 set (Ev:=proj1 (lin3i16_three.three_left n K4)). set (One:=proj2 (lin3i16_three.three_left n K4)).
 do 4 eexists. split;[left;split;[reflexivity|]|exact Sz].
 rewrite <-(fold_wordQ n Ev One) in Sz|-*. exact (word_stop_reg n z _ _ _ (reg_fold n Ev One) Kz B Sz).
Qed.
