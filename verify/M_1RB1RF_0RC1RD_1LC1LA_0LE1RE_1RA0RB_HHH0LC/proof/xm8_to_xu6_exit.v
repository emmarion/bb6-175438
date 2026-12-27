(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 d28_to_d44_partial e105_to_e107_skel e105_to_e707_train e110_to_h08_path e111_to_e612_bound e115_to_e362_gate
 e12_to_e17_bval e131_to_f44_vnil e17_to_f74_low e184_to_e227_upper e197_to_e213_contact e200_to_i39_walk e202_to_i05_turn e20_to_ex5_tie
 e213_to_e220_choice e213_to_e221_partial e227_to_e335_child e232_to_e493_land e234_to_h08_back e239_to_e506_start e252_to_e391_range
 e259_to_i38_budget e308_factor_to_test e331_pack_to_pack e33_to_e115_p10 e343_to_e695_law e36_to_e78_old e395_to_e761_measure e445_to_i49_final
 e448_to_f23_slots e450_to_xi2_site e457_to_i08_pass e477_to_f03_head e499_to_e512_hit e51_to_e93_frz e544_to_h24_row e56_to_e57_ev e648_to_x93_return
 e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear e687_to_x04_spent e703_balance_to_balance e708_to_x04_series e714_to_x04_gap e715_to_v19_ctwo
 e72_to_e76_stop e734_to_x03_tape e736_to_x05_slot e741_to_v11_wordall e742_to_v05_band e74_to_e196_spill e756_to_i22_rear e758_to_i03_fold
 e774_to_xf2_cut e786_to_v10_fold e82_to_e456_cap e83_to_e89_tokj e84_to_e714_step e84_to_zq_form e89_to_e701_range e92_to_e509_factor ex1_to_ya1_cond
 ex4_to_xv5_root f11_to_f80_f12_child f14_to_v04_gain f14_to_v07_marg f14_to_v16_word f15_to_w59_price f17_to_h93_rows f55_to_w32_cstop
 h92_to_x75_band h94_to_x28_fser i02_to_v14_face i04_to_v06_grow i05_to_w59_pinchs i12_to_w12_guards i47_to_v14_pinchs v04_band_to_bsite
 v14_to_v15_turn v16_foldg_to_modes v16_to_xt6_lser v18_to_w43_level v20_to_xm9_room v21_cthree_to_cthree w12_to_w14_rootg w22_to_xh1_guard
 w26_to_xt4_ohead w41_to_xt7_root xd9_to_xv3_route xj2_to_xu6_route xp0_to_xt6_three.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xm8_facts.
(* Gates, room, turn count and the saved marker of a CrossTwo stop. They need only the stop itself, not the bound R <= 15/4. *)
Import lin3e659_bound lin3e257_measured lin3e668_law lin3e41_tow lin3e221_loop lin3r_rules lin3e20_zone lin3e227_relay lin3e699_guard lin3e671_law
 lin3e223_cycle lin3e223_place lin3e221_blocks lin3e83_law lin3e35_kap lin3e705_end lin3e787_stop lin3e504_hist lin3e137_cnt lin3e700_space
 lin3e716_iter.
Local Notation CrossTwo := lin3e787_stop.CrossTwo.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps lin3e786_switch.secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Theorem two_facts6 n z : let m:=S n in let k:=level n in let q:=lastTurn k in
 let d:=twoExtra (S (S (3+2*q))) in let j:=nextEight (20+8*q+8) in
 k=z+6 -> lin3e787_stop.chooseStop k q=CrossTwo ->
 partialSpace n q /\ 2*(18+4*q)+12<=cntA m false /\
 lin3e223_cycle.gates k (20+8*q+8) (S (S (3+2*q))) /\ enables k j d /\ 4<=turnsLeft m (S (18+4*q)) /\
 0<wideMarker (lowD k 3) (lin3e504_hist.due k 0) q.
Proof.
 intros m k q d j Kz Stop. assert (K:6<=k) by (clear - Kz;lia).
 pose proof (lin3e700_space.room_to_cross n K) as Room. pose proof (lin3f01_site.last_room n K) as Cnt. fold k in Room,Cnt. fold q in Room,Cnt.
 split;[exact Room|]. split;[exact Cnt|].
 split;[exact (lin3i09_gate.gates_last k K)|]. split;[exact (lin3i09_gate.enables_two k K Stop)|].
 split.
 - assert (N:n=z+2) by (unfold k,level in Kz;lia).
   destruct (lin3v05_front.cnt_closed m) as [C1 _].
   pose proof (lin3v06_coarse.dates_digits6 n z Kz) as D4. cbv zeta in D4. fold k in D4. fold q in D4.
   destruct (lin3w11_size.turns_near m q (S (18+4*q))) as (_ & T2).
   + pose proof (lin3v06_coarse.level_system6 n z Kz) as (_ & FZ & _). cbv zeta in FZ.
     replace (m+2) with (S (4+z)) in C1 by (unfold m;lia). rewrite Nat.pow_succ_r' in C1.
     assert (Em:m=z+3) by (unfold m;lia). revert C1 D4 FZ Em. generalize (4^(4+z)) (cntA m false). clear. intros. lia.
   + clear. lia.
   + pose proof (lin3v06_coarse.level_system6 n z Kz) as (_ & FZ & _). cbv zeta in FZ.
     replace (m+2) with (S (4+z)) in C1 by (unfold m;lia). rewrite Nat.pow_succ_r' in C1.
     assert (Em:m=z+3) by (unfold m;lia). revert C1 D4 FZ Em T2. generalize (4^(4+z)) (cntA m false) (turnsLeft m (S (18+4*q))). clear. intros. lia.
 - apply (lin3i09_last.two_marker k q K eq_refl).
   unfold lin3e787_stop.chooseStop in Stop. cbv zeta in Stop.
   repeat (match type of Stop with context[Z.leb ?x ?y]=>destruct (Z.leb_spec x y) end;try discriminate). assumption.
Qed.
Theorem two_facts n z : let m:=S n in let k:=level n in let q:=lastTurn k in
 let d:=twoExtra (S (S (3+2*q))) in let j:=nextEight (20+8*q+8) in
 k=z+7 -> lin3e787_stop.chooseStop k q=CrossTwo ->
 partialSpace n q /\ 2*(18+4*q)+12<=cntA m false /\
 lin3e223_cycle.gates k (20+8*q+8) (S (S (3+2*q))) /\ enables k j d /\ 4<=turnsLeft m (S (18+4*q)) /\
 0<wideMarker (lowD k 3) (lin3e504_hist.due k 0) q.
Proof.
 intros m k q d j Kz Stop. assert (K:7<=k) by (clear - Kz;lia).
 pose proof (lin3e700_space.room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K)) as Room. pose proof (lin3f01_site.last_room n (PeanoNat.Nat.lt_le_incl _ _ K)) as Cnt. fold k in Room,Cnt. fold q in Room,Cnt.
 split;[exact Room|]. split;[exact Cnt|].
 split;[exact (lin3i09_gate.gates_last k (PeanoNat.Nat.lt_le_incl _ _ K))|]. split;[exact (lin3i09_gate.enables_two k (PeanoNat.Nat.lt_le_incl _ _ K) Stop)|].
 split.
 - assert (N:n=z+3) by (unfold k,level in Kz;lia).
   destruct (lin3v05_front.cnt_closed m) as [C1 _].
   pose proof (lin3v06_coarse.dates_digits n z Kz) as (_ & _ & _ & D4). cbv zeta in D4. fold k in D4. fold q in D4.
   destruct (lin3w11_size.turns_near m q (S (18+4*q))) as (_ & T2).
   + pose proof (lin3v06_coarse.level_system n z Kz) as (_ & FZ & _). cbv zeta in FZ.
     replace (m+2) with (S (5+z)) in C1 by (unfold m;lia). rewrite Nat.pow_succ_r' in C1.
     assert (Em:m=z+4) by (unfold m;lia). revert C1 D4 FZ Em. generalize (4^(5+z)) (cntA m false). clear. intros. lia.
   + clear. lia.
   + pose proof (lin3v06_coarse.level_system n z Kz) as (_ & FZ & _). cbv zeta in FZ.
     replace (m+2) with (S (5+z)) in C1 by (unfold m;lia). rewrite Nat.pow_succ_r' in C1.
     assert (Em:m=z+4) by (unfold m;lia). revert C1 D4 FZ Em T2. generalize (4^(5+z)) (cntA m false) (turnsLeft m (S (18+4*q))). clear. intros. lia.
 - apply (lin3i09_last.two_marker k q (PeanoNat.Nat.lt_le_incl _ _ K) eq_refl).
   unfold lin3e787_stop.chooseStop in Stop. cbv zeta in Stop.
   repeat (match type of Stop with context[Z.leb ?x ?y]=>destruct (Z.leb_spec x y) end;try discriminate). assumption.
Qed.
End lin3xm8_facts.

Module lin3xp1_site.
(* from the pair's place to the trail for CrossOne without headFits (which fails for a lean head) and without any bound on R:
   the closing gap is bigToken - 2, and lin3x75_room.room_token (129) gives the lean place's room in it at every refused crossing. *)
Import lin3e221_loop lin3r_rules lin3r_round lin3k_phi lin3b2_rle lin3e9_inv lin3e20_zone lin3e699_guard lin3e712_rest lin3e787_visit lin3e37_lean
 lin3e137_cnt lin3e220_choice lin3e221_full lin3e222_pair lin3e223_token lin3e223_cycle lin3e223_place lin3e224_rear lin3e221_blocks lin3e308_gate
 lin3e308_test lin3e368_origin lin3e36_res lin3e36_resK lin3e92_inv lin3e83_law lin3e35_kap lin3e449_law lin3e450_trail lin3e502_date lin3e525_relay
 lin3e700_space lin3e703_open lin3e703_balance lin3e704_size lin3e704_hidden lin3e787_after lin3e787_site lin3e450_amount lin3e548_count
 lin3e699_bound lin3e92_crossz lin3e96_ind lin3e526_path lin3e224_class lin3e91_chain lin3e787_stop lin3e787_shift lin3e787_pair lin3f01_trail
 lin3f01_enter lin3f01_site.
Local Opaque upperP lastTurn lastRear previousGaps lin3e786_switch.secondToll trainRuns olderRuns trailIndex tailAt headFits.
Theorem tail_one_any n q rear c :
 let ka:=level n in
 partialSpace n q -> stopSpec ka (20+8*(q+2)) (3+2*(q+2)) CrossOne ->
 beforeShift n q rear c ->
 exists dst,c -[tm]->* dst /\ tailSite n q rear CrossOne dst.
Proof.
 intros ka Room Test (A & s & x & Bs & a0 & R0 & C & G & Ge & Gap & ->).
 destruct (turn_facts n q Room) as (K & J & E & I0 & F & Count).
 destruct Room as (L & _ & _).
 fold ka in K,J,E,I0,F,L,A,C,Gap |- *.
 set (k:=18+4*q) in *. set (d:=3+2*(q+2)) in *. set (j:=firstIndex false k) in *.
 rewrite <-J in Test. cbv beta iota zeta delta [stopSpec] in Test.
 pose proof (four_valid _ _ _ E) as V.
 destruct (index_facts ka k 0 I0) as (_ & A4 & X & Ei & Ea).
 replace (k+0) with k in A4,X,Ei,Ea by lia.
 set (a:=trailIndex ka k) in *. set (i:=i0K ka+(a-2)) in *.
 assert (Ej:i+2=j) by lia.
 set (O:=trailRuns (previousGaps ka q) rear) in *.
 set (g:=(bigToken s x-2)%N).
 set (l:=Lres (S n) (Fb1R (S n))).
 assert (Pay:(L6K ka<=g)%N).
 { exact (big_gap ka _ (proj1 (base_data _ _ _ _ _ K (ordinary_gates _ _ _ K A) C))). }
 assert (V1:valOKh ka i (d+1)).
 { replace (d+1) with (2+(d-1)) by (unfold d;lia). apply V. unfold d in *. lia. }
 assert (Cap:(capK ka<=tokJ ka i (d+1))%Z).
 { destruct A as (_ & _ & _ & (En & _)).
   replace (20+8*q+8+6) with i in En by lia.
   exact (proj2 (enable_down ka i _ (d+1) K En ltac:(unfold d;(clear - A4 a;lia)))). }
 pose proof (hidden_trail ka _ a d g O
    (restAt ka false (cntA (S n) false) k l) Bs a0 R0
    K F ltac:(lia) ltac:(unfold d;lia)) as Start.
 cbv zeta in Start. fold i in Start. specialize (Start V1 Cap G Ge Gap).
 assert (Ex:expOK i (2+d)).
 { unfold largeExp in E. unfold expOK. clear - A4 Ei J a d i j k;lia. }
 assert (Price:(2^pK ka<=1280*Yq ka i (2+d))%Z).
 { apply (cross_fail ka i d K);[rewrite Ej;apply V;lia|exact Ex|rewrite Ej;exact Test]. }
 assert (Ec:freeLeft n (Fb1R (S n)) q=
   ls (restAt ka false (cntA (S n) false) k l) (btoks (blocks ka i d))).
 { cbv beta iota zeta delta [freeLeft]. fold ka. rewrite (proj2 (Nat.ltb_ge _ _) L).
   replace (20+8*q+8+6) with i by lia.
   replace (S (S (S (S (3+2*q))))) with d by (unfold d;(clear;lia)). reflexivity. }
 rewrite Ec.
 assert (G3:(3*lin3e93_sweep.p4 (upperP ka)<=Z.of_N g+2)%Z).
 { destruct (lin3f16_price.carried_token ka _ _ s x K A C) as ((T1 & _) & _).
   assert (Eg:Z.of_N g=(Z.of_N (bigToken s x)-2)%Z) by (unfold g;rewrite N2Z.inj_sub;[reflexivity|unfold bigToken;lia]).
   pose proof (lin3e213_train.four_pos (upperP ka)) as Fp. rewrite <-Eg in T1. clear - T1 Fp. lia. }
 pose proof (lin3x75_room.room_token ka i d g K ltac:(unfold d;lia) Ex Price G3) as Fits.
 destruct (lin3v09_head.finish_cross_room n l k a d g O _ A4 ltac:(unfold d;(clear - A4 a;lia)) X ltac:(clear - Count k;lia) Ex Price (or_intror Fits) Pay Start)
   as (dst & Run & End).
 exists dst. split;[exact Run|].
 exists k,a,d,g,O. split;[|exact (conj Pay End)].
 split;[reflexivity|]. exists s,x. split;[exact C|]. cbv zeta.
 repeat split;reflexivity.
Qed.
End lin3xp1_site.

Module lin3xp1_stop.
(* The stop law for the pinch's CrossOne at even turns, any trail head, the whole mode band R <= 5 (X = 2^pK, y = measured k q, R = X/y).
   Front FE, size lin3v16_modes.qeOneP. *)
Import lin3e659_bound lin3e257_measured lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e227_relay lin3e699_guard lin3e671_law lin3e223_place
 lin3e83_law lin3e35_kap lin3e705_end lin3e787_stop lin3e504_hist lin3e91_chain lin3e700_space lin3e712_rest lin3e93_sweep lin3x05_site.
Local Notation occSite := lin3x05_site.occSite.
Local Notation occRear := lin3x05_site.occRear.
Local Notation tailSite := lin3f01_site.tailSite.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear previousGaps lin3e786_switch.secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Lemma one_site n U c : let k:=level n in let q:=lastTurn k in 7<=k -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossOne ->
 lin3e787_site.siteAt n U c -> exists dst,c -[tm]->* dst /\ tailSite n q (lin3e787_visit.lastRear k U) lin3e787_stop.CrossOne dst.
Proof.
 intros k q K Stop (_ & _ & Test & Site). fold k q in Test,Site. rewrite Stop in Test,Site.
 exact (lin3xp1_site.tail_one_any n q _ c (lin3e700_space.room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K)) Test Site).
Qed.
Lemma one_siteO n U c : let k:=level n in let q:=lastTurn k in 7<=k -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossOne ->
 occSite n U c -> exists dst,c -[tm]->* dst /\ tailSite n q (occRear k U) lin3e787_stop.CrossOne dst.
Proof.
 intros k q K Stop (_ & Test & Site). fold k q in Test,Site. rewrite Stop in Test,Site.
 exact (lin3xp1_site.tail_one_any n q _ c (lin3e700_space.room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K)) Test Site).
Qed.
(* the pinch's turns at CrossOne are even exactly at the levels 6 mod 8 (only this half is used) *)
End lin3xp1_stop.

Module lin3xt4_reg.
(* At the pinch levels 2 mod 8 the number of turns at the stop CrossOne is odd. *)
Import lin3r_rules lin3e221_loop lin3e83_law lin3w48_fast lin3y03_num.
Theorem turns_odd n : level n mod 8=2 -> 6<=level n -> Nat.even (lin3v16_modes.uOne n)=false.
Proof.
 intros M8 K. pose proof (lin3f01_site.last_room n K) as Room.
 destruct (lin3e705_end.turns_spec (S n) (18+4*lin3e699_guard.lastTurn (level n)) ltac:(clear - Room;lia)) as (_ & Eu).
 fold (lin3v16_modes.uOne n) in Eu.
 destruct (lin3i05_law.two_left n) as (_ & Two).
 { clear - M8. pose proof (Nat.div_mod_eq (level n) 8) as D. rewrite M8 in D. rewrite D. replace (8*(level n/8)+2) with (2+(2*(level n/8))*4) by lia. rewrite Nat.Div0.mod_add. reflexivity. }
 rewrite Two in Eu.
 destruct (lin3v05_front.cnt_closed (S n)) as (C1 & C2).
 pose proof (Nat.div_mod_eq (level n) 8) as D. rewrite M8 in D. set (d:=level n/8) in *.
 assert (N:S n+1=8*d) by (clear - D K;unfold level in D,K;lia).
 assert (E4:4^(S n+2)=4*16^(4*d)).
 { replace (S n+2) with (1+2*(4*d)) by (clear - N;lia). rewrite Nat.pow_add_r,Nat.pow_mul_r. reflexivity. }
 assert (E6:exists e,16^(4*d)=1+15*e).
 { clear. generalize (4*d). intro j. induction j as [|j (e & IH)];[exists 0;reflexivity|]. rewrite Nat.pow_succ_r',IH. exists (1+16*e). lia. }
 destruct E6 as (e & E6). rewrite E4,E6 in C1,C2.
 apply Bool.not_true_iff_false. intro Ev. apply Nat.even_spec in Ev. destruct Ev as (w & Ew).
 clear E4 Two Room M8 D K. revert C1 C2 Eu Ew. generalize (lin3e137_cnt.cntA (S n) false) (lin3v16_modes.uOne n) (lin3e699_guard.lastTurn (level n)). intros c u q C1 C2 Eu Ew.
 assert (Ec:c+4*d=28+460*e) by (clear - C1 C2 N;lia).
 clear - Ec Eu Ew. lia.
Qed.
End lin3xt4_reg.

Module lin3xu6_ser.
(* The trail head is lean and the trail is a lean series, from the price of the tail pair alone: 960*Y < 2^pK <= 1280*Y with Y = Yq k i (2+t) at the pair's own indices (this is 15/4 < R <= 5 at every Cross stop),
   and 4^P0 cells left behind the lean unit.  Names no stop; pair meter (origin false). *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3d28_dd lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e368_origin lin3e36_res lin3e92_inv
 lin3e83_law lin3e35_kap lin3e92_crossz lin3e96_ind lin3e224_class lin3f01_enter lin3e699_guard lin3e699_pin lin3e478_moves lin3e331_unit
 lin3f01_tight lin3e707_train lin3e213_train lin3e216_room lin3e93_sweep lin3f10_stage lin3e709_walk lin3e707_token lin3e707_cost lin3e223_place
 lin3e20_zone lin3h96_series lin3e196_train lin3e455_op lin3e456_mar lin3e457_read lin3e332_append lin3e705_end lin3f01_trail lin3f01_site
 lin3e787_stop lin3e700_space lin3f10_guard lin3i05_pinch lin3i05_unit lin3i05_res lin3e758_meter lin3i03_meter lin3e714_reserve lin3f14_child
 lin3e731_render lin3e136_foldv lin3e51_wakef lin3v21_tight lin3v21_walk.
Local Notation leanGap := lin3v21_fser.leanGap.
Local Opaque trailIndex measured.
Theorem series_lean_at n h a t g :
 let k:=level n in let m:=S n in let u:=turnsLeft m h in let i:=i0K k+(a-2) in
 3<=k -> 4<=a -> firstIndex false h=i0K k+a -> 2*h+4<=cntA m false -> 2<=t -> expOK i (2+t) ->
 (960*Yq k i (2+t)<2^pK k)%Z -> (2^pK k<=1280*Yq k i (2+t))%Z ->
 (L6K k<=g)%N -> (lin3e93_sweep.p4 (P0K k)<=Z.of_N (leanGap k i t g))%Z ->
 seriesT k (leanGap k i t g) t (tailSeed m+1) u (trlO k i t g [] (plan k (tailOffset m) (u-1))) /\ (14<tokJ k (i+2) (t+2))%Z.
Proof.
 intros k m u i K A4 Xa N T2 Ex Lo Hi Pay Lr.
 assert (M:m+3=k) by (unfold m,k,level;lia).
 destruct (turns_spec m h N) as (Up & L). fold u in Up,L.
 assert (Z:cntA m false=i+2+2*u+leftCount m) by (unfold firstIndex,origin in Xa;unfold i;lia).
 pose proof (align_last m i u Z) as H. rewrite M in H.
 destruct (seed_cases m) as (B & D). rewrite M in D.
 pose proof (lin3e134_tok.Yq_j1 k K i (1+t) ltac:(lia) ltac:(unfold lin3e134_tok.expZ,expOK in *;(clear - A4 Ex L T2 Z i m u; lia))) as J. change (S (1+t)) with (2+t) in J.
 destruct u as [|v] eqn:Eu;[lia|]. replace (S v-1) with v in * by (clear - A4; lia).
 assert (Yp:(0<=Yq k i (1+t))%Z) by lia.
 pose proof (lin3w26_lean.count_above k i t _ _ v B D ltac:(lia) Ex H ltac:(lia)) as Low.
 pose proof (count_tight k i t _ _ v B D Ex H Hi) as Ct.
 assert (Exp:expOK i (t+1)) by (unfold expOK in *;lia).
 assert (C:(capK k<=tokJ k i (t+1))%Z).
 { apply (proj2 (lin3e134_tok.cross_Y k ltac:(lia) i (t+1) ltac:(lia) ltac:(unfold lin3e134_tok.expZ,expOK in *;lia))).
   replace (t+1) with (1+t) by (clear; lia). lia. }
 assert (Tg:firstTag k (tailOffset m) (tailSeed m) v<>None).
 { unfold firstTag.
   destruct (lin3e478_seed.all_schedules k (tailOffset m) (tailSeed m) v B D) as (_ & (X0 & _) & _).
   apply lin3w26_lean.tag_lean;[|exact X0].
   replace (firstCount k (tailOffset m) (tailSeed m) v+1)%nat with t by lia.
   destruct (lin3w26_lean.price_split k i t (lin3e478_seed.start_at k (tailOffset m)+8*Z.of_nat v) Ex ltac:(lia) X0) as (e & P & Q1 & Q2).
   apply (Z.mul_lt_mono_pos_r (2^e) _ _ P). (clear - A4 H Lo Q1 Q2 X0 i k m; lia). }
 destruct (firstTag k (tailOffset m) (tailSeed m) v) as [p|] eqn:Tp;[|exfalso;exact (Tg eq_refl)].
 assert (Rm:lin3v09_head.exactRoom k i t g).
 { pose proof (proj1 (proj2 (lin3e707_token.large_scale k K))) as Big. unfold lin3v09_head.exactRoom. unfold lin3v21_fser.leanGap in Lr. (clear - A4 Big Lr i k; lia). }
 exact (plan_seriesT k _ _ v i t g p K B D ltac:(lia) Tp (or_intror Rm) H Exp Pay C).
Qed.
End lin3xu6_ser.

Module lin3xu6_exit.
(* the two laws at the machine's own stops, for any Route false n (pinch, fold, child).
   twoLeanS / fourLeanS: the stop and the lean band 15/4 < R <= 60/13 (R = 2^pK/(1021 y) at CrossTwo, 2^pK/(256*1021^2 y) at CrossFour, y = measured k q).
   two_exit_route: the pass of CrossTwo ends KV with head digit x, residue 3;  four_exit_route: CrossFour ends K1 with 1-x, residue 3. *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3d28_dd lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e368_origin lin3e36_res lin3e92_inv
 lin3e83_law lin3e35_kap lin3e92_crossz lin3e96_ind lin3e224_class lin3f01_enter lin3e699_pin lin3e478_moves lin3e331_unit lin3f01_tight
 lin3e707_train lin3e213_train lin3e216_room lin3e93_sweep lin3f10_stage lin3e709_walk lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone
 lin3h96_series lin3e196_train lin3e455_op lin3e456_mar lin3e457_read lin3e332_append lin3e705_end lin3f01_trail lin3f01_site lin3e700_space
 lin3f10_guard lin3i05_pinch lin3i05_unit lin3i05_res lin3e758_meter lin3i03_meter lin3e714_reserve lin3f14_child lin3e731_render lin3e136_foldv
 lin3e51_wakef lin3v21_tight lin3v21_walk lin3xt6_core lin3xt6_route lin3e220_choice lin3e223_token lin3e91_chain lin3e712_rest lin3e699_guard
 lin3e787_stop lin3e709_render.
Local Opaque trailIndex measured previousGaps.
Definition twoLeanS (k:nat) : Prop := let q:=lastTurn k in let y:=lin3e699_pin.measured k q in
 chooseStop k q=CrossTwo /\ (15*1021*y<4*2^pK k)%Z /\ (13*2^pK k<=60*1021*y)%Z.
Definition fourLeanS (k:nat) : Prop := let q:=lastTurn k in let y:=lin3e699_pin.measured k q in
 chooseStop k q=CrossFour /\ (15*256*1021*1021*y<4*2^pK k)%Z /\ (13*2^pK k<=60*256*1021*1021*y)%Z.
Import lin3xu6_route.
Theorem two_exit_route n (RT:Route false n) rear h a t g R Fb :
 let m:=S n in let k:=level n in let q:=lastTurn k in
 6<=k -> twoLeanS k -> lin3f01_site.tailData n q rear CrossTwo h a t g R ->
 h=19+4*q /\ t=S (3+2*(q+2)) /\ rt_land RT Fb h a t g R (deadP RT (turnsLeft m h) t 3) (trailRuns (previousGaps k q) rear).
Proof.
 intros m k q K7 (Stop & Lo & Hi) TD. fold k in q. fold q in Stop,Lo,Hi.
 pose proof (lin3xm8_room.lean_roomTwo n K7 Stop Hi) as Lr. unfold lin3xm8_room.leanRoomTwo in Lr. cbv zeta in Lr. fold k q in Lr.
 destruct (lin3xm8_facts.two_facts6 n (k-6) ltac:(fold k;clear -K7;lia) Stop) as (Room & Cnt & Gt & En & _ & _). fold k q in Room,Cnt,Gt,En.
 pose proof (lin3x04_stop.turns_any6 n (k-6) (19+4*q) ltac:(fold k;clear -K7;lia) ltac:(fold k q;clear;lia)) as U4. cbv zeta in U4.
 destruct TD as (Ea & s & mm & CD & TDm). cbv zeta in TDm. fold k in Ea,TDm,CD.
 destruct TDm as (Hh & Ht & Hg & HR).
 destruct (turn_facts n q Room) as (K & J & E & I0 & _). fold k in K,J,E,I0.
 destruct (lin3h96_gap.crossing_gap k _ _ s mm K Gt En CD) as (Wb & Wr).
 assert (Ej:firstIndex false (18+4*q)=lin3e227_relay.nextEight (20+8*q+8)) by (unfold firstIndex,origin,lin3e227_relay.nextEight;clear;lia).
 assert (Ed:3+2*(q+2)=lin3e227_relay.twoExtra (S (S (3+2*q)))) by (unfold lin3e227_relay.twoExtra;clear;lia).
 rewrite <-Ej,<-Ed in Wb,Wr.
 set (d:=3+2*(q+2)) in *. set (j:=firstIndex false (18+4*q)) in *.
 set (w:=lowerGap k j d (bigToken s mm)) in *. set (Rr:=trailRuns (previousGaps k q) rear) in *.
 assert (Eh:h=S (18+4*q)) by (clear -Hh;lia). assert (Hg':g=L6K k) by (rewrite Hg;apply lin3f12_gap.six_gap). clear Hg Hh.
 destruct (index_facts k (18+4*q) 1 I0) as (_ & A4 & Xa & Ei & _). fold j in Ei.
 replace (18+4*q+1) with (S (18+4*q)) in A4,Xa,Ei by (clear;lia). rewrite <-Eh in A4,Xa,Ei,Lr. rewrite <-Ea in A4,Xa,Ei,Lr.
 assert (Ii:i0K k+(a-2)=j) by (clear -Ei;lia).
 assert (N:2*h+4<=cntA m false) by (clear -Eh Cnt;unfold m;lia).
 assert (U:Yq k j (2+d)=lin3e699_pin.measured k q) by (rewrite J;exact (meter_formula k (q+2))).
 unfold largeExp in E.
 pose proof (lin3e134_tok.Yq_j1 k K j (2+d) ltac:(clear;lia) ltac:(unfold lin3e134_tok.expZ;clear -E;lia)) as B0. change (S (2+d)) with (2+S d) in B0. rewrite U in B0.
 split;[clear -Eh;lia|]. split;[exact Ht|].
 rewrite <-Ht in Lr,B0. subst g.
 assert (X1:expOK (i0K k+(a-2)) (2+t)) by (rewrite Ii,Ht;unfold expOK;clear -E;lia).
 assert (X2:(960*Yq k (i0K k+(a-2)) (2+t)<2^pK k)%Z) by (rewrite Ii;clear -B0 Lo;lia).
 assert (X3:(2^pK k<=1280*Yq k (i0K k+(a-2)) (2+t))%Z) by (rewrite Ii;clear -B0 Hi;lia).
 destruct (lin3xu6_ser.series_lean_at n h a t (L6K k) K A4 Xa N ltac:(clear -Ht;unfold d in Ht;lia) X1 X2 X3 (N.le_refl _) Lr) as (Ser & T14).
 pose proof (dead_route false n RT Fb h a t (N.of_nat w) R Rr A4 Xa N) as T. cbv zeta in T. rewrite Wr in T.
 apply T;clear T.
 - clear -Ht. lia.
 - destruct (turns_spec m h N) as (_ & L). unfold firstIndex,origin in Xa. change (lin3h94_tail.turnsLeftO false (S n) h) with (turnsLeft m h). unfold j,firstIndex,origin in Ii. unfold d in Ht. fold m. clear -L Xa Ii Ht A4. lia.
 - replace h with (19+4*q) by (clear -Eh;lia). exact U4.
 - exact Ser.
 - exact T14.
 - exact Lr.
 - fold k. rewrite nat_N_Z. destruct (lin3e707_token.large_scale k K) as (_ & B1 & B2). pose proof (lin3e216_room.compare_p4 (PK k) (upperP k) ltac:(unfold upperP,Pnx;clear;lia)) as B3. clear -Wb B1 B2 B3. lia.
 - rewrite HR. exact (lin3f13_dead.dead_render k w Rr).
Qed.
Theorem four_exit_route n (RT:Route false n) rear h a t g R Fb :
 let m:=S n in let k:=level n in let q:=lastTurn k in
 6<=k -> fourLeanS k -> lin3f01_site.tailData n q rear CrossFour h a t g R ->
 h=21+4*q /\ t=S (S (3+2*(q+2))) /\ rt_land RT Fb h a t g R (wordP RT (turnsLeft m h) t 3) (trailRuns (previousGaps k q) rear).
Proof.
 intros m k q K7 (Stop & Lo & Hi) TD. fold k in q. fold q in Stop,Lo,Hi.
 pose proof (lin3w24_room.lean_room n K7 Stop Hi) as Lr. unfold lin3v21_four.leanRoomFour in Lr. cbv zeta in Lr. fold k q in Lr.
 pose proof (lin3e700_space.room_to_cross n K7) as Room. fold k q in Room. pose proof (lin3f01_site.last_room n K7) as Cnt. fold k q in Cnt.
 pose proof (lin3w24_fold.turns_four36 n (k-6) ltac:(fold k;clear -K7;lia)) as U4. unfold lin3v16_four.uFour in U4. fold k q in U4.
 destruct TD as (Ea & s & mm & CD & TDm). cbv zeta in TDm. fold k in Ea,TDm,CD.
 destruct TDm as (Hh & Ht & Hg & HR).
 destruct (turn_facts n q Room) as (K & J & E & I0 & _). fold k in K,J,E,I0.
 set (d:=3+2*(q+2)) in *. set (j:=firstIndex false (18+4*q)) in *.
 pose proof (stop_exact k q K7 eq_refl) as St. rewrite Stop in St.
 destruct St as (_ & Pay2 & Three & _).
 replace (20+8*(q+2)) with j in Pay2,Three by (unfold j,firstIndex,origin;clear;lia). fold d in Pay2,Three.
 destruct (lin3f14_gap.cycle_band k j d K Pay2 Three) as ((G1 & G2) & G3).
 destruct (lin3f16_price.rear_price k q s mm K7 eq_refl (proj1 Room) Stop CD) as ((Bc & Clo & Chi) & Rs).
 cbv zeta in Bc,Clo,Chi,Rs. fold j d in Bc,Clo,Chi,Rs.
 set (w:=lin3e222_pair.produced k j d) in *. set (cr:=lin3e223_cycle.cycleRear k j d (lowerGap k j d (bigToken s mm))) in *.
 set (Rr:=trailRuns (previousGaps k q) rear) in *.
 assert (Wr:lin3e105_skel.rN (N.of_nat w)=3).
 { unfold lin3e105_skel.rN. assert (X:Z.of_N (N.of_nat w mod 4)=3%Z) by (rewrite N2Z.inj_mod,nat_N_Z;exact G3). clear -X. lia. }
 assert (Eh:h=18+4*q+3) by (clear -Hh;lia). assert (Hg':g=L6K k) by (rewrite Hg;apply lin3f12_gap.six_gap). clear Hg Hh.
 destruct (index_facts k (18+4*q) 3 I0) as (_ & A4 & Xa & Ei & _). fold j in Ei.
 rewrite <-Eh in A4,Xa,Ei,Lr,U4. rewrite <-Ea in A4,Xa,Ei,Lr.
 assert (Ii:i0K k+(a-2)=j+4) by (clear -Ei;lia).
 assert (N:2*h+4<=cntA m false) by (clear -Eh Cnt;unfold m;lia).
 assert (U:Yq k j (2+d)=lin3e699_pin.measured k q) by (rewrite J;exact (meter_formula k (q+2))).
 unfold largeExp in E.
 pose proof (lin3e134_tok.Yq_j1 k K j (2+d) ltac:(clear;lia) ltac:(unfold lin3e134_tok.expZ;clear -E;lia)) as B0. change (S (2+d)) with (2+S d) in B0. rewrite U in B0.
 pose proof (lin3e134_tok.Yq_i2 k K j (2+S d) ltac:(unfold lin3e134_tok.expZ;clear -E;lia)) as A0.
 pose proof (lin3e134_tok.Yq_i2 k K (j+2) (2+S d) ltac:(unfold lin3e134_tok.expZ;clear -E;lia)) as A1. replace (j+2+2) with (j+4) in A1 by (clear;lia).
 pose proof (lin3e134_tok.Yq_j1 k K (j+4) (2+S d) ltac:(clear;lia) ltac:(unfold lin3e134_tok.expZ;clear -E;lia)) as B1. change (S (2+S d)) with (2+S (S d)) in B1.
 split;[clear -Eh;lia|]. split;[exact Ht|].
 rewrite <-Ht in Lr,B1. subst g.
 assert (X1:expOK (i0K k+(a-2)) (2+t)) by (rewrite Ii,Ht;unfold expOK;clear -E;lia).
 assert (X2:(960*Yq k (i0K k+(a-2)) (2+t)<2^pK k)%Z) by (rewrite Ii;clear -B0 A0 A1 B1 Lo;lia).
 assert (X3:(2^pK k<=1280*Yq k (i0K k+(a-2)) (2+t))%Z) by (rewrite Ii;clear -B0 A0 A1 B1 Hi;lia).
 destruct (lin3xu6_ser.series_lean_at n h a t (L6K k) K A4 Xa N ltac:(clear -Ht;unfold d in Ht;lia) X1 X2 X3 (N.le_refl _) Lr) as (Ser & T14).
 pose proof (word_route false n RT Fb h a t (N.of_nat w) (N.of_nat cr) R Rr A4 Xa N) as T. cbv zeta in T. fold k in T. rewrite Rs in T.
 destruct (lin3e707_token.large_scale k K) as (Big & B2 & B3).
 pose proof (lin3e216_room.compare_p4 (PK k) (upperP k) ltac:(unfold upperP,Pnx;clear;lia)) as B4. pose proof (lin3e216_room.compare_p4 (P0K k) (upperP k) ltac:(unfold upperP,Pnx,PK;clear;lia)) as B5.
 apply T;clear T.
 - clear -Ht. lia.
 - destruct (turns_spec m h N) as (_ & L). unfold firstIndex,origin in Xa. change (lin3h94_tail.turnsLeftO false (S n) h) with (turnsLeft m h). unfold j,firstIndex,origin in Ii. unfold d in Ht. fold m. clear -L Xa Ii Ht A4. lia.
 - exact U4.
 - exact Ser.
 - exact T14.
 - exact Lr.
 - fold k. rewrite nat_N_Z.
   assert (S4:(p4 (lin3e213_pair.sizeM k)=256*(p4 (PK k)*p4 (PK k)))%Z).
   { unfold lin3e213_pair.sizeM,lin3e20_zone.PEof. replace (2*PK k+4) with (4+(PK k+PK k)) by (clear;lia). rewrite !lin3e123_tg.p4_addZ. reflexivity. }
   pose proof (lin3e216_room.compare_p4 (lin3e213_pair.sizeM k) (upperP k) ltac:(unfold lin3e213_pair.sizeM,lin3e20_zone.PEof,upperP,Pnx;clear;lia)) as Us.
   assert (AA:(p4 (PK k)<=p4 (PK k)*p4 (PK k))%Z) by (apply Z.le_mul_diag_r;clear -B2 B3;lia).
   clear -G1 G2 S4 Us AA B2 B3. lia.
 - exact Wr.
 - exact Bc.
 - fold k. clear -Clo Chi B5. lia.
 - rewrite HR. rewrite <-(lin3f15_child.older_item k cr Rr). exact (lin3f13_dead.dead_render k w _).
Qed.
End lin3xu6_exit.
