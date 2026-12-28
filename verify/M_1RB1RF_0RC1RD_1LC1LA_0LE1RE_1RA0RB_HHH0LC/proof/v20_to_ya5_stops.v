(* 24 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c4_to_e30_gen c5_to_xv5_slot c6_to_z09_h2 d0_to_e18_cycle e0_to_e0_fastphi e108_to_xv8_fall e112_to_e216_room
 e121_to_e202_path e122_to_i44_rear e126_to_e402_gate e131_to_f79_base e134_to_i06_rear e137_to_e293_walk e15_to_e17_bval e17_to_e54_endl e206_to_e618_low
 e20_to_xh4_ser e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e227_to_e373_lift e237_to_xx0_contact e270_to_e615_leaf e318_to_i23_rows
 e331_to_e709_stage e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e445_to_i49_final e450_to_xw2_fold e478_to_f03_fits e494_to_h10_route
 e495_to_e498_short e556_to_i44_tape e702_to_xd9_head e702_to_xu6_ser e708_to_v21_tight e726_to_xu2_inst e74_to_e96_ind e768_to_ya5_kstop
 e772_bounds_to_bounds e774_to_e775_base e83_to_e105_model e84_to_e734_frozen e89_to_e493_accept e89_to_e701_range e94_to_e134_era ex1_to_ya1_cond
 ex4_to_xp0_read exg_to_xv1_date exv_to_zg_exit f01_to_xw2_walk f02_to_f02_last f10_to_f10_stage f80_to_xv9_deep h90_to_h90_root h95_to_xx3_read
 i38_to_x03_budget v06_to_x47_face x32_to_yb1_grow5 xm9_to_xs8_wroute xu9_to_ya5_site xv3_to_ya9_ltrail.
From L3 Require lin3xe0_walk.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3v20_price.
Import lin3e224_class lin3e308_gate lin3e308_test lin3e308_factor lin3e35_kap lin3e223_place lin3e105_skel lin3e223_cycle lin3e223_token lin3e224_rear
 lin3e703_open lin3e51_wakef lin3e787_stop lin3f15_child lin3f16_price.
Local Open Scope Z_scope.
Lemma spec_gates k i t : (7<=k)%nat -> largeExp k i t -> lin3e787_stop.stopSpec k i t lin3e787_stop.CrossFour ->
 baseGates k i t.
Proof.
 intros K A E.
 pose proof (four_valid _ _ _ A) as V.
 destruct (four_amounts k i t ltac:(lia) A) as (_ & C & _).
 cbv zeta in E. destruct E as (One & Pay & Three & _).
 split;[|exact (conj Pay Three)].
 apply (merge_amount k i t ltac:(lia) (V i t ltac:(lia))).
 apply (lin3e787_stop.crossing_amount k (i+4) (S t) ltac:(lia) (V (i+4)%nat (S t) ltac:(lia))) in Three.
 apply (lin3e787_stop.crossing_amount k i t ltac:(lia) (V i t ltac:(lia))) in One.
 rewrite C in Three. lia.
Qed.
Theorem rear_priceG k bi ui j d s mm :
 (7<=k)%nat -> gates k bi ui -> carryData k bi ui s mm -> baseGates k j d ->
 let cr:=cycleRear k j d (lowerGap k j d (bigToken s mm)) in
 rearPrice k cr /\ rN (N.of_nat cr-bneed (2*PK k+3))=3%nat.
Proof. intros K. exact (lin3f16_price.rear_price_at k bi ui j d s mm ltac:(lia)). Qed.
End lin3v20_price.

Module lin3xs4_line.
(* What a line level needs of its stop (LinePass): the pass over the site for any width, and a size within 8 of the short one. *)
Import Individual62 lin3r_rules.
Section WidthS.
Local Open Scope bool_scope. Local Open Scope nat_scope.
Definition LinePass N : Prop := exists fr qe,lin3x07_site.passF N (fun FbN=>lin3e395_band.initial_width (S N) FbN) fr qe /\ lin3x07_short.qeShort N<=qe<=lin3x07_short.qeShort N+8.
End WidthS.
End lin3xs4_line.

Module lin3xu6_kid.
(* The child at a stop with an ordinary trail. *)
Import Individual62 lin3r_rules lin3e221_loop lin3e699_guard.
Local Open Scope nat_scope.
Lemma kid_site n mode rear c : let k:=level n in let q:=lastTurn k in 7<=k -> k mod 4=0 ->
 (forall c0,lin3xs4_stop.siteR n rear c0 -> exists dst,c0 -[tm]->* dst /\ lin3f01_site.tailSite n q rear mode dst) ->
 lin3xs4_stop.siteR n rear c ->
 exists dst,c -[tm]->+ dst /\ exists h a t g R,lin3f01_site.tailData n q rear mode h a t g R /\ (lin3e37_lean.L6K k<=g)%N /\
  lin3f02_child.atChild (S n) (lin3e91_chain.Fb1R (S n)) (lin3e705_end.tailSeed (S n)+1) (lin3e108_l1s.trlG k g (lin3e706_single.finalPlan n h)) (lin3e706_single.rearRuns n h a t g R) dst.
Proof.
 intros k q K Four Law Site.
 destruct (lin3f02_site.four_single n Four) as (E & One).
 destruct (Law c Site) as (mid & Run & h & a & t & g & R & Data & Pay & End).
 destruct (lin3f01_sweep.data_index _ _ _ _ _ _ _ _ _ Data) as (Ea & Hh).
 destruct (lin3f01_site.turn_facts n q (lin3e700_space.room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K))) as (_ & _ & _ & I0 & _).
 pose proof (lin3f01_site.last_room n (PeanoNat.Nat.lt_le_incl _ _ K)) as Room. fold k q in Room,I0,Ea,Hh.
 assert (X:lin3e368_origin.firstIndex false h=lin3e36_res.i0K k+a).
 { rewrite Ea. unfold lin3f01_enter.trailIndex,lin3e368_origin.pairBase,lin3e368_origin.firstIndex,lin3e368_origin.origin in *. lia. }
 destruct (lin3f02_last.tail_child n (lin3e91_chain.Fb1R (S n)) h a t g R mid E One X ltac:(lia) End) as (dst & P & F).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run P)|].
 exists h,a,t,g,R. exact (conj Data (conj Pay F)).
Qed.
Lemma four_turns n z : level n=z+7 -> 4<=lin3e705_end.turnsLeft (S n) (21+4*lastTurn (level n)).
Proof.
 intro Ek. pose proof (lin3w24_fold.turns_four3 n z Ek) as U. unfold lin3v16_four.uFour in U.
 replace (18+4*lastTurn (level n)+3) with (21+4*lastTurn (level n)) in U by (clear;lia). exact U.
Qed.
End lin3xu6_kid.

Module lin3xu6_route.
(* CrossTwo and CrossFour with a lean head for every route: the pass that ends behind the dead train (dead_route) and the one that also reads the frozen
   word behind it (word_route). *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e368_origin lin3e36_res lin3e83_law lin3e35_kap
 lin3e478_moves lin3e93_sweep lin3e223_place lin3h96_series lin3e714_reserve lin3e731_render lin3e136_foldv lin3e51_wakef lin3v21_tight lin3xt6_core
 lin3xt6_route lin3e709_render lin3xu6_core.
Local Open Scope nat_scope.
Definition deadW {o n} (RT:Route o n) u t := rt_w RT+u*(PK (level n)+3)+t+PK (level n)+4-(lin3h94_tail.tailSeedO o (S n)+1)-rt_x RT.
Definition deadP {o n} (RT:Route o n) u t c (e:sst) := lin3e714_reserve.margin (rt_r RT+1) (p4 (upperP (level n))) KV (rt_x RT) (deadW RT u t) c e.
Definition wordW {o n} (RT:Route o n) u t := rt_w RT+u*(PK (level n)+3)+t+PK (level n)+(2*PK (level n)+3)+5-(lin3h94_tail.tailSeedO o (S n)+1).
Definition wordP {o n} (RT:Route o n) u t c (e:sst) := lin3e714_reserve.margin (rt_r RT+1) (p4 (upperP (level n))) K1 (1-rt_x RT) (wordW RT u t) c e.
Local Notation leanGap := lin3v21_fser.leanGap.
Theorem dead_route o n (RT:Route o n) Fb h a t (w:N) R Rr :
 let m:=S n in let k:=level n in let u:=lin3h94_tail.turnsLeftO o m h in let gl:=leanGap k (i0K k+(a-2)) t (L6K k) in
 4<=a -> firstIndex o h=i0K k+a -> 2*h+4<=cntA m o -> 1<=t -> 2*t+2*u<=cntA m o+2 -> 4<=u ->
 seriesT k gl t (lin3h94_tail.tailSeedO o m+1) u (trlO k (i0K k+(a-2)) t (L6K k) [] (plan k (lin3h94_tail.tailOffsetO o m) (u-1))) ->
 (14<tokJ k (i0K k+(a-2)+2) (t+2))%Z -> (p4 (P0K k)<=Z.of_N gl)%Z ->
 (p4 (P0K k)<=Z.of_N w<=64*p4 (upperP k))%Z ->
 den R 0inf=wordSide k (OFull (w,[])) (den Rr 0inf) ->
 rt_land RT Fb h a t (L6K k) R (deadP RT u t (lin3e105_skel.rN w)) Rr.
Proof.
 intros m k u gl A4 Xa N T1 Sm U4 Ser T14 Lr Wb HR.
 assert (K:3<=k) by (unfold k,level;lia).
 pose proof (count_smallO o n) as Cs. fold m k in Cs.
 destruct (rt_bit RT) as (X1 & Xf). destruct (rt_res RT) as (R0 & R1). pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tag. fold k m in Sz,Tag.
 destruct (lin3xm9_core.lean_gap_left k (i0K k+(a-2)) t K Lr T14) as (Gl1 & Gl2). fold gl in Gl1,Gl2.
 apply (rt_open RT);[exact A4|exact Xa|exact N|]. fold k. intros d0 D0.
 destruct (lean_two (rt_r RT) k (rt_x RT) (rt_f RT) (rt_w RT) _ u t gl _ w d0 X1 Xf R0 R1 K Ser ltac:(clear - Cs Sm T1 U4 k m u;lia) ltac:(clear - Cs Sm T1 U4 k m u;lia) ltac:(clear - Tag m;lia) Sz (conj Lr Gl1) Gl2 Wb D0)
   as (q & obj & len & e & Step & W & M & Eq).
 exists obj,len,e. split;[exact Step|]. split.
 - unfold deadP,deadW. fold k m. replace (rt_w RT+u*(PK k+3)+t+PK k+4-(lin3h94_tail.tailSeedO o m+1)-rt_x RT) with q by lia. exact M.
 - exact (Eq R _ HR).
Qed.
Theorem word_route o n (RT:Route o n) Fb h a t (w cr:N) R Rr :
 let m:=S n in let k:=level n in let u:=lin3h94_tail.turnsLeftO o m h in let gl:=leanGap k (i0K k+(a-2)) t (L6K k) in let p:=2*PK k+3 in
 4<=a -> firstIndex o h=i0K k+a -> 2*h+4<=cntA m o -> 1<=t -> 2*t+2*u<=cntA m o+2 -> 4<=u ->
 seriesT k gl t (lin3h94_tail.tailSeedO o m+1) u (trlO k (i0K k+(a-2)) t (L6K k) [] (plan k (lin3h94_tail.tailOffsetO o m) (u-1))) ->
 (14<tokJ k (i0K k+(a-2)+2) (t+2))%Z -> (p4 (P0K k)<=Z.of_N gl)%Z ->
 (p4 (P0K k)<=Z.of_N w<=64*p4 (upperP k))%Z -> lin3e105_skel.rN w=3 ->
 bchk p cr=true -> (p4 (P0K k)<=Z.of_N (cr-bneed p)<=64*p4 (upperP k))%Z ->
 den R 0inf=wordSide k (OFull (w,[])) (itemV (Bword (PK k) cr) (den Rr 0inf)) ->
 rt_land RT Fb h a t (L6K k) R (wordP RT u t (lin3e105_skel.rN (cr-bneed p))) Rr.
Proof.
 intros m k u gl p A4 Xa N T1 Sm U4 Ser T14 Lr Wb Wr Bc Cw HR.
 assert (K:3<=k) by (unfold k,level;lia).
 pose proof (count_smallO o n) as Cs. fold m k in Cs.
 destruct (rt_bit RT) as (X1 & Xf). destruct (rt_res RT) as (R0 & R1). pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tag. fold k m in Sz,Tag.
 destruct (lin3xm9_core.lean_gap_left k (i0K k+(a-2)) t K Lr T14) as (Gl1 & Gl2). fold gl in Gl1,Gl2.
 apply (rt_open RT);[exact A4|exact Xa|exact N|]. fold k. intros d0 D0.
 destruct (lean_four (rt_r RT) k (rt_x RT) (rt_f RT) (rt_w RT) _ u t gl _ w cr d0 X1 Xf R0 R1 K Ser ltac:(clear - Cs Sm T1 U4 k m u;lia) ltac:(clear - Cs Sm T1 U4 k m u;lia) ltac:(clear - Tag m;lia) Sz (conj Lr Gl1) Gl2 Wb Wr Bc Cw D0)
   as (q & obj & len & e & Step & W & M & Eq).
 exists obj,len,e. split;[exact Step|]. split.
 - unfold wordP,wordW. fold k m. replace (rt_w RT+u*(PK k+3)+t+PK k+(2*PK k+3)+5-(lin3h94_tail.tailSeedO o m+1)) with q by lia. exact M.
 - exact (Eq R _ HR).
Qed.
End lin3xu6_route.

Module lin3xv1_cover.
(* Laws of the stop of pinch and fold (k mod 4 = 2 or 3) at every level k = z+7 with 64 <= pK k, put together by lin3ya5_stops.reg_stop.
   StopAt : the stop is read at the visit after the last turn, or one later. three_all : CrossThree. full_all : MergeFour, R > 75/11.
   In the text R is A = 2^pK k over the multiple of y = measured k (lastTurn k) that belongs to the stop: 1021 y at CrossTwo and MergeTwo, 256*1021^2 y at
   CrossFour and MergeFour. *)
Import lin3r_rules lin3e221_loop.
Local Open Scope nat_scope.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation measured := lin3e699_pin.measured.
Local Notation pK := lin3e83_law.pK.
Local Notation StopOK := lin3xs4_stop.StopOK.
Local Notation onePass := lin3xs4_stop.onePass.
Local Notation sizeP := lin3ex4_pass.sizeP.
Local Notation chooseStop := lin3e787_stop.chooseStop.
Local Opaque lin3e699_guard.lastTurn lin3e699_pin.measured lin3e83_law.pK.
Lemma pow_pos k : (0<2^pK k)%Z.
Proof. exact (lin3xv1_date.pow_pos k). Qed.
Definition stops n z : Prop := exists M fr qe h,onePass n M fr qe /\ sizeP n z M fr qe h.
Lemma stops_ok n z : stops n z -> StopOK n z (S (lastTurn (level n))).
Proof. intros (M & fr & qe & h & P & Sz). exact (lin3xs4_more.ok_one n z M fr qe h P Sz). Qed.
(* The visit count is S q for the ordinary pass or S (S q) for a late pass, even if marker zero is spent. *)
Definition StopAt n z : Prop := let k:=level n in let q:=lastTurn k in
 StopOK n z (S q) \/ StopOK n z (S (S q)).
Ltac stop1 L := left;left;apply stops_ok;exact L.
Theorem full_all n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 0<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 -> lin3xs8_band.fullFour k (lastTurn k) -> StopAt n z.
Proof.
 intros n k Kz Z1 P64 Rt W. assert (K:6<=k) by (clear - Kz;lia).
 pose proof (lin3xv1_date.root_before_stop k K) as Cq.
 right. exact (lin3xs8_stop.ok_full n0 z Kz Z1 P64 Rt W Cq).
Qed.
Theorem three_all n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 0<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 -> chooseStop k (lastTurn k)=lin3e787_stop.CrossThree -> StopOK n z (S (lastTurn k)).
Proof.
 intros n k Kz Z1 P64 Rt St. apply stops_ok.
 destruct (Z_lt_le_dec (15*256*1021*measured k (lastTurn k)) (4*2^pK k)) as [L|L].
 - exact (lin3xs4_more.strip_stop n0 z Kz Z1 P64 Rt (conj St L)).
 - apply (lin3xs4_stop.stop_one n0 (S z) (eq_trans Kz (Nat.add_succ_r z 6)) P64).
   + exact Rt.
   + right. left. split;[exact St|right;exact L].
Qed.
End lin3xv1_cover.

Module lin3xw5_cover.
(* A line either passes immediately or makes one extra visit.
   In the second case the same fee cap applies at every price. *)
Import Individual62 lin3e83_law lin3e221_loop lin3h92_meter lin3xw5_facts.
Local Open Scope nat_scope.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation upk k := (lin3e223_place.upperP k).
Local Notation LinePass := lin3xs4_line.LinePass.
Local Notation latePass := lin3ya7_exit.latePass.
Local Notation qeShort := lin3x07_short.qeShort.
Local Opaque pK lastTurnL measuredL.
Definition LineGood (N:nat) : Prop := let k:=level N in
 LinePass N \/ latePass N /\
  (mark0 k (S (lastTurnL k))-tollL (upk k)<=64*lin3e93_sweep.p4 (upk k))%Z.
Section Line.
Variable N : nat.
Local Notation k := (level N).
Local Notation Q := (lastTurnL (level N)).
Local Notation y := (measuredL (level N) (lastTurnL (level N))).
Local Notation A := (2^pK (level N))%Z.
Hypothesis K9 : 9<=k.
Hypothesis K41 : k mod 4=1.
Lemma K7 : 7<=k. Proof. clear - K9. lia. Qed.
Lemma K8 : 8<=k. Proof. clear - K9. lia. Qed.
Lemma FD : lin3h05_origin.first_dateO true k<=Q. Proof. exact (date_line k K8). Qed.
Lemma YP : (0<y)%Z. Proof. exact (y_pos k K7). Qed.
Lemma one_pass : (A<=5*y)%Z -> LinePass N.
Proof.
 intro H. destruct (lin3xu5_lnum.line_one_whole N K41 K9 FD YP H) as (fr & Pa). exists fr,(qeShort N). split;[exact Pa|]. split;[apply le_n|apply Nat.le_add_r].
Qed.
Lemma full_two_pass : (75*(1021*y)<11*A)%Z -> (A<=160*(1021*y))%Z -> LinePass N.
Proof.
 intros L H. do 2 eexists. split;[exact (lin3x28_full.pass_fullF N K41 K9 FD (lin3x28_turn.line_two_fullN N K7 FD YP L H))|exact (lin3x31_line.qe_near N)].
Qed.
Lemma three_pass : (160*1021*y<A)%Z -> (A<=5*256*1021*y)%Z -> LinePass N.
Proof.
 intros L H. pose proof (lin3x31_line.qe_near N) as Nr.
 destruct (lin3xt6_line.pass_three_any N K41 ltac:(lia) FD (lin3xt6_lnum.line_three_spec N ltac:(lia) FD YP L H)) as [Pa|Pa];do 2 eexists;(split;[exact Pa|]);[|exact Nr].
 revert Nr. unfold lin3x28_full.qeFull,lin3x28_full.frontFull,lin3x07_short.qeShort. destruct (Nat.even _);cbn [lin3x03_tape.slack];clear;lia.
Qed.
Lemma full_late : (75*(266864896*y)<11*A)%Z -> (A<=160*(266864896*y))%Z -> LineGood N.
Proof.
 intros L H. right. split.
 - apply (lin3ya7_exit.late_full N K41 K9).
   exact (lin3xs8_lband.full_of_price N K7 FD (lin3xs8_lband.line_full_price N K7 FD YP L H)).
 - apply (fee_next k K9). pose proof YP as P. clear - L P. lia.
Qed.
End Line.
End lin3xw5_cover.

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
Theorem cross_tailA o n Fb h0 t w (Rr:list run) c nn :
 let ka:=level n in let a1:=trailIndexO ka o h0 in let h:=S h0 in let a:=trailIndexO ka o h in let i:=i0K ka+(a-2) in
 i0K ka+4<=firstIndex o h0 -> fitsK ka nn -> a1+1<=nn -> 3<=t -> 2*h+4<=cntA (S n) o ->
 valOKh ka (i0K ka+(a1-2)) (t+1) -> valOKh ka i (t+2) -> expOK i (2+t) ->
 (75*Yq ka i (2+t)<16*2^pK ka)%Z -> (2^pK ka<=5*Yq ka i (2+t))%Z -> (capK ka<=tokJ ka i (t+1))%Z -> gapSizeR ka w ->
 slot n o h0 t (Placed w) (Lres (S n) Fb) (den Rr 0inf) c ->
 exists vs g p rest Rt dst,c -[tm]->+ dst /\ dropsRearR ka vs g p rest Rt Rr /\
  4<=a /\ firstIndex o h=i0K ka+a /\
  lin3f11_walk.seriesW ka (L6K ka) t (tailSeedO o (S n)+1) (turnsLeftO o (S n) h)
    (trlO ka i t (L6K ka) [] (lin3h94_fold.finalPlanO o n h)) /\
  tailAtO o n (Lres (S n) Fb) h a t (L6K ka) (lin3e20_zone.trailRuns (vs++[g]) Rt) dst.
Proof.
 intros ka a1 h a i I1 F Fn T3 N V1 V2 Ex2 Band P5 Cap Gs Sl.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (slot_indexO ka o h0 I1) as (A1 & X1 & _). fold a1 in A1,X1.
 assert (Fa:4<=a /\ firstIndex o h=i0K ka+a /\ a1+2=a /\ i0K ka+(a1-2)+2=i).
 { clear - I1 A1 X1. unfold i,a,a1,h,trailIndexO,pairBase,firstIndex in *. lia. }
 destruct Fa as (A4 & X & Ea & Ei).
 destruct (placed_trailO o n h0 t w (Lres (S n) Fb) Rr c nn I1 F ltac:(fold ka a1;lia) ltac:(lia) V1 Sl) as (_ & Start).
 fold ka a1 in Start.
 assert (Hc:2*h0+2<=cntA (S n) o) by (unfold h in N;(clear - N;lia)).
 rewrite (rest_split ka o _ h0 a1 _ K X1 Hc) in Start. fold h in Start.
 rewrite lin3f12_gap.six_gap in Start.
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
 destruct (lin3xu9_hstep.high_step ka nn K F i0 a1 d w Rr _ c A1 ltac:(clear - Fn a1;lia) ltac:(clear - T3;lia) ltac:(unfold expOK in *;(clear - A1 A4 Ex2 T3 a a1 ka;lia)) Cap V2 Lo Up I2 Str Gs Start)
   as (vs & g & p & rest & Rt & c1 & Run1 & _ & Rear & At1).
 rewrite Ea in At1. replace (d+1) with (S d) in At1 by lia. rewrite Ei in *.
 replace (d+3) with (2+S d) in Ex2 by lia.
 destruct (lin3v09_head.cross_core o n (Lres (S n) Fb) h a (S d) (L6K ka) _ _ A4 ltac:(clear - T3;lia) X N Ex2 ltac:(fold ka i;(clear - A1 A4 P5 a a1 i ka;lia)) (or_introl Fits) (N.le_refl _) At1) as (dst & Run & End).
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
Lemma def_alg a u z c : 3*c=7680*(a*a*a*(5*z+2))+384*(a*a*(5*z+2))-16*(a*(5*z+2))-96*a-256*u-4*z-60 ->
 15*c=lin3xx5_rest.Bp a*(5*z+2)-480*a-1280*u-292.
Proof. intro H. unfold lin3xx5_rest.Bp. lia. Qed.
Theorem drop_exact b k i d :
 let m:=amount k i d in
 (7<=k)%nat -> (1<=d)%nat -> (4*d+8<=i)%nat ->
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
 pose proof (lin3xx5_rest.produced_form k i d ltac:(lia) LE (proj1 M2) E4) as PF. cbv zeta in PF. fold m in PF.
 destruct (lin3v04_band.deficit_Y k (i+6) (2+S (S d)) ltac:(clear - K;lia) ltac:(clear;lia) E) as (z & Z0 & Zn & H3 & EX). cbv zeta in H3.
 change (Yq k (i+6) (2+S (S d))) with (lin3e308_gate.amount k (i+6) (S (S d))) in Z0. rewrite A6 in Z0.
 pose proof (def_alg _ _ _ _ H3) as Hc. rewrite <-Z0 in Hc.
 pose proof (lin3xu9_site.merge_window k _ _ ltac:(lia) E En ltac:(rewrite <-A6 in Lo;exact Lo)) as Bd. cbv zeta in Bd.
 pose proof (lin3ya5_lift.produced_sharp k i d ltac:(lia) M2 E4) as Wl.
 assert (M0:0<=m) by (clear - Lo Hi;lia).
 exact (lin3xx5_core.exact_core k b _ _ m s o (PeanoNat.Nat.lt_le_incl _ _ K) PF Hc Bd Wl ltac:(rewrite Z.mul_comm;exact Hm) Od ltac:(unfold s;clear - Id;lia) Sv M0 Hi).
Qed.
End lin3xx5_num.

Module lin3ya1_gaps.
(* A size fact for the stop: pK k is at least 64 from level 6 on. *)
Import lin3r_rules.
Local Open Scope nat_scope.
Lemma scale64 k : 6<=k -> (64<=lin3e83_law.pK k)%Z. Proof. intro K. refine (Z.le_trans _ _ _ _ (lin3exf_size.p_big k K)). lia. Qed.
End lin3ya1_gaps.

Module lin3ya4_prod.
(* Four size facts of a child level (sizes_k): the root date is at least 20 and at least 2(8k+64), and at least four turns before the last turn. *)
Import lin3r_rules lin3e221_loop lin3e699_guard lin3w48_fast.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Section WidthS.

(* The dates of a child level. *)

Lemma sizes_k n z : level n=z+7 -> 12<=rootDate (level n) /\ 20<=rootDate (level n) /\ rootDate (level n)+4<=lastTurn (level n) /\ 2*(8*level n+64)<=rootDate (level n).
Proof. intro Kz. pose proof (lin3x05_shape.root_big n z Kz) as B. pose proof (lin3xv1_date.root_margin10 (level n) ltac:(lia)) as M. cbv zeta in B. lia. Qed.

End WidthS.
End lin3ya4_prod.

Module lin3ya4_rear0.
(* A child stop reads through the root at either last date. *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e671_law lin3e712_rest lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e223_place lin3e35_kap
 lin3e91_chain lin3e699_guard lin3e705_end lin3e706_single lin3e706_join lin3e112_join lin3e659_bound lin3e716_iter lin3e504_hist lin3e716_rear lin3e93_sweep.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation lowD := lin3e257_measured.lowD.
Local Notation due := lin3e504_hist.due.
Local Notation tailPairs := lin3e705_gate.tailPairs.
Local Notation tailWait := lin3e705_gate.tailWait.
Local Notation tailBase := lin3e705_gate.tailBase.
Local Notation tdT := lin3x48_gstop.tdT.
Local Opaque rearAfter previousGaps lastTurn lin3e671_law.rootDate wideMarker cntA.
Definition RootSweep k u m : Prop :=
 rootDate k<=u /\ u<lastTurn k /\ m<=P0K k /\ lin3v13_root.ready k u m.
Definition rearOf k u m B := lin3e716_iter.rearAfter (lowD k 3) (due k 0) u m (S (lastTurn k-u)) B.
Definition RearLaw n (TD:tdT) : Prop := forall rear c,lin3xs4_stop.siteR n rear c -> exists dst,c -[tm]->+ dst /\ exists h a t g R,TD rear h a t g R /\ (L6K (level n)<=g)%N /\
 lin3f02_child.atChild (S n) (lin3e91_chain.Fb1R (S n)) (tailSeed (S n)+1) (trlG (level n) g (finalPlan n h)) (rearRuns n h a t g R) dst.
Definition RearRead n (TD:tdT) u m (hh c0:nat) : Prop := let k:=level n in let q:=lastTurn k in let P:=upperP k in
 forall B h a t g R Fb,TD (rearOf k u m B) h a t g R -> (L6K k<=g)%N ->
  exists e y obj len,lin3f79_base.StepOKL (scE (S n) Fb) obj len e /\ lin3xu3_core.frontX 0 19 P y e /\
   turnsLeft (S n) hh*(PK k+3)+S (q-u)*(P+3)+c0<=y /\ y<=turnsLeft (S n) hh*(PK k+3)+S (q-u)*(P+3)+c0+3+2*P0K k /\
   incoming (S n) (tailSeed (S n)+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf=obj (den B 0inf).
Definition RearStop n hh cb : Prop := lin3xs4_kid.sizes n hh cb /\ exists TD,RearLaw n TD /\ forall u m,RootSweep (level n) u m -> RearRead n TD u m hh cb.
(* the tail of the switched and full MergeFour stops: one gap of the root row put back *)
Definition putTail n : tdT := fun rear h a t g R => let k:=level n in let q:=lastTurn k in let d:=lowD k 3 in let r:=due k 0 in
 h=tailPairs q /\ a=tailBase k q /\ t=tailWait q /\ (Z.of_N g<=64*p4 (upperP k))%Z /\ R=trailRuns (previousGaps k (S q)) (lin3e716_rear.putRear d r (S q) (wideMarker d r q) rear).
Theorem read_lift n z u m :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=0 -> lin3xs8_band.fullFour k q -> 2*(18+4*q)+12<=cntA (S n) false -> 4<=turnsLeft (S n) (tailPairs q) ->
 lin3xf5_scan.lastFits (lowD k 3) (due k 0) (S q) -> RootSweep k u m -> RearRead n (putTail n) u m (18+4*q) (PK k+4).
Proof.
 intros k q Ek K4 W Rm U4 Ln (Root & Lt & Mb & Sw0). assert (K7:7<=k) by lia. intros base h a t g R Fb (-> & -> & -> & Cap & ->) Pay.
 exact (lin3w37_stop.lift_read n u m base g Fb K7 K4 Rm U4 Ln Root Lt Mb Sw0 W Pay Cap).
Qed.
End lin3ya4_rear0.

Module lin3ya4_rear1.
(* From an exit of the trail to the child's reading, over any root row that can be swept (lin3ya4_rear0.RootSweep). The root's date and marker are variables. *)
Import lin3r_rules lin3e221_loop lin3e257_measured lin3e35_kap lin3e699_guard lin3e504_hist lin3e38_lvl lin3e705_end lin3e659_bound.
Local Open Scope nat_scope.
Local Opaque lastTurn wideMarker.
Theorem read_exit n TD hh cb u m :
 let k:=level n in let q:=lastTurn k in
 7<=k -> cb<=4*PK k+9 -> 0<wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q ->
 lin3ya5_kstop.trailExitS n TD hh cb -> 4<=turnsLeft (S n) hh -> lin3ya4_rear0.RootSweep k u m -> lin3ya4_rear0.RearRead n TD u m hh cb.
Proof.
 intros k q K7 C0 Lm Ex U4 (Root & Lt & Mb & Sw) B h a t g R Fb Td Pay. destruct (Ex _ h a t g R Fb Td Pay) as (e0 & w & c & x & o1 & l1 & Run & Mg & Cc & Sz & I).
 exact (lin3zg_exit.exit_sweep n u m hh cb _ B _ o1 l1 e0 w c x _ K7 C0 Lm U4 (conj Root (conj Lt (conj Mb Sw))) eq_refl Run Mg Cc Sz I).
Qed.
End lin3ya4_rear1.

Module lin3ya4_rear4.
(* The same two-visit return covers every full merge. *)
Import lin3r_rules lin3e221_loop lin3e35_kap lin3e699_guard lin3y03_num.
Local Open Scope nat_scope.
Local Notation pK := lin3e83_law.pK.
Local Notation RearStop := lin3ya4_rear0.RearStop.
Local Notation chooseStop := lin3e787_stop.chooseStop.
Local Opaque lin3e699_guard.lastTurn lin3e83_law.pK lin3e35_kap.PK.
Section Stop.
Variables n z:nat.
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Hypotheses (Ek:k=z+7) (K4:k mod 4=0) (Pk:(64<=pK k)%Z).
Lemma K7r : 7<=k. Proof. clear -Ek. lia. Qed.
Lemma cb_ok a b : a<=4 -> b<=9 -> a*PK k+b<=4*PK k+9.
Proof. intros A B. pose proof (Nat.mul_le_mono_r a 4 (PK k) A). lia. Qed.
Theorem rear_exitS TD hh cb : lin3xs4_kid.sizes n hh cb -> cb<=4*PK k+9 -> 4<=lin3e705_end.turnsLeft (S n) hh -> lin3ya5_kstop.trailExitS n TD hh cb -> lin3ya4_rear0.RearLaw n TD -> RearStop n hh cb.
Proof.
 intros Sz Cb U Ex Law. split;[exact Sz|]. exists TD. split;[exact Law|]. intros u m Sw.
 exact (lin3ya4_rear1.read_exit n TD hh cb u m K7r Cb (lin3w23_marker.last_marker k (PeanoNat.Nat.lt_le_incl _ _ K7r) Pk) Ex U Sw).
Qed.
(* the law of a chooser mode, over any rear *)
Lemma law_of mode : (forall rear c0,lin3xs4_stop.siteR n rear c0 -> exists dst,c0 -[tm]->* dst /\ lin3f01_site.tailSite n q rear mode dst) -> lin3ya4_rear0.RearLaw n (fun rear=>lin3f01_site.tailData n q rear mode).
Proof. intros Law rear c Site. exact (lin3xu6_kid.kid_site n mode rear c K7r K4 (Law rear) Site). Qed.
Lemma law_guard mode : chooseStop k q=mode -> lin3f01_site.tailGuard n q mode -> lin3ya4_rear0.RearLaw n (fun rear=>lin3f01_site.tailData n q rear mode).
Proof.
 intros Cs G. apply law_of. intros rear c (Test & Site). rewrite Cs in Test,Site.
 exact (lin3f01_site.selected_tail n q rear mode c (lin3e700_space.room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K7r)) (lin3f01_site.last_room n (PeanoNat.Nat.lt_le_incl _ _ K7r)) Test (lin3f01_site.guard_room _ _ _ G) Site).
Qed.
Lemma law_tail mode : lin3y03_num.tailStop k mode -> lin3ya4_rear0.RearLaw n (fun rear=>lin3f01_site.tailData n q rear mode).
Proof. intros (Cs & Ta). exact (law_guard mode Cs (lin3ex4_kid.guard_of n _ K7r Cs Ta (lin3f03_guard.arith_four k q _ Ta))). Qed.
Lemma exit_mode mode hh cb : lin3x04_exits.trailExit n mode hh cb -> lin3ya5_kstop.trailExitS n (fun rear=>lin3f01_site.tailData n q rear mode) hh cb.
Proof. intros H rear h a t g R Fb Td Pay. destruct (H rear h a t g R Fb Td Pay) as (E & X). subst h. exact X. Qed.
Theorem rear_mode mode hh cb : lin3xs4_kid.sizes n hh cb -> cb<=4*PK k+9 -> 4<=lin3e705_end.turnsLeft (S n) hh -> lin3x04_exits.trailExit n mode hh cb ->
 lin3ya4_rear0.RearLaw n (fun rear=>lin3f01_site.tailData n q rear mode) -> RearStop n hh cb.
Proof. intros Sz Cb U Ex Law. exact (rear_exitS _ hh cb Sz Cb U (exit_mode mode hh cb Ex) Law). Qed.
Lemma turns hh : 18+4*q<=hh<=20+4*q -> 4<=lin3e705_end.turnsLeft (S n) hh.
Proof. intro H. apply (lin3x04_stop.turns_any n z hh Ek). clear -H. lia. Qed.
Theorem rear_one : chooseStop k q=lin3e787_stop.CrossOne -> RearStop n (18+4*q) (PK k+4).
Proof.
 intro Cs. destruct (lin3xu5_kid.one_parts n z Ek K4 Cs) as (_ & Cb & U & Ex).
 exact (rear_mode _ _ _ (lin3xs4_kid.sizes_of n One K7r) Cb U Ex (law_of _ (fun rear c=>lin3xs4_more.one_siteO n rear c (PeanoNat.Nat.lt_le_incl _ _ K7r) Cs))).
Qed.
Theorem rear_merge : stopP k Full -> RearStop n (20+4*q) (3*PK k+8).
Proof.
 intros (B & _). pose proof (turns (20+4*q) ltac:(clear;lia)) as U. pose proof (lin3v04_band.full_stop _ _ B) as Cs.
 apply (rear_mode lin3e787_stop.MergeTwo _ _ (lin3xs4_kid.sizes_of n Full K7r) (cb_ok 3 8 ltac:(clear;lia) ltac:(clear;lia)) U (lin3x04_exits.merge_exit n K7r K4 B U)).
 apply law_of. intros rear c (Test & Site). rewrite Cs in Test,Site. cbn [lin3e787_site.selected] in Site.
 exact (lin3v04_tail.tail_merge_base n q rear c (lin3e700_space.room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K7r)) Test (lin3v04_band.full_deficit k (PeanoNat.Nat.lt_le_incl _ _ K7r) B) Site).
Qed.
Theorem rear_three : stopP k Three -> RearStop n (20+4*q) (3*PK k+8).
Proof.
 intro T. pose proof (turns (20+4*q) ltac:(clear;lia)) as U.
 exact (rear_mode _ _ _ (lin3xs4_kid.sizes_of n Three K7r) (cb_ok 3 8 ltac:(clear;lia) ltac:(clear;lia)) U (lin3w32_cthree.three_exit n K7r K4 (proj1 T) (proj2 T) U) (law_tail _ T)).
Qed.
Theorem rear_strip : lin3xp0_stop.threeWideP k -> RearStop n (20+4*q) (3*PK k+8).
Proof.
 intro W. destruct (lin3xt6_kid.strip_parts n z Ek K4 W) as (Rm & U & Ex).
 exact (rear_mode _ _ _ (lin3xs4_kid.sizes_of n Three K7r) (cb_ok 3 8 ltac:(clear;lia) ltac:(clear;lia)) U Ex (law_of _ (fun rear c=>lin3xs4_more.three_siteO n rear c (PeanoNat.Nat.lt_le_incl _ _ K7r) (proj1 W) Rm))).
Qed.
Theorem rear_full : lin3xs8_band.fullFour k q -> RearStop n (18+4*q) (PK k+4).
Proof.
 intro W. pose proof K7r as K. pose proof (lin3xv1_date.root_before_stop k (PeanoNat.Nat.lt_le_incl _ _ K)) as Cq.
 destruct (lin3w41_level.lift_sides n z Ek) as (Rm & U4). split;[exact (lin3xs4_kid.sizes_of n One K)|]. exists (lin3ya4_rear0.putTail n). split.
 - intros rear c Site. destruct (lin3xe9_pass.last_rows k (PeanoNat.Nat.lt_le_incl _ _ K) Cq) as (In & Keep).
   destruct (lin3xs8_stop.full_siteR n rear c (PeanoNat.Nat.lt_le_incl _ _ K) W Rm Site In Keep) as (mid & Run & Pay & At).
   destruct (lin3f02_site.four_single n K4) as (E & One).
   destruct (lin3xs8_series.full_series n q (lin3e710_exact.externalGap k q) (lin3e700_space.room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K)) Rm (lin3xs8_band.chooses_full k q (PeanoNat.Nat.lt_le_incl _ _ K) W) Pay) as (_ & _ & _ & _ & _ & X & N).
   destruct (lin3f02_last.tail_child n (lin3e91_chain.Fb1R (S n)) _ _ _ _ _ mid E One X N At) as (dst & Pg & F).
   exists dst. split;[exact (progress_trans _ _ _ _ Run Pg)|]. do 5 eexists. split;[|exact (conj Pay F)].
   unfold lin3ya4_rear0.putTail. cbv zeta. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
   split;[exact (lin3xs8_band.fullcap k q ltac:(clear -K;lia) (lin3xs8_band.chooses_full k q (PeanoNat.Nat.lt_le_incl _ _ K) W))|reflexivity].
 - intros u m Sw. refine (lin3ya4_rear0.read_lift n z u m Ek K4 W Rm U4 _ Sw).
   exact (lin3xf5_scan.last_bound (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) (S q) ltac:(clear - Cq;lia)
     (lin3xs8_fee.fee_cap6 k (PeanoNat.Nat.lt_le_incl _ _ K) Pk
       ltac:(destruct W as [W1 _];clear - W1;lia))).
Qed.
End Stop.
End lin3ya4_rear4.

Module lin3yb2_site.
(* A slot followed by the late head at any nesting depth. *)
Import lin3r_rules lin3e221_loop lin3e35_kap lin3e36_res lin3e92_inv lin3e92_crossz lin3e83_law lin3e108_l1s lin3e37_lean lin3e137_cnt lin3e134_era
 lin3e368_origin lin3e134_tok lin3e134_pat lin3e134_end lin3e93_sweep lin3v09_head lin3xv8_fstep lin3xe0_trail lin3h05_origin lin3h94_tail lin3h94_fold
 lin3e787_stop lin3e227_relay lin3e223_place lin3e224_class lin3ya9_ltrail lin3e221_place lin3e222_pair lin3e223_cycle lin3e224_rear lin3e223_token
 lin3e787_after lin3h94_placed.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation run := lin3b2_rle.run.
Theorem late_slot o mm bs Lf g n Fb h i t w (Rp:list run) F c :
 let ka:=level n in let a:=trailIndexO ka o h in let T:=tokJ ka (i+2) (t+2) in
 6<=ka -> 1<=t -> i0K ka+4<=firstIndex o h -> lin3e36_resK.fitsK ka F -> a<=F -> 4<=a -> firstIndex o h=i0K ka+a -> i0K ka+(a-2)=i -> 2*S h+4<=cntA (S n) o ->
 valOKh ka i (t+1) -> expOK i (2+t) -> (2^pK ka<=1280*Yq ka i (2+t))%Z -> (capK ka<=tokJ ka (i+2) (t+1))%Z ->
 S mm<=PK ka -> lin3xe0_trail.headOK ka T (firstn (S mm) (lin3e17_val.dtsN (PK ka))) bs Lf g ->
 slot n o h t (Placed w) (lin3e96_ind.Lres (S n) Fb) (lin3b2_rle.den Rp 0inf) c ->
 exists dst,c -[tm]->* dst /\
  tailAtO o n (lin3e96_ind.Lres (S n) Fb) (S h) (a+2) t (L6K ka) (fallObjE ka T bs Lf g [] (lin3xw6_site.shortTrainN ka (S mm) w Rp)) dst /\
  turnsLeftO o (S n) h=S (turnsLeftO o (S n) (S h)) /\
  seriesL ka t (tailSeedO o (S n)+1) (turnsLeftO o (S n) h) (trlO ka (i0K ka+(a+2-2)) t (L6K ka) [] (finalPlanO o n (S h))).
Proof.
 intros ka a T K7 T1 I1 Ft Fn A4 X Ei N V1 Ex Price Cp Mb Wn Sl.
 destruct (placed_trailO o n h t w (lin3e96_ind.Lres (S n) Fb) Rp c F I1 Ft Fn T1 ltac:(fold ka a;rewrite Ei;exact V1) Sl) as (_ & Start).
 fold ka a in Start. rewrite lin3f12_gap.six_gap in Start.
 destruct (finish_cross_fallO o _ bs Lf g n (lin3e96_ind.Lres (S n) Fb) h a t _ (lin3xw6_site.shortTrainN ka (S mm) w Rp) c K7 A4 T1 X N ltac:(fold ka;rewrite Ei;exact Ex) ltac:(fold ka;rewrite Ei;exact Price) ltac:(fold ka;rewrite Ei;exact Cp)
   ltac:(fold ka;rewrite Ei;exact Wn) (lin3xw6_site.train_firstN ka (S mm) w _ Mb) Start) as (dst & Run & End & Tu & Ser).
 fold ka in End,Ser. rewrite Ei in End. exists dst. exact (conj Run (conj End (conj Tu Ser))).
Qed.
(* CrossTwo and CrossFour use the same trail. The slot is one or
   three pairs after the origin of the turn. Only the latter carries
   the older word behind the closing gap. *)
Import lin3e308_gate.
Definition cpMode (four:bool) := if four then CrossFour else CrossTwo.
Definition cpMerge (four:bool) := if four then MergeFour else MergeTwo.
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
Definition cpFactor (four:bool) (y:Z) := if four then (1021*256*1021*y)%Z else (1021*y)%Z.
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

(* This is the common part of a pairSite and a stop_arrival. *)
Definition cpSite o n q mode Fb R c := let k:=level n in let j:=cpBase o q in let d:=cpDate o q in
 let i:=indexO o q+8 in let t:=S (S (countO o q)) in
 gates k i t /\ exists s x,carryData k i t s x /\
 let w:=lowerGap k j d (bigToken s x) in
 (2*p4 (upperP k)<=Z.of_nat w)%Z /\
 afterFirst n o (pairsO o q) d w (lin3e96_ind.Lres (S n) Fb) (lin3b2_rle.den R 0inf) mode c.
Lemma cp_slot o n q b Fb R c : let k:=level n in let j:=cpBase o q in let d:=cpDate o q in
 7<=k -> largeExp k j d -> stopSpec k j d (cpMode b) -> cpSite o n q (cpMode b) Fb R c ->
 exists cr w,cpPaid b k cr /\ lin3xv3_num.gapSizeR k w /\
 slot n o (cpHead o q b) (cpAge o q b) (Placed w) (lin3e96_ind.Lres (S n) Fb)
  (lin3b2_rle.den (cpBack b k cr R) 0inf) c.
Proof.
 intros k j d K Lg Test (A & s & x & C & Bound & After).
 fold k j d in A,C,Bound,After.
 assert (Ej:firstIndex o (pairsO o q)=j).
 { unfold j,cpBase,nextEight,indexO,pairsO,firstIndex. destruct o;cbn [origin];lia. }
 unfold afterFirst in After. cbv zeta in After. rewrite Ej in After.
 set (w:=lowerGap k j d (bigToken s x)) in *.
 unfold cpHead,cpAge,cpSkip,cpTick. destruct b;cbv beta iota zeta.
 - destruct (lin3v20_price.rear_priceG k _ _ j d s x K A C (lin3v20_price.spec_gates k j d K Lg Test)) as (RP & RN).
   pose proof Test as (_ & Pay2 & Three & _).
   destruct After as (_ & After). rewrite <-lin3f01_enter.older_runs in After.
   exists (cycleRear k j d w),(produced k j d). split;[exact (conj RP RN)|]. split.
   + destruct (lin3f14_gap.cycle_band k j d ltac:(lia) Pay2 Three) as ((G1 & G2) & G3).
     pose proof (lin3xu9_lift.upper_square k ltac:(lia)) as Uq.
     unfold lin3e774_residue.scale in Uq. rewrite <-!lin3e93_sweep.p4_eq in Uq.
     split;[|exact G3]. split;[exact G1|]. clear -G2 Uq;lia.
   + replace (pairsO o q+3) with (S (S (S (pairsO o q)))) by lia.
     replace (cpDate o q+2) with (S (S d)) by (unfold d;lia). exact After.
 - exists 0,w. split;[exact I|]. split.
   + exact (lin3xu9_lift.gap_wide k w ltac:(lia)
       (lin3xu9_site.gap_two k (indexO o q+8) (S (S (countO o q))) j d s x ltac:(lia) (proj1 Test) eq_refl eq_refl C A Bound)).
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
 pose proof (lin3w24_room.token_form k i j ltac:(lia)) as Tf. cbv zeta in Tf. fold t in Tf. fold a in Tf.
 destruct (lin3e92_crossz.Yq_form k i j J E) as (z & Ez & _).
 rewrite Ez in Tf. replace (320*lin3e83_law.uK k+103+(5*z+2)) with ((64*lin3e83_law.uK k+21+z)*5) in Tf by ring.
 rewrite Z.div_mul in Tf by lia.
 pose proof (lin3w24_room.six_value k) as Sx. fold a in Sx.
 assert (T3e:T3*3=t-14) by (unfold T3;(clear - D3 Kr t x;lia)).
 unfold lin3xv3_lwin.dfOf. fold t. rewrite Dt. unfold lin3xw6b_core.DT,lin3xw6b_core.lowT.
 rewrite <-HY,Ez. clear - Dt Sx T3 T3e Tf a t;lia.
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

Module lin3ya9_fread.
(* The register reading of a late or nested late CrossFour trail for either head digit x (x = 1 pinch, fold, line; x = 0 the child), any nesting depth m,
   for every route, in the bounded form StepM (so the child's exit statement can use it).
   fall_four : lin3xe0_walk.fall_rear (closing gap g, train A of PK-1-m markers with closing gap w) and the older word with gap cr.
   Exit K1, digit 1-x, residue 3, the size of the lean CrossFour exit for every m and x (lin3xu6_core.lean_four). *)
Import lin3b2_rle lin3e108_l1s lin3e35_kap lin3e707_token lin3e20_zone lin3e714_reserve lin3f10_guard lin3i03_meter lin3e105_skel lin3e93_sweep lin3xe0_trail
 lin3xe0_walk lin3xv8_fstep lin3e216_room lin3xt6_core lin3e51_wakef lin3e223_place.
Local Open Scope nat_scope.
Lemma gap_rear k w : 3<=k -> lin3xv3_num.gapSizeR k w -> (p4 (P0K k)<=Z.of_nat w<=64*p4 (upperP k))%Z /\ rN (N.of_nat w)=3.
Proof.
 intros K ((Wlo & Whi) & Wm). destruct (large_scale k K) as (_ & B1 & B2).
 assert (AA:(p4 (PK k)<=p4 (PK k)*p4 (PK k))%Z) by (apply Z.le_mul_diag_r;clear - B1 B2;lia). split;[clear - AA B1 B2 Wlo Whi;lia|].
 unfold lin3e105_skel.rN. assert (X:Z.of_N (N.of_nat w mod 4)=3%Z) by (rewrite N2Z.inj_mod,nat_N_Z;exact Wm). clear -X. lia.
Qed.
Theorem fall_four m x r k f w0 nt sd u os T b0 bs Lf g w cr Rr d0 : let p:=2*PK k+3 in
 x<=1 -> (x=0 -> f=false) -> rOK r -> (rOK (r+1) /\ (r<=536870911)%Z) ->
 6<=k -> 1<=sd<=8 -> lin3x04_series.seriesL k nt sd u os -> 4<=u<=P0K k -> nt<=P0K k -> 64<=w0<=3*PK k+20 ->
 Forall (broad k) ([Z.to_N (T-2)]++List.map (fun b=>(b-2)%N) (rev bs)) -> broad k (b0-2)%N -> rN (b0-2)%N=2 ->
 1<=Lf -> S Lf<=PK k -> length bs+Lf+1=PK k+m -> m<=P0K k ->
 (p4 (P0K k)<=Z.of_N g<=64*p4 (PK k))%Z -> rN g=2 ->
 lin3xv3_num.gapSizeR k w -> lin3f15_child.rearPrice k cr -> rN (N.of_nat cr-lin3e51_wakef.bneed p)=3 ->
 phaseX r k x f w0 d0 ->
 exists q obj len e,StepM d0 obj len e /\ q+sd=w0+u*(PK k+3)+nt+3*PK k+8 /\
  margin (r+1) (p4 (upperP k)) K1 (1-x) q 3 e /\
  den (runsL k os (lin3xv8_fstep.fallObjE k T (b0::bs) Lf g [] (lin3xw6_site.shortTrainN k (S m) w (lin3f01_enter.olderRuns k cr Rr)))) 0inf=obj (den Rr 0inf).
Proof.
 intros p X01 Xf R0 (R1 & Rc) K7 Sd Ser (U4 & Ub) Tb (W0l & W0h) FB B0 Rs L1 Lp1 Lb Mb G Gr Gs (Bc & Clo & Chi) RN D1.
 assert (K:3<=k) by lia. fold p in Bc,Clo,Chi.
 destruct (gap_rear k w K Gs) as (Gw & Gm).
 destruct (fall_rear m x r k f w0 nt sd u os T b0 bs Lf g w (lin3f01_enter.olderRuns k cr Rr) d0 X01 Xf R0 (conj R1 Rc) K7 Sd Ser (conj U4 Ub) Tb
   (conj W0l W0h) FB B0 Rs L1 Lp1 Lb Mb G Gr Gw Gm D1) as (qd & obj & len & e & Step & Eqd & Q66 & Qc & M & Eq).
 pose proof (compare_p4 (P0K k) (upperP k) ltac:(unfold upperP,Pnx,PK;lia)) as Up.
 destruct (older_dead (r+1) k x false qd e (N.of_nat cr) X01 R1 K Q66 ltac:(fold p;unfold p;lia)
   Bc ltac:(fold p;lia) M) as (e2 & Ew & Mf).
 fold p in Mf. rewrite RN in Mf.
 pose proof (StepM_trans _ _ _ _ _ _ _ Step (vitemVM_ok _ _ _ Ew)) as Run.
 eexists. do 2 eexists. exists e2. split;[exact Run|]. split;[|split;[exact Mf|]].
 - unfold p in *. lia.
 - refine (eq_trans Eq _). rewrite lin3f15_child.older_item. reflexivity.
Qed.
End lin3ya9_fread.

Module lin3yb2_route.
(* The trail with the shorter train, for any route and either crossing.
   An older word, when present, takes the exit from KV to K1. *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law
 lin3e35_kap lin3e92_crossz lin3f01_enter lin3e216_room lin3e93_sweep lin3e709_walk lin3e707_token lin3e223_place lin3e20_zone lin3f10_guard lin3e714_reserve
 lin3xt6_core lin3xt6_route lin3h94_tail lin3h94_fold.
Local Open Scope nat_scope.
Definition lateRearT k (T:Z) e0 es w (O:list lin3b2_rle.run) : list lin3b2_rle.run := let df:=lin3xv3_lwin.dfOf k T in
 lin3xv8_fstep.fallObjE k T (lin3xw6_chain.chainBs (PK k) (PK k-1) df (e0::es)) (lin3xw6_chain.chainLf (PK k-1) (e0::es)) (lin3xw6_chain.chainG (PK k) df (e0::es)) [] (lin3xw6_site.shortTrainN k (S (length es)) w O).
Definition lateW {o n} (RT:Route o n) u t := rt_w RT+u*(PK (level n)+3)+t+PK (level n)+4-(tailSeedO o (S n)+1)-rt_x RT.
Definition lateP {o n} (RT:Route o n) u t (e:sst) := lin3e714_reserve.margin (rt_r RT+1) (p4 (upperP (level n))) KV (rt_x RT) (lateW RT u t) 3 e.
Definition lateFourW {o n} (RT:Route o n) u t :=
 rt_w RT+u*(PK (level n)+3)+t+3*PK (level n)+8-(tailSeedO o (S n)+1).
Definition lateFourP {o n} (RT:Route o n) u t (e:sst) :=
 lin3e714_reserve.margin (rt_r RT+1) (p4 (upperP (level n))) K1 (1-rt_x RT) (lateFourW RT u t) 3 e.
Theorem late_land o n (RT:Route o n) Fb h a t i j e0 es w Rr (four:bool) cr :
 let ka:=level n in let u:=turnsLeftO o (S n) h in let T:=tokJ ka i j in
 6<=ka -> 4<=a -> firstIndex o h=i0K ka+a -> 2*S h+4<=cntA (S n) o -> 2<=j -> expOK i j -> lin3xw6_chain.nestW ka e0 es T ->
 lin3x04_series.seriesL ka t (tailSeedO o (S n)+1) u (trlO ka (i0K ka+(a+2-2)) t (L6K ka) [] (finalPlanO o n (S h))) ->
 4<=u<=P0K ka -> t<=P0K ka -> lin3xv3_num.gapSizeR ka w -> lin3yb2_site.cpPaid four ka cr ->
 rt_land RT Fb (S h) (a+2) t (L6K ka) (lateRearT ka T e0 es w (lin3yb2_site.cpBack four ka cr Rr)) (if four then lateFourP RT u t else lateP RT u t) Rr.
Proof.
 intros ka u T K7 A4 Xa Hc J2 Ex Win Ser U4 T1 Gs Pay.
 destruct (rt_bit RT) as (X1 & Xf). destruct (rt_res RT) as (R0 & R1 & Rc). pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tag. fold ka in Sz.
 destruct (lin3xw6_chain.nestW_fall ka i j e0 es K7 J2 Ex Win) as (b0 & bs & EB & _ & FB & B0 & Rs & L1 & Lp1 & Lb & Gg & Gr & Mb). fold T in EB,FB,B0,Rs,L1,Lp1,Lb,Gg,Gr,Mb.
 apply (rt_open RT);[clear -A4;lia|unfold firstIndex in *;fold ka;clear -Xa;lia|exact Hc|]. fold ka. intros d0 D0.
 destruct four.
 { destruct Pay as (RP & RN).
   destruct (lin3ya9_fread.fall_four (length es) (rt_x RT) (rt_r RT) ka (rt_f RT) (rt_w RT) t (tailSeedO o (S n)+1) u _ T b0 bs _ _ w cr Rr d0
     X1 Xf R0 (conj R1 Rc) K7 ltac:(clear -Tag;lia) Ser U4 T1 Sz FB B0 Rs L1 Lp1 Lb Mb Gg Gr Gs RP RN D0)
     as (qx & obj & len & e & St & Qx & Mg & Eq).
   exists obj,len,e. split;[exact St|]. split.
   - unfold lateFourP,lateFourW. fold ka.
     replace (rt_w RT+u*(PK ka+3)+t+3*PK ka+8-(tailSeedO o (S n)+1)) with qx by (clear -Qx;lia). exact Mg.
   - unfold lateRearT. cbv zeta. rewrite EB. exact Eq. }
 pose proof (lin3ya9_fread.gap_rear ka w ltac:(clear -K7;lia) Gs) as Gw.
 destruct (lin3xe0_walk.fall_rear (length es) (rt_x RT) (rt_r RT) ka (rt_f RT) (rt_w RT) t (tailSeedO o (S n)+1) u _ T b0 bs _ _ w Rr d0
   X1 Xf ltac:(unfold rOK,lin3f10_guard.rOK in *;clear -R0 Rc;lia) ltac:(unfold rOK,lin3f10_guard.rOK in *;clear -R0 Rc;lia) K7 ltac:(clear -Tag;
   lia) Ser U4 T1 Sz FB B0 Rs L1 Lp1 Lb Mb Gg Gr (proj1 Gw) (proj2 Gw) D0) as (qx & obj & len & e & St & Qx & _ & _ & Mg & Eq).
 exists obj,len,e. split;[exact St|]. split.
 - unfold lateP. fold ka. unfold lateW. fold ka.
   replace (rt_w RT+u*(PK ka+3)+t+PK ka+4-(tailSeedO o (S n)+1)-rt_x RT) with qx by (clear -Qx;lia). exact Mg.
 - unfold lateRearT. cbv zeta. rewrite EB. exact Eq.
Qed.
Lemma win_head k i j e0 es : 6<=k -> 2<=j -> lin3xw6_chain.nestW k e0 es (tokJ k i j) -> let df:=lin3xv3_lwin.dfOf k (tokJ k i j) in
 S (length es)<=PK k /\ (expOK i j -> lin3xe0_trail.headOK k (tokJ k i j) (firstn (S (length es)) (lin3e17_val.dtsN (PK k))) (lin3xw6_chain.chainBs (PK k) (PK k-1) df (e0::es)) (lin3xw6_chain.chainLf (PK k-1) (e0::es)) (lin3xw6_chain.chainG (PK k) df (e0::es))).
Proof.
 intros K J Win df. split.
 - pose proof (lin3xw6_chain.chain_len k (e0::es) (PK k) (PK k-1) df Win ltac:(discriminate)) as Cl. cbn [length] in Cl. clear -Cl. lia.
 - intro Ex. destruct (lin3xw6_chain.nestW_fall k i j e0 es K J Ex Win) as (b0 & bs & Eb & Fo). fold df in Eb,Fo. rewrite Eb. exact (proj1 Fo).
Qed.
(* The full head can finish on KE instead of KV. It then needs one
   fewer symbol. With an older word both paths finish on K1. *)
Definition plainP {o n} (RT:Route o n) u t (four e:bool) :=
 if four then lateFourP RT u t else
 lin3xs8_wroute.deadX (rt_r RT+1) (p4 (upperP (level n))) (rt_x RT) e
 (lateW RT u t-(if e then 1 else 0)) 3.

Theorem plain_land o n (RT:Route o n) Fb h t w Rr (four wide:bool) cr :
 let k:=level n in let a:=trailIndexO k o h in let u:=turnsLeftO o (S n) h in let i:=i0K k+(a-2) in
 let e:=if wide then lin3e709_walk.lastSide (rt_f RT) u else false in
 let Y:=Yq k i (2+t) in
 4<=a -> firstIndex o h=i0K k+a -> 2*h+4<=cntA (S n) o -> 3<=t -> 2*t<=firstIndex o h+2 -> 4<=u ->
 expOK i (2+t) -> (2^pK k<=1280*Y)%Z ->
 (if wide then (4*2^pK k<=3840*Y)%Z else (960*Y<2^pK k)%Z) ->
 (capK k<=tokJ k i (t+1))%Z ->
 (p4 (P0K k)<=Z.of_N (lin3v21_fser.leanGap k i t (L6K k)))%Z ->
 lin3xv3_num.gapSizeR k w -> lin3yb2_site.cpPaid four k cr ->
 rt_land RT Fb h a t (L6K k) (trainRuns (PK k) w (lin3yb2_site.cpBack four k cr Rr)) (plainP RT u t four e) Rr.
Proof.
 intros k a u i e Y A4 X N T Td U4 Ex Pr Cut Cap Lr Gs Paid.
 assert (K:3<=k) by (unfold k,level;lia).
 destruct (lin3ya9_fread.gap_rear k w K Gs) as (Wb & Wr).
 assert (Sm:2*t+2*u<=cntA (S n) o+2).
 { destruct (turns_specO o (S n) h N) as (_ & H). fold u in H.
   unfold firstIndex in Td. clear -H Td. destruct o;cbn [origin] in *;lia. }
 pose proof (rt_tag RT) as Tag. pose proof (rt_size RT) as Sz. fold k in Sz.
 pose proof (proj1 (rt_bit RT)) as X1.
 subst e. destruct wide.
 - destruct (lin3h96_stop.stop_series o n h t (L6K k) A4 X N ltac:(lia) Ex Pr Cut Cap (N.le_refl _)) as (Ser & _).
   assert (W:(p4 (PK k)<=Z.of_nat w<=64*p4 (upperP k))%Z).
   { destruct (lin3e707_token.large_scale k K) as (_ & B1 & B2).
     assert (AA:(p4 (PK k)<=p4 (PK k)*p4 (PK k))%Z) by (apply Z.le_mul_diag_r;clear - B1 B2;lia).
     destruct Gs as ((G & _) & _). clear -AA Wb G;lia. }
   destruct four.
   + destruct Paid as (RP & RN).
     pose proof (lin3xs8_wroute.full_wordX o n RT Fb h a t w (olderRuns k cr Rr)
       A4 X N ltac:(lia) Sm U4 Ser W cr Rr eq_refl Wr RP) as L.
     fold k u in L. rewrite RN in L. unfold plainP,lateFourP,lateFourW. fold k.
     replace (rt_w RT+u*(PK k+3)+t+3*PK k+8-(tailSeedO o (S n)+1))
       with (rt_w RT+u*(PK k+3)+t-(tailSeedO o (S n)+1)+PK k+(2*PK k+3)+5) by (clear -Tag Sz;lia). exact L.
   + pose proof (lin3xs8_wroute.full_deadX o n RT Fb h a t w Rr A4 X N ltac:(lia) Sm U4 Ser W) as L.
     fold k u in L. rewrite Wr in L. unfold plainP,lateW. fold k. cbv beta iota zeta in L|-*.
     replace (rt_w RT+u*(PK k+3)+t+PK k+4-(tailSeedO o (S n)+1)-rt_x RT-
       (if lin3e709_walk.lastSide (rt_f RT) u then 1 else 0)) with
       (rt_w RT+u*(PK k+3)+t-(tailSeedO o (S n)+1)+PK k+
       (if lin3e709_walk.lastSide (rt_f RT) u then 3-rt_x RT else 4-rt_x RT))
       by (clear -Tag Sz X1;destruct (lin3e709_walk.lastSide (rt_f RT) u);lia). exact L.
 - destruct (lin3xu6_ser.series_lean_at o n h a t (L6K k) K A4 X N ltac:(lia) Ex Cut Pr Cap (N.le_refl _) Lr) as (Ser & T14).
   destruct four.
   + destruct Paid as ((Bc & Prc) & RN). unfold plainP,lateFourP,lateFourW. fold k.
     replace (rt_w RT+u*(PK k+3)+t+3*PK k+8-(tailSeedO o (S n)+1)) with
       (lin3xu6_route.wordW RT u t) by (unfold lin3xu6_route.wordW;fold k;clear;lia).
     pose proof (lin3e216_room.compare_p4 (P0K k) (upperP k) ltac:(unfold upperP,Pnx,PK;clear;lia)) as Up.
     pose proof (lin3xu6_route.word_route o n RT Fb h a t (N.of_nat w) (N.of_nat cr) (trainRuns (PK k) w (olderRuns k cr Rr)) Rr A4 X N ltac:(lia)
       Sm U4 Ser T14 Lr ltac:(rewrite nat_N_Z;exact Wb) Wr Bc ltac:(fold k;clear -Prc Up;lia)
       ltac:(rewrite lin3f13_dead.dead_render,lin3f15_child.older_item;reflexivity)) as L.
     fold k u in L. rewrite RN in L. exact L.
   + pose proof (lin3xu6_route.dead_route o n RT Fb h a t (N.of_nat w) _ Rr A4 X N ltac:(lia)
       Sm U4 Ser T14 Lr ltac:(rewrite nat_N_Z;exact Wb) (lin3f13_dead.dead_render k w Rr)) as L.
     rewrite Wr in L. unfold plainP. cbv beta iota zeta. rewrite Nat.sub_0_r. exact L.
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
 let P:=PK (level n) in rt_w RT+cpTurns o n q*(P+3)+cpDate o q+4*P+12-(tailSeedO o (S n)+1).
(* With no cascade, the short crossing gives KV or KE and the long
   one K1. A cascade exchanges their roles. Only a full head can
   leave the short crossing on KE. *)
Definition cpNonK1 (b direct:bool) := if direct then negb b else b.
Definition cpExtra {o n} (RT:Route o n) q (b direct:bool) :=
 if direct then (if b then 1 else 0) else
 if lin3e709_walk.lastSide (rt_f RT) (cpTurns o n q+(if b then 0 else 2)) then 0 else 1.
Definition cpSide {o n} (RT:Route o n) q b :=
 if cpWide (level n) (cpAmount o q b (level n))
 then lin3e709_walk.lastSide (rt_f RT) (turnsLeftO o (S n) (cpHead o q b)) else false.
Definition cpSize {o n} (RT:Route o n) q b direct (e:bool) :=
 cpWidth RT q+cpExtra RT q b direct+(if cpNonK1 b direct then (if e then 1 else 2)-rt_x RT else 0).
Definition cpExit {o n} (RT:Route o n) q b direct (e:bool) :=
 let v:=cpNonK1 b direct in
 lin3e714_reserve.margin (rt_r RT+1) (p4 (upperP (level n))) (if v then (if e then KE else KV) else K1)
   (if v then rt_x RT else 1-rt_x RT) (cpSize RT q b direct e) 3.
Lemma cp_extra {o n} (RT:Route o n) q b direct : cpExtra RT q b direct<=1.
Proof. unfold cpExtra. destruct direct;[destruct b|destruct (lin3e709_walk.lastSide (rt_f RT) (cpTurns o n q+(if b then 0 else 2)))];lia. Qed.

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
 unfold cpExit,cpSize,cpWidth,cpNonK1,cpExtra,cpAge,cpTick,lin3yb2_route.plainP,lin3xs8_wroute.deadX,lin3yb2_route.lateFourP,lin3yb2_route.lateFourW,lin3yb2_route.lateW.
 rewrite U. destruct b,e;cbv beta iota zeta delta [negb];rewrite (Nat.mul_add_distr_r u);
 apply cp_margin;lia.
Qed.
Lemma cp_late (RT:Route o n) :
 (if b then lin3yb2_route.lateFourP RT u0 t else lin3yb2_route.lateP RT u0 t)=cpExit RT q b true false.
Proof. rewrite <-cp_plain. unfold lin3yb2_route.plainP. cbv beta iota zeta. rewrite Nat.sub_0_r. destruct b;reflexivity. Qed.
Lemma cp_drop (RT:Route o n) :
 (if b then lin3ya5_route.quadP RT u1 t else lin3xu9_route.dropsP RT u1 t)=cpExit (o:=o) (n:=n) RT q b false false.
Proof.
 pose proof (proj1 (proj2 cp_turns)) as U. pose proof (rt_tag RT) as Sd. pose proof (rt_size RT) as Sz. pose proof (proj1 (rt_bit RT)) as X.
 unfold cpExit,cpSize,cpWidth,cpNonK1,cpExtra,cpAge,cpTick,lin3ya5_route.quadP,lin3xu9_route.dropsP,lin3ya5_route.quadW,lin3ya5_route.sideR,lin3xu9_route.dropsW.
 rewrite U. destruct b;cbv beta iota zeta;rewrite (Nat.mul_add_distr_r u);
 apply cp_margin;lia.
Qed.
Local Notation a := (trailIndexO k o h).
Local Notation a' := (trailIndexO k o (S h)).
Local Notation i := (i0K k+(a-2)).
Local Notation Y := (cpAmount o q b k).
Local Notation direct := (cpNoDrop k Y).
Local Notation F := (pairBase k o m+10).
Hypothesis K : 7<=k.
Hypothesis D : first_dateO o k<=q.
Hypothesis Fit : lin3e36_resK.fitsK k F.
Hypothesis U4 : 4<=u.

(* Up to 60/13 the head fits directly. Up to 75/16 we instead read
   the nested head. Above that a cascade consumes the markers.
   The route determines which side will pay for the shorter child. *)
Variable RT : Route o n.
Definition cpHit Fb R src :=
 exists hh aa v R0 dst,src -[tm]->* dst /\ firstIndex o hh=i0K k+aa /\ 2*hh+4<=cntA (S n) o /\
 (L6K k<=v)%N /\ tailAtO o n (Lres (S n) Fb) hh aa t v R0 dst /\
 forall Fb',rt_land RT Fb' hh aa t v R0 (cpExit RT q b direct (cpSide RT q b)) R.

Theorem cp_read Fb R src : cpBand k Y -> stopSpec k j d (cpMode b) -> cpSite o n q (cpMode b) Fb R src -> cpHit Fb R src.
Proof.
 intros B Test Site.
 assert (Times:h=m+cpSkip b /\ t<=d+cpSkip b /\ t<=d+2 /\ 3<=t /\ 2*S h+4<=cntA (S n) o).
 { unfold cpHead,cpAge,cpSkip,cpTick,cpDate,twoExtra. destruct b;repeat split;lia. }
 destruct Times as (H & T1 & T2 & T3 & N).
 destruct (lin3h96_stop.stop_index o n q _ h t D H T1 T2) as (K3 & A4 & X & Ei & Td & Lg & Ex).
 change (i+2=cpIndex o q b) in Ei.
 destruct (cp_slot o n q b Fb R src K Lg Test Site) as (cr & w & Paid & Gs & Sl).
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
 assert (K6:6<=k) by lia.
 pose proof (lin3e134_tok.Yq_i2 k K3 i (2+t) Ex) as Yi.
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
   destruct (lin3h94_placed.placed_trailO o n h t w (Lres (S n) Fb) Rs src F I Fit ltac:(lia) ltac:(lia) V1 Sl) as (_ & Start).
   rewrite lin3f12_gap.six_gap in Start.
   assert (N0:2*h+4<=cntA (S n) o) by lia.
   destruct (lin3v09_head.cross_core o n _ h a t (L6K k) _ src A4 ltac:(lia) X N0 Ex Price
     (or_intror (lin3xu6_ser.room_exact k i t (L6K k) K3 Lr)) (N.le_refl _) Start) as (dst & Run & At).
   exists h,a,(L6K k),(lin3f01_enter.trainRuns (PK k) w Rs),dst.
   split;[exact Run|]. split;[exact X|]. split;[exact N0|]. split;[exact (N.le_refl _)|]. split;[exact At|].
   intro Fb'. rewrite <-cp_plain.
   refine (lin3yb2_route.plain_land o n RT Fb' h t w R b (cpWide k Y) cr A4 X N0 T3 Td ltac:(lia) Ex Price _ C Lr Gs Paid).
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
   destruct (lin3yb2_high.low_nest k _ _ K6 HT SmallBand Cut) as (e0 & es & Win).
   destruct (lin3yb2_route.win_head k (i+2) (t+2) e0 es K6 ltac:(lia) Win) as (Mb & Wf).
   destruct (late_slot o (length es) _ _ _ n Fb h i t w Rs F src K6 ltac:(lia) I Fit ltac:(lia)
     A4 X eq_refl N V1 Ex Price Cap Mb (Wf ltac:(rewrite (Nat.add_comm t 2);exact E2)) Sl)
     as (dst & Run & End & _ & Ser).
   exists (S h),(a+2),(L6K k),(lin3yb2_route.lateRearT k (tokJ k (i+2) (t+2)) e0 es w Rs),dst.
   split;[exact Run|]. split;[unfold firstIndex in *;lia|]. split;[exact N|]. split;[exact (N.le_refl _)|]. split;[exact End|].
   intro Fb'. rewrite <-cp_late.
   exact (lin3yb2_route.late_land o n RT Fb' h a t (i+2) (t+2) e0 es w R b cr K6 A4 X N ltac:(lia)
     ltac:(rewrite (Nat.add_comm t 2);exact E2) Win Ser ltac:(lia) Tb Gs Paid).
 - unfold cpNoDrop in Cut. apply Z.leb_gt in Cut. rewrite <-Eq in Cut.
   rewrite <-J in E2,Cap,P5,Cut,V2.
   destruct (lin3xw6c_cross.cross_tailA o n Fb h t w Rs src F I Fit Fn T3 N V1 V2 E2 Cut P5 Cap Gs Sl)
     as (vs & g & p & rest & Rt & dst & Run & Rear & A4' & X' & Ser & End).
   exists (S h),a',(L6K k),(trailRuns (vs++[g]) Rt),dst.
   split;[exact (progress_evstep _ _ _ Run)|]. split;[exact X'|]. split;[exact N|]. split;[exact (N.le_refl _)|]. split;[exact End|].
   intro Fb'. rewrite <-cp_drop.
   assert (Turn:4<=u1<=P0K k) by (clear -Tu Tu' U4 Ub;destruct b;lia).
   assert (Age:1<=t<=P0K k) by lia.
   pose proof (lin3xw6c_cross.lean_broad k K6) as Lean.
   destruct b.
   + destruct Paid as (RP & RN).
     exact (lin3ya5_route.quad_route o n RT Fb' (S _) _ _ _ vs g p rest cr Rt R A4' X' N Ser
       Turn Age Lean (or_introl (lin3ya5_lift.rear_side _ _ _ _ _ _ _ _ Rear)) RP RN).
   + exact (lin3xu9_route.drops_route o n RT Fb' (S _) _ _ _ vs g p rest Rt R A4' X' N Ser Turn Age Lean Rear).
Qed.

(* In a short merge the head is hidden. The route reads the same
   rear and sees the same size as after a cascade. *)
Theorem cp_end Fb R src : cpRange k Y ->
 stopSpec k j d (cpSelect b k Y) -> cpSite o n q (cpSelect b k Y) Fb R src ->
 cpHit Fb R src.
Proof.
 intros (Gate & Lo). unfold cpSelect. destruct (Z.leb_spec (2^pK k) (5*Y)) as [P|P].
 - intros Test Site. exact (cp_read Fb R src (conj Gate P) Test Site).
 - intros Test (A & s & x & C & Bound & After).
   assert (W:cpWide k Y=false) by (unfold cpWide;apply Z.leb_gt;clear -Lo P;lia).
   assert (Cut:direct=false) by (unfold cpNoDrop;apply Z.leb_gt;clear -Lo P;lia).
   unfold cpHit,cpSide. rewrite W,Cut,<-cp_drop.
   assert (Ej:firstIndex o m=j).
   { unfold cpBase,nextEight,indexO,pairsO,firstIndex. destruct o;cbn [origin];lia. }
   cbv beta iota zeta delta [lin3e787_after.afterFirst lin3e700_cross.fourthArrival] in After.
   rewrite Ej in After.
   assert (H:S h=m+S (cpSkip b) /\ t<=d+S (cpSkip b) /\ t<=d+2 /\ 2*S h+4<=cntA (S n) o).
   { unfold cpHead,cpAge,cpSkip,cpTick. destruct b;repeat split;lia. }
   destruct H as (H & T1 & T2 & N).
   destruct (lin3h96_stop.stop_index o n q _ (S h) t D H T1 T2) as (K3 & A4 & X & _ & _ & Lg & _).
   destruct cp_turns as (Tu & Tu' & Ub & Tb).
   assert (U:4<=u1<=P0K k) by (clear -Tu Tu' U4 Ub;destruct b;lia).
   assert (T:1<=t<=P0K k) by (unfold cpAge,cpTick in *;destruct b;lia).
   unfold cpHead,cpAge,cpSkip,cpTick in A4,X,N,U,T|-*. destruct b;cbv beta iota zeta in A4,X,N,U,T|-*.
   + replace (m+3) with (S (S (S m))) in A4,X,N,U|-* by lia.
     replace (d+2) with (S (S d)) in T|-* by lia.
     destruct After as (_ & Data & ->).
     set (cr:=lin3e223_cycle.cycleRear k j d (lin3e223_token.lowerGap k j d (bigToken s x))).
     set (side:=lin3ya5_route.sideR RT (turnsLeftO o (S n) (S (S (S (S m)))))).
     assert (Band:lin3xx5_lift.exactOK k side (lin3e701_range.deficit k (j+6) (2+S (S d))) (lin3e222_pair.produced k j d)).
     { rewrite (cp_meter o q true k K3 Lg) in Lo,P.
       apply (lin3xx5_num.drop_exact side k j d K);[| |exact Lg|exact Test|exact Lo|exact P].
       - unfold cpDate,twoExtra. lia.
       - unfold cpDate,twoExtra,countO,cpBase,nextEight,indexO. destruct o;cbn [origin];lia. }
     destruct (lin3ya5_site.merge_tail o n Fb q true side (lin3e222_pair.produced k j d) (lin3f01_enter.olderRuns k cr R)
       D Room Fit Test (conj eq_refl Band) Data) as (v & vs & g & p & rest & Rt & dst & Path & Pay & Bv & Rear & Ser & At).
     pose proof Test as (One & M2 & E4 & _).
     destruct (lin3w59_price.rear_price_base k _ _ s x K3 A C (conj One (conj M2 E4))) as (RP & RN).
     rewrite (lin3f01_enter.older_runs k cr R) in Path.
     exists (S (S (S (S m)))),(trailIndexO k o (S (S (S (S m))))),v,(trailRuns (vs++[g]) Rt),dst.
     split;[exact (progress_evstep _ _ _ Path)|]. split;[exact X|]. split;[exact N|].
     split;[exact Pay|]. split;[exact At|]. intro Fb'.
     exact (lin3ya5_route.quad_route o n RT Fb' _ _ _ v vs g p rest cr Rt R A4 X N Ser U T Bv Rear RP RN).
   + rewrite (Nat.add_1_r m) in A4,X,N,U|-*. rewrite (Nat.add_1_r d) in T|-*.
     destruct After as (Data & ->).
     change (11*2^pK k<=75*Yq k (j+2) (2+(d+1)))%Z in Lo. rewrite Nat.add_1_r in Lo.
     pose proof (lin3xu9_site.gap_two k _ _ j d s x K3 (proj1 Test) eq_refl eq_refl C A Bound) as Gs.
     destruct (lin3ya5_site.merge_tail o n Fb q false false (lin3e223_token.lowerGap k j d (bigToken s x))
       R D Room Fit Test (conj Gs Lo) Data)
       as (v & vs & g & p & rest & Rt & dst & Path & Pay & Bv & Rear & Ser & At).
     exists (S (S m)),(trailIndexO k o (S (S m))),v,(trailRuns (vs++[g]) Rt),dst.
     split;[exact (progress_evstep _ _ _ Path)|]. split;[exact X|]. split;[exact N|].
     split;[exact Pay|]. split;[exact At|]. intro Fb'.
     exact (lin3xu9_route.drops_route o n RT Fb' _ _ _ v vs g p rest Rt R A4 X N Ser U T Bv Rear).
Qed.
End Band.
End lin3yb3_site.

Module lin3yb3_reg.
(* The ordinary origin applies to the child as well as to pinch and fold. *)
Import Individual62 lin3r_rules lin3e20_zone lin3e221_loop lin3e35_kap lin3e83_law lin3e368_origin lin3e91_chain lin3e699_guard lin3e699_pin lin3e705_end
 lin3e712_rest lin3e787_stop lin3h05_origin lin3xt6_route lin3xt6_reg lin3yb2_site lin3yb3_site.
Local Open Scope nat_scope.
Section Pair.
Variables (n z:nat) (b:bool).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation j := (cpBase false q).
Local Notation d := (cpDate false q).
Local Notation u := (cpTurns false n q).
Local Notation direct := (cpNoDrop k (cpAmount false q b k)).
Hypothesis Kz : k=z+7.
Hypothesis St : chooseStop k q=cpSelect b k (cpFactor b (measured k q)).
Hypothesis B : cpRange k (cpFactor b (measured k q)).
Lemma pair_turns : u=lin3w60_step.uS n.
Proof.
 unfold cpTurns,pairsO,lin3w60_step.uS,lin3e705_gate.tailPairs. cbn [origin].
 replace (18-2*0+4*q+4) with (18+4*S q) by (clear;lia). reflexivity.
Qed.
Theorem pair_hit (RT:Route false n) rear src : lin3xs4_stop.siteR n rear src ->
 cpHit false n q b RT (Fb1R (S n)) (trailRuns (previousGaps k q) rear) src.
Proof.
 intros (Test & Site). rewrite St in Test,Site. assert (K:6<=k) by lia.
 pose proof (lin3e700_space.room_to_cross n K) as Rm. pose proof (proj1 Rm) as D.
 destruct (lin3f01_site.turn_facts n q Rm) as (_ & _ & _ & _ & F & _).
 assert (J:j=20+8*(q+2)) by (unfold cpBase,lin3e227_relay.nextEight,indexO;cbn [origin];lia).
 assert (T:d=3+2*(q+2)) by (unfold cpDate,lin3e227_relay.twoExtra,countO;cbn [origin];lia).
 assert (Meter:cpAmount false q b k=cpFactor b (measured k q)).
 { rewrite (cp_meter false q b k ltac:(lia) (lin3v20_tail4.large_line false n q D)).
   rewrite J,T,(lin3e699_guard.meter_formula k (q+2)). reflexivity. }
 refine (cp_end false n q b (lin3f01_site.last_room n K) ltac:(lia) D F _ RT _ _ _ _ _ _).
 - rewrite pair_turns. exact (lin3w60_step.uS_four n z Kz).
 - rewrite Meter. exact B.
 - rewrite Meter,J,T. exact Test.
 - rewrite Meter. unfold cpSite. cbv zeta. rewrite T.
   replace j with (firstIndex false (18+4*q)) by (rewrite J;unfold firstIndex;cbn [origin];lia).
   unfold cpSelect in *. destruct (Z.leb_spec (2^pK k) (5*cpFactor b (measured k q)));destruct b;exact Site.
Qed.
(* Read the saved gaps once at either exit. The first gap takes a
   turn on KV. The size after that turn is the common width plus e. *)
Hypothesis P64 : (64<=pK k)%Z.
Theorem pair_reg RT M :
 RegRoute n RT M -> rt_w RT<=lin3e456_mar.sweep_size (S n)+PK k+7 ->
 lin3v14_face.capF n (S z) (M (Fb1R (S n))) -> lin3xs4_stop.StopOK n z (S q).
Proof.
 intros [Er Ex Land] W Cap.
 set (v:=cpNonK1 b direct). set (qe:=cpWidth RT q+cpExtra RT q b direct).
 set (fr:=if v then lin3f27_link.FE else lin3f27_link.F1).
 assert (Sz:lin3ex4_pass.sizeP n z (M (Fb1R (S n))) fr qe (18+4*q+2)).
 { pose proof (cp_extra RT q b direct) as E. pose proof (rt_size RT) as R. pose proof (rt_tag RT) as T.
   assert (D:d=3+2*(q+2)) by (unfold cpDate,lin3e227_relay.twoExtra,countO;cbn [origin];lia).
   unfold lin3ex4_pass.sizeP,lin3ex4_pass.sizeAt. cbv zeta.
   change (turnsLeft (S n) (18+4*q+2)) with (lin3v08_fold.uT n).
   rewrite (lin3w60_step.uS_uT n z Kz),<-pair_turns.
   unfold qe,cpWidth. rewrite D,(Nat.mul_add_distr_r u 2).
   split;[unfold fr;destruct v;discriminate|]. split;[lia|]. split;[clear -E R T W;lia|exact Cap]. }
 do 4 eexists. split;[left;split;[reflexivity|]|exact Sz].
 pose proof (lin3xi9_pass.size_room n z _ _ _ _ Kz Sz) as Lim.
 assert (K:6<=k) by lia. pose proof (lin3w23_marker.last_marker k K P64) as Mk.
 pose proof (lin3v08_fold.pk_low n) as Big.
 assert (Q64:64<=qe) by (destruct Sz as (_ & _ & (L & _) & _);clear -L Big;lia).
 intros rear src Site.
 destruct (pair_hit RT rear src Site) as (h & a & g & R & mid & Run & _ & _ & _ & At & Read).
 destruct (Land _ _ _ _ _ _ _ _ (Read (Fb1R (S n))) mid At) as (dst & Move & Me).
 cbv beta iota zeta delta [cpExit cpSize] in Me. rewrite Er,Ex in Me. fold v qe in Me.
 pose proof (evstep_progress_trans _ _ _ _ Run Move) as Path.
 unfold fr. destruct v.
 - destruct (cpSide RT q b).
   + cbv beta iota zeta in Me. change (1-1) with 0 in Me. rewrite Nat.add_0_r in Me.
     exact (lin3v08_fold.read_gaps n _ (Some false) 3 qe _ rear src dst ltac:(lia) Q64
       ltac:(clear -Lim;lia) ltac:(discriminate) (or_introl eq_refl) (Nat.add_0_r _) Path Me).
   + exact (lin3v08_fold.read_gaps n _ None 3 (qe+1) (qe+lin3e659_bound.wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q) rear src dst ltac:(lia) ltac:(lia)
     ltac:(clear -Lim;lia) (fun _=>Mk) (or_introl eq_refl) ltac:(lia) Path Me).
 - cbv beta iota zeta in Me. rewrite Nat.add_0_r in Me.
   exact (lin3v08_fold.read_gaps n _ (Some true) 3 qe _ rear src dst ltac:(lia) Q64
     ltac:(clear -Lim;lia) ltac:(discriminate) (or_introl eq_refl) (Nat.add_0_r _) Path Me).
Qed.
End Pair.
Theorem regular n0 z b : let n:=S n0 in let k:=level n in let q:=lastTurn k in
 k=z+7 -> (64<=pK k)%Z -> (k mod 4=2 \/ k mod 4=3) ->
 chooseStop k q=cpSelect b k (cpFactor b (measured k q)) -> cpRange k (cpFactor b (measured k q)) -> lin3xs4_stop.StopOK n z (S q).
Proof.
 intros n k q Kz P64 Rt St B. assert (N:2<=n) by (unfold k,level in Kz;lia).
 destruct Rt as [M|M].
 - destruct (lin3i05_law.two_left n M) as (Ev & Two).
   exact (pair_reg n z b Kz St B P64 _ _ (reg_pinch n Ev Two) (le_n _) (lin3ex4_pass.cap_pinch n0 (S z) M N)).
 - destruct (lin3i16_three.three_left n M) as (Ev & One).
   exact (pair_reg n z b Kz St B P64 _ _ (reg_fold n Ev One)
     ltac:(unfold route_even;cbn [rt_w];lia) (lin3ex4_pass.cap_fold n0 (S z) M N)).
Qed.
End lin3yb3_reg.

Module lin3yb3_kid.
Import Individual62 lin3r_rules lin3e20_zone lin3e221_loop lin3e35_kap lin3e83_law lin3e91_chain lin3e699_guard lin3e699_pin lin3e705_end lin3e712_rest
 lin3e787_stop lin3h94_tail lin3xt6_route lin3yb2_site lin3yb3_site.
Local Open Scope nat_scope.
Lemma head_turns n z : level n=z+7 -> let q:=lastTurn (level n) in
 lin3e705_end.turnsLeft (S n) (21+4*q)=lin3w60_step.uS n+1 /\ 2*q+10<=P0K (level n).
Proof.
 intros Ek q. assert (K:7<=level n) by (clear - Ek;lia).
 pose proof (lin3f01_site.last_room n (PeanoNat.Nat.lt_le_incl _ _ K)) as Rm. fold q in Rm.
 assert (E:lin3e705_end.turnsLeft (S n) (22+4*q)=lin3w60_step.uS n) by (unfold lin3w60_step.uS,lin3e705_gate.tailPairs;fold q;f_equal;clear;lia).
 destruct (lin3e705_end.turns_spec (S n) (22+4*q) ltac:(clear - Rm;lia)) as (_ & E1). destruct (lin3e705_end.turns_spec (S n) (21+4*q) ltac:(clear - Rm;lia)) as (_ & E2).
 pose proof (lin3h96_series.count_smallO false n) as Cs.
 rewrite <-E. split;[clear - E1 E2;lia|clear - Rm Cs;lia].
Qed.

(* Use the same size interval for every crossing and short merge. The head in the size
   formula can differ from the actual head in the trail. *)
Section Child.
Variables (n z:nat) (b:bool).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation direct := (cpNoDrop k (cpAmount false q b k)).
Hypothesis Kz : k=z+7.
Hypothesis K4 : k mod 4=0.
Hypothesis P64 : (64<=pK k)%Z.
Hypothesis St : chooseStop k q=cpSelect b k (cpFactor b (measured k q)).
Hypothesis B : cpRange k (cpFactor b (measured k q)).
Definition child_cross (RT:Route false n) rear h a t g R : Prop :=
 forall Fb,rt_land RT Fb h a t g R (cpExit RT q b direct (cpSide RT q b)) (trailRuns (previousGaps k q) rear).
Theorem child : exists hh cb,lin3ya4_rear0.RearStop n hh cb.
Proof.
 assert (K:7<=k) by lia. destruct (lin3f02_site.four_single n K4) as (Ev & One).
 set (RT:=route_kid n K Ev One).
 exists (21+4*q),(4*PK k+9).
 refine (lin3ya4_rear4.rear_exitS n z Kz P64 (child_cross RT) (21+4*q) (4*PK k+9)
   (lin3xs4_kid.sizes_of n lin3y03_num.Four K)
   (le_n _) (lin3xu6_kid.four_turns n z Kz) _ _).
 - intros rear h a t g R Fb Read _.
   specialize (Read Fb).
   change (kidLand n Fb h a t g R (cpExit RT q b direct (cpSide RT q b)) (trailRuns (previousGaps k q) rear)) in Read.
   destruct Read as (e & obj & len & Run & Qe & Eq).
   set (v:=cpNonK1 b direct) in *.
   set (side:=cpSide RT q b) in *.
   exists e,(cpSize RT q b direct side),3,
      (if v then (if side then lin3x04_pass.XE else lin3x04_pass.XV) else lin3x04_pass.XK),obj,len.
   split;[exact Run|]. split;[unfold cpExit in Qe;fold v in Qe;destruct v,side;exact Qe|].
   split;[left;reflexivity|]. split;[|exact Eq].
   destruct (head_turns n z Kz) as (Eu & Qs).
   pose proof (cp_extra RT q b direct) as E.
   assert (D:cpDate false q=3+2*(q+2)) by (unfold cpDate,lin3e227_relay.twoExtra,lin3h05_origin.countO;cbn [lin3e368_origin.origin];lia).
   assert (W:rt_w RT=PK k+4) by reflexivity.
   assert (X:rt_x RT=0) by reflexivity.
   assert (Sd:tailSeedO false (S n)=1) by (change (tailSeed (S n)=1);unfold tailSeed;rewrite Ev,One;reflexivity).
   unfold cpSize,cpWidth. rewrite W,D,Sd,X,Eu,lin3yb3_reg.pair_turns.
   rewrite (Nat.mul_add_distr_r (lin3w60_step.uS n) 1). fold v. clear -E Qs. destruct v,side;lia.
 - intros rear src Site.
   destruct (lin3yb3_reg.pair_hit n z b Kz St B RT rear src Site) as (h & a & g & R & mid & Run & X & N & Pay & At & Read).
   destruct (lin3f02_last.tail_child n (Fb1R (S n)) _ a _ g R mid Ev One X N At) as (dst & Move & End).
   exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run Move)|].
   do 5 eexists. split;[|exact (conj Pay End)]. exact Read.
Qed.
End Child.
End lin3yb3_kid.

Module lin3yb3_line.
(* The line reaches the same slot from its shift. Its reference width
   qeShort already includes the two turns back to the second pair. *)
Import Individual62 lin3r_rules lin3e221_loop lin3e35_kap lin3e83_law lin3e787_stop lin3e227_relay lin3e368_origin lin3h05_origin lin3h92_meter lin3h94_tail
 lin3xt6_route lin3yb2_site lin3yb3_site.
Local Open Scope nat_scope.
Section Line.
Variables (n:nat) (b:bool).
Local Notation k := (level n).
Local Notation q := (lastTurnL k).
Local Notation m := (pairsO true q).
Local Notation j := (cpBase true q).
Local Notation d := (cpDate true q).
Local Notation y := (measuredL k q).
Local Notation direct := (cpNoDrop k (cpAmount true q b k)).
Hypothesis K9 : 9<=k.
Hypothesis Irr : k mod 4=1.
Hypothesis B : cpRange k (cpFactor b y).
Lemma line_spec :
 stopSpec k j d (cpSelect b k (cpAmount true q b k)) /\ cpRange k (cpAmount true q b k).
Proof.
 pose proof (lin3v20_tail4.large_line true n q (lin3xw5_cover.FD n K9)) as Lg.
 assert (U:lin3e308_gate.amount k j d=y).
 { replace j with (17+8*(q+2)) by (unfold cpBase,nextEight,indexO;cbn [origin];lia).
   replace d with (2+2*(q+2)) by (unfold cpDate,twoExtra,countO;cbn [origin];lia).
   exact (meter_formulaL k (q+2)). }
 pose proof (cp_meter true q b k ltac:(lia) Lg) as Amt. rewrite U in Amt. rewrite Amt. split;[|exact B].
 pose proof (lin3e308_test.four_valid k j d Lg) as V.
 destruct (lin3e308_factor.four_amounts k j d ltac:(lia) Lg) as (B1 & C1 & D1 & _).
 pose proof (lin3xw5_cover.YP n K9) as P.
 unfold cpSelect. destruct (Z.leb_spec (2^pK k) (5*cpFactor b y));destruct b;
 cbv beta iota zeta delta [stopSpec cpMode cpMerge lin3e699_pin.fourthFailure];
 rewrite !crossing_amount,?lin3e308_gate.merge_amount by (try (clear -K9;lia);apply V;clear;lia);
 rewrite ?C1,?B1,?D1,U;unfold cpFactor,cpRange in *;lia.
Qed.
Theorem line : lin3xs4_line.LinePass n.
Proof.
 destruct (lin3v20_room.stop_room n Irr ltac:(lia)) as (Ev & One & _ & Room & Fit & _).
 pose proof (lin3xw5_cover.FD n K9) as D.
 assert (U4:4<=cpTurns true n q).
 { unfold cpTurns. replace (m+4) with (S (S (S (S m)))) by lia. exact (lin3x07_four.turns_four n Irr K9). }
 set (RT:=route_even true n Ev One).
 assert (Base:cpWidth RT q=lin3x07_short.qeShort n).
 { destruct (turns_specO true (S n) (S (S m)) ltac:(lia)) as (_ & A).
   destruct (turns_specO true (S n) (m+4) ltac:(lia)) as (_ & C).
   assert (E:turnsLeftO true (S n) (S (S m))=cpTurns true n q+2) by (unfold cpTurns;lia).
   unfold cpWidth,lin3x07_short.qeShort,RT,route_even,tailSeedO,cpDate. cbn [rt_w].
   rewrite Ev,One,E,(Nat.mul_add_distr_r (cpTurns true n q) 2). lia. }
 set (v:=cpNonK1 b direct). set (side:=cpSide RT q b).
 set (fr:=if v then (if side then lin3f27_link.FE else lin3f27_link.FV) else lin3f27_link.F1).
 set (qe:=lin3x07_short.qeShort n+cpExtra RT q b direct).
 exists fr,qe. split;[|pose proof (cp_extra RT q b direct);unfold qe;lia].
 intros Fb R src Start.
 destruct line_spec as (Test & Band).
 assert (En:lin3e221_blocks.enables k j d).
 { unfold cpSelect in Test. destruct (Z.leb (2^pK k) (5*cpAmount true q b k)) in Test;destruct b;
   first [exact (proj1 Test)|exact (proj1 (proj1 Test))]. }
 destruct (lin3v20_arrive.stop_arrival true n Fb q R (cpSelect b k (cpAmount true q b k)) src D Room Fit Test En Start)
   as (A & s & x & mid & Run & C & Bound & After & _).
 assert (Site:cpSite true n q (cpSelect b k (cpAmount true q b k)) Fb R mid).
 { split;[exact A|]. exists s,x. exact (conj C (conj Bound After)). }
 destruct (cp_end true n q b Room ltac:(lia) D Fit U4 RT Fb R mid Band Test Site)
   as (h & a & g & R0 & mid' & Path & _ & _ & _ & At & Read).
 specialize (Read Fb).
 change (metLand true n (wF n) Fb h a (cpAge true q b) g R0 (cpExit RT q b direct side) R) in Read.
 destruct (Read mid' At) as (dst & Move & Hit).
 exists dst,3. split;[exact (progress_trans _ _ _ _ (progress_evstep_trans _ _ _ _ Run Path) Move)|]. split;[left;reflexivity|].
 unfold lin3x03_tape.enteredF. refine (lin3i03_meter.met_weaken _ _ _ _ _ _ _ Hit).
 intros e He. cbv beta iota zeta delta [cpExit cpSize] in He. rewrite Base in He. fold qe v side in He.
 unfold fr. destruct v,side;exact He.
Qed.
End Line.
End lin3yb3_line.

Module lin3yb3_cover.
(* Crossings and short merges use the same size bounds on every route. *)
Import Individual62 lin3r_rules lin3e221_loop lin3e35_kap lin3e83_law lin3e699_guard lin3e699_pin lin3h92_meter lin3yb2_site.
Local Open Scope nat_scope.
Local Notation RearStop := lin3ya4_rear0.RearStop.
Local Notation LinePass := lin3xs4_line.LinePass.
Local Notation xx k := (1021*measured k (lastTurn k))%Z.
Local Notation ww k := (1021*256*1021*measured k (lastTurn k))%Z.
Local Notation xl k := (1021*measuredL k (lastTurnL k))%Z.
Local Notation wl k := (266864896*measuredL k (lastTurnL k))%Z.
Local Opaque lin3e699_guard.lastTurn lin3e699_pin.measured lin3e83_law.pK lastTurnL measuredL.
Lemma band_select b k :
 cpRange k (cpFactor b (measured k (lastTurn k))) ->
 lin3e787_stop.chooseStop k (lastTurn k)=cpSelect b k (cpFactor b (measured k (lastTurn k))).
Proof.
 unfold lin3e787_stop.chooseStop,cpSelect,cpRange. cbv zeta.
 generalize (measured k (lastTurn k)) (2^pK k)%Z. intros y a [H1 H2].
 destruct (Z.leb_spec a (5*cpFactor b y));destruct b;unfold cpFactor in *;
 repeat match goal with |- context [(?x <=? ?y)%Z] => destruct (Z.leb_spec x y);try lia end;
 reflexivity.
Qed.
(* Pinch and fold *)
Section Reg.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Hypothesis Kz : k=z+7.
Hypothesis P64 : (64<=pK k)%Z.
Hypothesis Rt : k mod 4=2 \/ k mod 4=3.
Theorem two_regA : cpRange k (xx k) -> lin3xs4_stop.StopOK n z (S (lastTurn k)).
Proof. intro B. exact (lin3yb3_reg.regular n0 z false Kz P64 Rt (band_select false k B) B). Qed.
Theorem four_regA : cpRange k (ww k) -> lin3xs4_stop.StopOK n z (S (lastTurn k)).
Proof. intro B. exact (lin3yb3_reg.regular n0 z true Kz P64 Rt (band_select true k B) B). Qed.
End Reg.
(* The child *)
Section Kid.
Variables (n z:nat).
Local Notation k := (level n).
Hypothesis Kz : k=z+7.
Hypothesis K4 : k mod 4=0.
Hypothesis P64 : (64<=pK k)%Z.
Theorem two_kidA : cpRange k (xx k) -> exists hh cb,RearStop n hh cb.
Proof. intro B. exact (lin3yb3_kid.child n z false Kz K4 P64 (band_select false k B) B). Qed.
Theorem four_kidA : cpRange k (ww k) -> exists hh cb,RearStop n hh cb.
Proof. intro B. exact (lin3yb3_kid.child n z true Kz K4 P64 (band_select true k B) B). Qed.
End Kid.
(* The line *)
Section Line.
Variable N : nat.
Local Notation k := (level N).
Hypothesis K9 : 9<=k.
Hypothesis K41 : k mod 4=1.
Theorem two_lineA : cpRange k (xl k) -> LinePass N.
Proof. intro B. exact (lin3yb3_line.line N false K9 K41 B). Qed.
Theorem four_lineA : cpRange k (wl k) -> LinePass N.
Proof. intro B. exact (lin3yb3_line.line N true K9 K41 B). Qed.
End Line.
End lin3yb3_cover.

Module lin3ya5_stops.
(* The ordinary, child and line routes use the same six price intervals. *)
(* Read the same six price intervals at either origin. At each even
   pair a single cut separates full merges from all shorter endings. *)
Import Individual62 lin3r_rules lin3e221_loop lin3e35_kap lin3xw5_cover.
Local Open Scope nat_scope.
Local Notation pK := lin3e83_law.pK.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation measured := lin3e699_pin.measured.
Local Notation chooseStop := lin3e787_stop.chooseStop.
Local Notation cpRange := lin3yb2_site.cpRange.
Local Opaque lin3e699_guard.lastTurn lin3e699_pin.measured lin3e83_law.pK lin3h92_meter.lastTurnL lin3h92_meter.measuredL.
Lemma price_cases k y (G:Prop) :
 let a:=(2^pK k)%Z in let x:=(1021*y)%Z in let w:=(1021*256*1021*y)%Z in
 (a<=160*w)%Z ->
 ((a<=5*y)%Z -> G) ->
 (cpRange k x -> G) ->
 ((75*x<11*a)%Z -> (a<=160*x)%Z -> G) ->
 ((160*1021*y<a)%Z -> (a<=5*256*1021*y)%Z -> G) ->
 (cpRange k w -> G) ->
 ((75*w<11*a)%Z -> (a<=160*w)%Z -> G) -> G.
Proof.
 intros a x w Top C1 H2 M2 C3 H4 M4.
 destruct (Z_lt_le_dec (5*y) a) as [E1|E1];[|exact (C1 E1)].
 destruct (Z_lt_le_dec (75*x) (11*a)) as [B2|B2].
 2:{ apply H2. split;[unfold x;lia|exact B2]. }
 destruct (Z_lt_le_dec (160*1021*y) a) as [E2|E2];[|apply (M2 B2);unfold x;lia].
 destruct (Z_lt_le_dec (5*256*1021*y) a) as [E3|E3];[|exact (C3 E2 E3)].
 destruct (Z_lt_le_dec (75*w) (11*a)) as [B4|B4];[exact (M4 B4 Top)|].
 apply H4. split;[unfold w;lia|exact B4].
Qed.
Lemma regular_cases k (G:Prop) : 6<=k ->
 let q:=lastTurn k in let x:=(1021*measured k q)%Z in
 let w:=(1021*256*1021*measured k q)%Z in
 (chooseStop k q=lin3e787_stop.CrossOne -> G) ->
 (cpRange k x -> G) ->
 (lin3v04_band.fullBand k q -> G) ->
 (chooseStop k q=lin3e787_stop.CrossThree -> G) ->
 (cpRange k w -> G) ->
 (lin3xs8_band.fullFour k q -> G) -> G.
Proof.
 intros K q x w C1 H2 M2 C3 H4 F.
 destruct (lin3e699_bound.turn_spec k K) as (_ & Top & _).
 unfold lin3e699_guard.turnsOK in Top. apply Z.ltb_ge in Top.
 rewrite lin3w02_s16gen.charge_measured in Top. fold q in Top.
 apply (price_cases k (measured k q));[clear -Top;lia| |exact H2| | |exact H4|].
 - intro A. apply C1. unfold lin3e787_stop.chooseStop. cbv zeta.
   rewrite (proj2 (Z.leb_le _ _) A). reflexivity.
 - intros L U. exact (M2 (conj L U)).
 - intros L U. apply C3. unfold lin3e787_stop.chooseStop. cbv zeta.
   repeat match goal with |- context [(?x <=? ?y)%Z] => destruct (Z.leb_spec x y);try lia end. reflexivity.
 - intros L U. exact (F (conj L U)).
Qed.
Theorem reg_stop n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 0<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 -> lin3xv1_cover.StopAt n z.
Proof.
 intros n k Kz Z1 P64 Rt. apply (regular_cases k _ ltac:(clear - Kz;lia)).
 - intro T. left. exact (lin3xu5_stop.one_whole_stop n0 z Kz Z1 P64 Rt T).
 - intro T. left. exact (lin3yb3_cover.two_regA n0 z Kz P64 Rt T).
 - intro F. left. apply lin3xv1_cover.stops_ok.
   exact (lin3xs4_stop.stop_one n0 (S z) (eq_trans Kz (Nat.add_succ_r z 6)) P64 Rt (or_intror (or_intror F))).
 - intro T. left. exact (lin3xv1_cover.three_all n0 z Kz Z1 P64 Rt T).
 - intro T. left. exact (lin3yb3_cover.four_regA n0 z Kz P64 Rt T).
 - exact (lin3xv1_cover.full_all n0 z Kz Z1 P64 Rt).
Qed.
(* The child *)
Theorem rear_stop n z : let k:=level n in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> exists hh cb,lin3ya4_rear0.RearStop n hh cb.
Proof.
 intros k Kz K4 P64. apply (regular_cases k _ ltac:(clear - Kz;lia)).
 - intro T. do 2 eexists. exact (lin3ya4_rear4.rear_one n z Kz K4 P64 T).
 - exact (lin3yb3_cover.two_kidA n z Kz K4 P64).
 - intro F. do 2 eexists. apply (lin3ya4_rear4.rear_merge n z Kz K4 P64).
   split;[exact F|]. change (level n) with k. unfold lin3v04_band.fullBand in F.
   cbv zeta in F. pose proof (lin3xv1_cover.pow_pos k). lia.
 - intro T. destruct (Z_lt_le_dec (15*256*1021*measured k (lastTurn k)) (4*2^pK k)) as [H|H].
   + do 2 eexists. exact (lin3ya4_rear4.rear_strip n z Kz K4 P64 (conj T H)).
   + do 2 eexists. exact (lin3ya4_rear4.rear_three n z Kz K4 P64 (conj T (or_intror H))).
 - exact (lin3yb3_cover.four_kidA n z Kz K4 P64).
 - intro T. do 2 eexists. exact (lin3ya4_rear4.rear_full n z Kz K4 P64 T).
Qed.
(* The line *)
Section Line.
Variable N : nat.
Local Notation k := (level N).
Hypothesis K9 : 9<=k.
Hypothesis K41 : k mod 4=1.
Theorem line_stop : LineGood N.
Proof.
 pose proof (proj1 (lin3xw5_facts.turn_lineL k (K8 N K9))) as Top.
 apply (price_cases k (lin3h92_meter.measuredL k (lin3h92_meter.lastTurnL k)) _ Top).
 - intro A. left. exact (one_pass N K9 K41 A).
 - intro B. left. exact (lin3yb3_cover.two_lineA N K9 K41 B).
 - intros L U. left. exact (full_two_pass N K9 K41 L U).
 - intros L U. left. exact (three_pass N K9 K41 L U).
 - intro B. left. exact (lin3yb3_cover.four_lineA N K9 K41 B).
 - exact (full_late N K9 K41).
Qed.
End Line.
End lin3ya5_stops.
