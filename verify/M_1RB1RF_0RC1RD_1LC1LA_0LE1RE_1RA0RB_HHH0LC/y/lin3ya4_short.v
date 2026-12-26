(* lin3ya4_short, by hand (stage lin3ya4): THE ROOT BEHIND THE SHORTER CHILD (lin3xu3: date C = 1 mod 4, contact band 352 X < 15 A <= 472 X) AS A PART OF THE PRODUCT, over the base lin3ya0.
   stop : MissK, the stop over the rear this root leaves (missRear).  miss_of : ANY stop with a trail exit and a law over any rear is one (CrossTwo and CrossFour lean, the four old ones).
   root : bottomLaw (lin3xu3_back.child_bottom), read into front F1.   row two : TwoKid, any kind (lin3xu3 had only the paid one).   rows : KidRows, any (lin3xu3 had only cut rows and ties).
   miss_step : the child step over a rows list ws (lin3xe4_child.child_stepM asked every row of the rear to be ordinary).
   No level, no step bound. *)
From BusyCoq Require BB62 Individual62 TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require lin3xe4_site lin3xe4_law lin3xe4_stop lin3xe4_child lin3xs6_z_xe4_stop lin3xs6_z_xe4_child lin3xs6_z_xe4_head lin3xs6_z_w37_chain lin3xs6_z_v23_chain lin3xs6_z_x32_frame lin3xs4_stop lin3xs6_z_x04_exits lin3xu6_kid lin3w37_stop
 lin3exk_law lin3exk_root lin3xu3_back lin3ya8_z_xu3_back lin3ya8_z_xu3_kid lin3xt3_two lin3ya8_z_xt3_two lin3ya8_z_xs4_kid lin3xs4_kid lin3ya4_prop lin3xv2_kid lin3v23_size lin3v19_floor lin3v22_cap lin3z07_cap lin3w56_size lin3v23_low lin3i14_f49_tail lin3i30_ice lin3e769_width
 lin3v19_hbot lin3i30_top lin3xs6_z_i30_top lin3v17_cstep lin3i14_e756_wide lin3i14_e785_join lin3f02_site lin3e668_law lin3e671_law lin3e714_train lin3e659_bound lin3f16_older lin3e38_lvl lin3f27_link lin3f27_fold lin3e786_switch lin3e786_test lin3e785_join lin3e756_wide lin3e83_law lin3e787_stop lin3f01_site lin3e705_end lin3e437_six lin3e554_source lin3e653_start lin3e584_row lin3f49_tail lin3i22_rear lin3v05_end lin3e690_price lin3e112_cls lin3f81_top lin3f79_base lin3xe3_root lin3w23_marker lin3x05_child.
From L3 Require Import lin3e221_loop lin3e223_place lin3e20_zone lin3e35_kap lin3e699_guard lin3y03_num.
From L3 Require lin3ya0_width.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation pK := lin3e83_law.pK.
Local Notation F1 := lin3f27_link.F1.
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation limit := lin3e714_train.limit.
Local Notation shortB k := (lin3exk_root.shortBottom k).
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Notation none := lin3ya4_prop.none.
Local Notation TwoKid := lin3ya4_prop.TwoKid.
Local Notation KidRows := lin3ya8_z_xs4_kid.KidRows.
Local Notation lineStep := lin3ya8_z_xs4_kid.lineStep.
Local Opaque lin3e223_place.upperP rootDate lastTurn PK.
Definition MissK n hh cb : Prop := lin3xs4_kid.sizes n hh cb /\ exists mode,lin3xe4_law.siteLawM n mode /\ lin3xs6_z_xe4_stop.childStopM n mode hh cb.
(* any stop with an exit of the trail and a law over any rear *)
Theorem miss_of n mode hh cb : let k:=level n in let q:=lastTurn k in 7<=k -> k mod 4=0 -> (64<=pK k)%Z -> rootDate k mod 2=1 -> lin3xe4_stop.early k -> lin3xs4_kid.sizes n hh cb -> cb<=4*PK k+9 -> 4<=lin3e705_end.turnsLeft (S n) hh ->
 lin3xs6_z_x04_exits.trailExit n mode hh cb -> (forall rear c0,lin3xs4_stop.siteR n rear c0 -> exists dst,c0 -[tm]->* dst /\ lin3f01_site.tailSite n q rear mode dst) -> MissK n hh cb.
Proof.
 intros k q K K4 Pk Od Ea Sz Cb U4 Ex Law. split;[exact Sz|]. exists mode. split.
 - intros B c Site. exact (lin3xu6_kid.kid_site n mode _ c K K4 (Law _) Site).
 - exact (lin3xs6_z_xe4_stop.stop_of_exitM n mode hh cb K Cb (lin3w23_marker.last_marker k K Pk) Od Ea (lin3xv2_kid.occ_gap_always k K Pk Od) Ex U4).
Qed.
(* HEAD: stop x bottom x any row two *)
Definition missTail (BU:list lin3b2_rle.run->list lin3b2_rle.run) n mode : list lin3b2_rle.run->nat->nat->nat->N->list lin3b2_rle.run->Prop :=
 fun U h a t g R => lin3f01_site.tailData n (lastTurn (level n)) (lin3xe4_site.missRear (level n) (BU U)) mode h a t g R.
Theorem head_missX (BU:list lin3b2_rle.run->list lin3b2_rle.run) n z mode hh cb rb mg3 fr3 : let k:=level n in let C:=rootDate k in let P:=upperP k in
 k=z+7 -> 33<=cb<=4*PK k+9 -> lin3xs6_z_xe4_stop.childStopM n mode hh cb -> rb<=6*P+18 -> lin3xs6_z_xe4_head.bottomLaw BU k rb -> 12<=C -> C+4<=lastTurn k ->
 lin3ya8_z_xt3_two.TwoRead n F1 mg3 fr3 -> lin3xs6_z_w37_chain.childHeadX none none n (missTail BU n mode) hh (6*P+18) cb mg3 fr3.
Proof.
 intros k C P Kz C0 Pass Rb Bot L12 Cq3 (R3 & Two). assert (K7:7<=k) by lia.
 unfold lin3xs6_z_w37_chain.childHeadX. cbv zeta. fold k. set (q:=lastTurn k). fold C P. intros U h a t g R Fb Td Pay.
 destruct (Pass (BU U) h a t g R Fb Td Pay) as (Eh & e & y & obj & len & Run & Rw & Low & Up & I). subst h.
 fold k q C P in Run,Rw,Low,Up,I. set (uu:=lin3e705_end.turnsLeft (S n) hh) in *.
 pose proof (lin3v19_hbot.turns_small n hh) as U1. fold k uu in U1. pose proof (lin3f16_older.last_small k) as Ls. fold q in Ls. fold q in Cq3.
 assert (Tq:S (q-S C)<=P0K k+1) by lia.
 pose proof (proj1 (lin3e38_lvl.regPL k 1 ltac:(lia))) as F976. change (976<=P) in F976.
 Local Transparent lin3e223_place.upperP PK.
 assert (EP:P=4*PK k+8) by (unfold P,upperP,Pnx;lia). assert (EK:PK k=2*P0K k+2) by (unfold PK;lia).
 Local Opaque lin3e223_place.upperP PK.
 assert (E4:4*(P+3)<=S (q-S C)*(P+3)) by (apply Nat.mul_le_mono_r;lia).
 assert (Y4:Pnx P+36<=y) by (clear -Low E4 EP F976 C0;unfold Pnx;lia).
 assert (Yhi:y+8*P+40<=limit P).
 { unfold limit. rewrite Nat.pow_2_r. pose proof (Nat.mul_le_mono_r _ _ (PK k+3) U1) as M1. pose proof (Nat.mul_le_mono_r _ _ (P+3) Tq) as M2. clear -Up M1 M2 EP EK C0. nia. }
 destruct (Bot U y e Y4 Yhi Rw) as (o2 & l2 & e2 & y2 & Path & Mg21 & Wy & I2). fold C P in Mg21,Wy,I2.
 assert (ES:S (q-C)*(P+3)=S (q-S C)*(P+3)+(P+3)) by (replace (S (q-C)) with (S (S (q-S C))) by lia;ring).
 destruct (Two U y2 e2 ltac:(fold k P;clear -Low E4 Wy Yhi C0 Rb;lia) Mg21) as (o3 & l3 & e3 & y3 & Run3 & M3 & W3 & D3).
 fold k C in D3. unfold lin3xt3_two.twoGrow in W3. cbv zeta in W3. fold k in W3. fold C P in W3.
 exists e3,y3,(fun zz:side=>obj (o2 (o3 zz))),(len+(l2+l3)).
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Path Run3))|]. split;[exact R3|]. split;[exact M3|].
 assert (Y3:y2<=limit P+P+2) by (clear -Wy Yhi Rb;lia).
 split.
 { unfold lin3xs6_z_v23_chain.low10R,lin3v19_hbot.baseH,none. cbv zeta. fold k q C P uu. split;[apply Nat.max_lub;[clear;lia|clear -Low Wy ES W3;lia]|clear -Y3 W3;lia]. }
 split;[unfold lin3v19_hbot.baseH;cbv zeta;fold k q C P uu;clear -Up Wy ES W3 Rb;lia|]. rewrite I,I2,D3. reflexivity.
Qed.
(* THE CHILD STEP over a rear BU U and any rows list *)
Theorem miss_step (BU:list lin3b2_rle.run->list lin3b2_rle.run) la lb n0 z mode hh rc cb mg3 fr3 fo ws yhi (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 k=z+7 -> k mod 4=0 -> 1<=z -> cb<=4*PK k+9 -> rc<=6*P+18 -> 8*q+36<=2*hh<=8*q+42 ->
 lin3e785_join.entryPrices k z lin3e756_wide.Inner -> lin3e786_test.secondOK k=true -> rootDate k mod 2=1 -> lin3xe4_child.rootLaw BU n -> lin3xe4_law.siteLawM n mode ->
 lin3xs6_z_w37_chain.childHeadX la lb n (missTail BU n mode) hh rc cb mg3 fr3 -> lin3xs6_z_w37_chain.childRowsW la lb n z hh cb mg3 fr3 fo yhi ws ->
 c0 -[tm]->+ src -> nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\ lin3xs6_z_v23_chain.childOutR la lb n z hh rc cb (lin3v19_floor.resOf n) dst /\ lin3v23_low.handOKR la lb n z hh rc cb.
Proof.
 intros n k q P Ek K4 Z1 C0 Rc Hh EP S2 RO RC Law Head Rows Start Nx. assert (K7:7<=k) by lia.
 destruct (lin3f02_site.four_single n K4) as (Ev & _). pose proof (proj1 Rows) as E.
 destruct (lin3v23_size.child_floor_stepR la lb n z hh rc cb Ek Ev ltac:(fold k q;lia)) as (Band & Lo).
 pose proof (lin3xs6_z_w37_chain.rows_yhiW la lb n z hh cb mg3 fr3 fo yhi ws Rows) as Rows2.
 pose proof (lin3z07_cap.limit_room n z Ek E) as Lim. set (res:=lin3v19_floor.resOf n) in *.
 assert (Fin:exists dst,src -[tm]->+ dst /\ lin3xs6_z_v23_chain.childOutR la lb n z hh rc cb res dst).
 { destruct Nx as [(b & v & T & I & Bv & _ & W)|(u & gd & _ & W)].
   - assert (Zo:lin3e769_width.outputRoute z false=lin3e756_wide.Inner) by (unfold lin3e769_width.outputRoute;destruct z as [|z'];[lia|reflexivity]). rewrite Zo in W.
     destruct (lin3xe4_child.entry_to_miss BU n b v _ _ z lin3e756_wide.Inner src W EP S2 RO RC) as (c & R & U & edge & _ & Data & _ & Site & Reach).
     destruct (Law (BU U) edge Site) as (dst0 & Run & End). fold k q in End.
     destruct (lin3f49_tail.short_v k b v _ z lin3e756_wide.Inner R U ltac:(discriminate) Data) as (_ & Stb & Seen).
     destruct (lin3xs6_z_w37_chain.child_endX la lb n (missTail BU n mode) hh rc cb mg3 fr3 fo ws b v _ z _ res R U dst0 K7 K4 Head Rows2 Lim Stb
       (lin3i30_top.seen_free _ _ _ _ Seen) (progress_trans _ _ _ _ Start (progress_trans _ _ _ _ Reach Run)) End
       (fun kd hd y len H=>Lo b v _ kd hd y len (or_introl Bv) H)) as (dst & Run2 & _ & Fin).
     exists dst. split;[exact (progress_trans _ _ _ _ Reach (progress_trans _ _ _ _ Run Run2))|].
     refine (lin3xs6_z_i30_top.end_state_mono _ _ _ _ _ _ Fin). intros kd hd y len (H1 & H2). eexists b,v,_. exact (conj (or_introl Bv) (conj H1 H2)).
   - assert (EP':lin3i14_e785_join.entryPrices k z lin3e756_wide.Inner) by exact EP.
     destruct (lin3xe4_child.entry_to_miss_ice BU n true u _ _ z lin3e756_wide.Inner src W EP' S2 RO RC) as (c & R & U & edge & _ & Data & _ & Site & Reach).
     assert (Af:lin3e690_price.affordable k z true u) by (destruct W as (_ & Bd');cbn [lin3i14_e756_wide.band] in Bd';exact (proj1 (proj2 (proj2 Bd')))).
     destruct (Law (BU U) edge Site) as (dst0 & Run & End). fold k q in End.
     destruct (lin3i14_f49_tail.short_v k true u _ z lin3e756_wide.Inner R U ltac:(discriminate) Data) as (_ & Stb & (w & w' & EU & ER & _ & Ex)).
     pose proof (lin3i30_ice.ice_stable_orig u _ k z R (lin3i30_ice.ice_positive _ _ _ _ _ _ W) Ek Stb) as St0.
     assert (WI:lin3v17_cstep.WkI n z true (S u)) by (right;split;[reflexivity|exists u;split;[reflexivity|exact Af]]).
     destruct (lin3xs6_z_w37_chain.child_endX la lb n (missTail BU n mode) hh rc cb mg3 fr3 fo ws true (S u) _ z _ res R U dst0 K7 K4 Head Rows2 Lim St0
       (ex_intro _ w (ex_intro _ w' (conj EU (conj ER Ex)))) (progress_trans _ _ _ _ Start (progress_trans _ _ _ _ Reach Run)) End
       (fun kd hd y len H=>Lo true (S u) _ kd hd y len WI H)) as (dst & Run2 & _ & Fin).
     exists dst. split;[exact (progress_trans _ _ _ _ Reach (progress_trans _ _ _ _ Run Run2))|].
     refine (lin3xs6_z_i30_top.end_state_mono _ _ _ _ _ _ Fin). intros kd hd y len (H1 & H2). eexists true,(S u),_. exact (conj WI (conj H1 H2)). }
 destruct Fin as (dst & Run & Out). exists dst. split;[exact Run|]. split;[exact Out|]. split;[exact Band|]. split.
 - exact (lin3w56_size.hand_factsR6 la lb n z hh rc cb Ek Ev E Hh C0 Rc).
 - intros kd hd y len H. exact (lin3w56_size.hand_winR6 la lb n z hh rc cb kd hd y len Ek Ev E Hh C0 Rc H).
Qed.
(* THE PRODUCT with this root *)
Theorem short_product n0 z hh cb mg fr3 (src:Q*tape) : let n:=S n0 in let k:=level n in let C:=rootDate k in
 k=z+7 -> k mod 4=0 -> 1<=z -> 12<=C -> C+4<=lastTurn k -> C mod 4=1 -> lin3exk_law.shorted k -> MissK n hh cb -> TwoKid n mg fr3 -> KidRows n z none none mg fr3 ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> lineStep n z src.
Proof.
 intros n k C Kz K4 Z1 C12 Cq M Sh (Sz & mode & Law & Stop) Two (EP & S2 & Rows) Start Nx. assert (K:7<=k) by (clear -Kz;lia).
 assert (O:C mod 2=1) by (pose proof (Nat.div_mod C 4 ltac:(lia));symmetry;apply (Nat.mod_unique _ 2 (2*(C/4)));lia).
 destruct (Rows hh cb Sz) as (fo & ws & yhi & Rw).
 pose proof (head_missX (shortB k) n z mode hh cb _ mg fr3 Kz (proj1 Sz) Stop (le_n _) (lin3ya8_z_xu3_back.child_bottom k K M Sh) C12 Cq (Two F1)) as Head.
 destruct (miss_step (shortB k) _ _ n0 z mode hh _ cb _ _ fo ws yhi src Kz K4 Z1 (proj2 (proj1 Sz)) (le_n _) (proj2 Sz) EP S2 O
  (fun U c A=>lin3exk_root.root_short n U c K O Sh A) Law Head Rw Start Nx) as (d & R & Ou & Hd).
 exists d. split;[exact R|]. unfold lin3xs6_z_x32_frame.lineEntry. do 5 eexists. split;[exact Ou|exact Hd].
Qed.
End WidthS.
