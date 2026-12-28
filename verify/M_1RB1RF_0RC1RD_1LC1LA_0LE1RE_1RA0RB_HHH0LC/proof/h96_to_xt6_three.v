(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle e121_to_e202_path e131_to_f79_base e134_to_i06_rear e137_to_e293_walk e17_to_e54_endl e206_to_e618_low
 e20_to_xh4_ser e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e227_to_e373_lift e270_to_e615_leaf e37_to_e127_toti e445_to_i49_final
 e450_to_xw2_fold e478_to_f03_fits e494_to_h10_route e702_to_xu6_ser e708_to_v21_tight e83_to_e105_model e89_to_e493_accept e89_to_e701_range f01_to_f03_head
 xm9_to_xs8_wroute.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3h96_even.
(* The series of a stop at the plain origin. Date q has its pile at index 20+8*(q+2) with 3+2*(q+2) tokens; the stop adds c pairs of blocks and e tokens.
   Everything is asked of one number, z = Yq k i (2+t): 2^p<=960*z for the full token, 1280*z<1021*2^p for the floor. *)
Import Individual62 lin3e221_loop lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e35_kap
 lin3e92_crossz lin3e224_class lin3e221_blocks lin3e221_full lin3e699_pin lin3e700_space lin3e478_moves lin3e705_end lin3e787_stop lin3f01_enter lin3f01_site
 lin3f11_walk lin3h94_tail lin3h96_stop.
Local Opaque trailIndex measured.
Lemma even_facts n q c e t i :
 let k:=level n in let m:=S n in let h:=18+4*q+c in let a:=trailIndex k h in
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false -> c<=4 -> e<=c -> t=3+2*(q+2)+e -> i+2=20+8*(q+2)+2*c -> (1280*Yq k i (2+t)<1021*2^pK k)%Z ->
 4<=a /\ firstIndex false h=i0K k+a /\ 2*h+4<=cntA m false /\ i0K k+(a-2)=i /\ expOK i (2+t) /\ (capK k<=tokJ k i (t+1))%Z /\ 2*t<=firstIndex false h+2.
Proof.
 intros k m h a Room Count C4 Ec Et Ei Up. destruct (turn_facts n q Room) as (K & J & E & I0 & _). fold k in K,J,E,I0.
 destruct (index_facts k (18+4*q) c I0) as (_ & A4 & X & Ij & _). fold h a in A4,X,Ij. rewrite J in E,Ij.
 unfold largeExp in E. assert (Ex:expOK i (2+t)) by (unfold expOK;lia).
 split;[exact A4|]. split;[exact X|]. split;[unfold h;lia|]. split;[lia|]. split;[exact Ex|]. split;[|unfold h,firstIndex,origin;lia].
 apply (cross_Y k K i (t+1));[lia|unfold expZ,expOK in *;lia|].
 pose proof (Yq_j1 k K i (t+1) ltac:(lia) ltac:(unfold expZ,expOK in *;lia)) as B. replace (S (t+1)) with (2+t) in B by lia. lia.
Qed.
Theorem stop_even n q c e t i g :
 let k:=level n in let m:=S n in let h:=18+4*q+c in let a:=trailIndex k h in let u:=turnsLeft m h in
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false -> c<=4 -> e<=c -> t=3+2*(q+2)+e -> i+2=20+8*(q+2)+2*c ->
 (2^pK k<=960*Yq k i (2+t))%Z -> (1280*Yq k i (2+t)<1021*2^pK k)%Z -> (L6K k<=g)%N ->
 seriesW k g t (tailSeed m+1) u (trlO k (i0K k+(a-2)) t g [] (plan k (tailOffset m) (u-1))) /\
 1<=u /\ 2*t+2*u<=cntA m false+2 /\ 4<=a /\ firstIndex false h=i0K k+a /\ 2*h+4<=cntA m false.
Proof.
 intros k m h a u Room Count C4 Ec Et Ei Lo Up Pay. destruct (even_facts n q c e t i Room Count C4 Ec Et Ei Up) as (A4 & X & N & Ea & Ex & C & T2).
 fold k m h a in A4,X,N,Ea,C,T2. rewrite <-Ea in Lo,Ex,C.
 destruct (stop_series false n h t g A4 X N ltac:(lia) Ex ltac:(fold k;change (trailIndexO k false h) with a;lia) ltac:(fold k;change (trailIndexO k false h) with a;lia) C Pay)
  as (S1 & S2 & S3).
 exact (conj S1 (conj S2 (conj (S3 T2) (conj A4 (conj X N))))).
Qed.
(* The trail of CrossThree starts at index j+2 with amount 1021*y. *)
Lemma three_price n q :
 let k:=level n in let y:=measured k q in
 partialSpace n q -> chooseStop k q=CrossThree ->
 (Yq k (20+8*(q+2)+2) (2+S (3+2*(q+2)))=1021*y /\ 160*1021*y<2^pK k<=5*256*1021*y)%Z.
Proof.
 intros k y Room Stop. split.
 - destruct (turn_facts n q Room) as (K & J & E & _). rewrite J in E. fold k in E,K.
   pose proof (proj1 (lin3e308_factor.four_amounts _ _ _ K E)) as Amount.
   rewrite (lin3e699_guard.meter_formula k (q+2)) in Amount. exact Amount.
 - unfold chooseStop in Stop. cbv zeta in Stop. fold y in Stop.
   repeat match goal with H:context [(?x <=? ?y)%Z] |- _ => destruct (Z.leb_spec x y);try discriminate end. lia.
Qed.
(* a stop with room for the token but without pay for the merge *)
Lemma unpaid k i t : 3<=k -> enables k i t -> valOKh k i (2+t) -> ~mergeOK k i t -> (0<2^pK k<=160*Yq k i (2+t) /\ 5*Yq k i (2+t)<2^pK k)%Z.
Proof.
 intros K (_ & En) V No. pose proof (stop_price k i t K V No) as (P & Q). pose proof (valOKh_exp k K _ _ V) as Ex.
 split;[split;[exact P|exact Q]|]. apply (cross_Y k K i (2+t)) in En;[exact En|lia|exact Ex].
Qed.
Lemma tail_index n q : partialSpace n q -> trailIndex (level n) (18+4*q+4)=lin3e705_gate.tailBase (level n) q.
Proof. intro Room. destruct (turn_facts n q Room) as (_ & _ & _ & I0 & _). destruct (index_facts _ _ 4 I0) as (_ & _ & _ & _ & ->). unfold lin3e705_gate.tailBase. lia. Qed.
End lin3h96_even.

Module lin3v16_three.
Import lin3e221_loop lin3r_rules lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e368_origin lin3e36_res lin3e35_kap lin3f01_enter lin3e478_moves lin3f11_walk
 lin3e705_end lin3f01_guard lin3e787_stop lin3e700_space.
Local Opaque trailIndex.
Theorem three_series n q g :
 let k:=level n in let m:=S n in let t:=S (3+2*(q+2)) in
 let h:=18+4*q+2 in let a:=trailIndex k h in let u:=turnsLeft m h in
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 lin3e787_stop.chooseStop k q=lin3e787_stop.CrossThree -> lin3f01_guard.tailArith k q lin3e787_stop.CrossThree ->
 (L6K k<=g)%N ->
 seriesW k g t (tailSeed m+1) u (trlO k (i0K k+(a-2)) t g [] (plan k (tailOffset m) (u-1))) /\
 1<=u /\ 2*t+2*u<=cntA m false+2 /\ 4<=a /\ firstIndex false h=i0K k+a /\ 2*h+4<=cntA m false.
Proof.
 intros k m t h a u Room Count Stop Ar Pay.
 destruct (lin3h96_even.three_price n q Room Stop) as (V & Ch). fold k t in V. fold k in Ch.
 cbv beta iota zeta delta [tailArith] in Ar.
 refine (lin3h96_even.stop_even n q 2 1 t (20+8*(q+2)+2) g Room Count ltac:(lia) ltac:(lia)
   ltac:(unfold t;lia) ltac:(lia) _ _ Pay);fold k;lia.
Qed.
End lin3v16_three.

Module lin3v16_threes.
Import lin3e221_loop lin3r_rules lin3e134_tok lin3e223_token lin3e224_rear lin3e368_origin lin3e35_kap lin3e699_guard lin3e223_place lin3f01_site
 lin3e787_stop lin3e700_space lin3e51_wakef lin3e220_choice lin3e93_sweep.
Theorem three_price_at n q s mm :
 let k:=level n in
 partialSpace n q -> lin3e223_cycle.gates k (20+8*q+8) (S (S (3+2*q))) -> stopSpec k (20+8*(q+2)) (3+2*(q+2)) CrossThree -> chooseStop k q=CrossThree ->
 carryData k (20+8*q+8) (S (S (3+2*q))) s mm ->
 let j:=firstIndex false (18+4*q) in let d:=3+2*(q+2) in let p:=2*PK k+3 in
 let g:=N.of_nat (countM k (j+2) (2+S d)+3) in
 let cr:=N.of_nat (residueM k (j+2) (2+S d) (lowerGap k j d (bigToken s mm))) in
 lin3e105_skel.rN g=3 /\ (Z.of_N g<=64*p4 (upperP k))%Z /\
 bchk p cr=true /\ (p4 (upperP k)<=Z.of_N (cr-bneed p)<=64*p4 (upperP k))%Z /\
 lin3e105_skel.rN (cr-bneed p)=3.
Proof.
 intros k Room G Test Stop CD.
 assert (K:3<=k) by (unfold k,level;lia).
 destruct (turn_facts n _ Room) as (_ & J & E & _). fold k in J,E.
 rewrite <-J in Test. destruct Test as (One & Pay & _).
 exact (lin3v08_bill.full_price _ _ _ _ _ _ _ K G CD One (proj1 Pay)).
Qed.
Theorem three_price n q s mm :
 let k:=level n in
 6<=k -> lastTurn k=q -> chooseStop k q=CrossThree ->
 carryData k (20+8*q+8) (S (S (3+2*q))) s mm ->
 let j:=firstIndex false (18+4*q) in let d:=3+2*(q+2) in let p:=2*PK k+3 in
 let g:=N.of_nat (countM k (j+2) (2+S d)+3) in
 let cr:=N.of_nat (residueM k (j+2) (2+S d) (lowerGap k j d (bigToken s mm))) in
 lin3e105_skel.rN g=3 /\ (Z.of_N g<=64*p4 (upperP k))%Z /\
 bchk p cr=true /\ (p4 (upperP k)<=Z.of_N (cr-bneed p)<=64*p4 (upperP k))%Z /\
 lin3e105_skel.rN (cr-bneed p)=3.
Proof.
 intros k K7 Last Stop CD. pose proof (room_to_cross n K7) as Room. pose proof (stop_exact k _ K7 Last) as Test. rewrite Stop in Test. fold k in Room. rewrite Last in Room.
 exact (three_price_at n q s mm Room (lin3f16_gates.previous_gates k q K7 Last (proj1 Room)) Test Stop CD).
Qed.
Import lin3xt6_route lin3xs8_wroute.
End lin3v16_threes.

Module lin3v21_stop.
(* The series behind a stop, when only the exact room of the closing gap is known: full, or with one object in its last word. *)
(* the lean side: the first count does not fit below the trail and its token has a tag *)
Import Individual62 lin3e221_loop lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e92_crossz
 lin3f01_tight lin3f11_walk lin3f11_trail lin3h94_tail lin3h94_fold lin3v09_head lin3v21_tight lin3h96_stop.
Theorem stop_lean o n h t g :
 let ka:=level n in let m:=S n in let a:=trailIndexO ka o h in let u:=turnsLeftO o m h in let i:=i0K ka+(a-2) in
 4<=a -> firstIndex o h=i0K ka+a -> 2*h+4<=cntA m o -> expOK i (2+t) ->
 (2^pK ka<=1280*Yq ka i (2+t))%Z -> headFitsO o n h t \/ exactRoom ka i t g -> (capK ka<=tokJ ka i (t+1))%Z -> (L6K ka<=g)%N ->
 t<firstCount ka (tailOffsetO o m) (tailSeedO o m) (u-1)+2 -> firstTag ka (tailOffsetO o m) (tailSeedO o m) (u-1)<>None ->
 seriesT ka (Z.to_N (Z.of_N g-4*((tokJ ka (i+2) (t+2)-14)/3)-12)) t (tailSeedO o m+1) u (trlO ka i t g [] (finalPlanO o n h)) /\ (14<tokJ ka (i+2) (t+2))%Z.
Proof.
 intros ka m a u i A4 X N Ex Price Room C Pay. assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (stop_turns o n h A4 X N) as (v & U & B & D & H & _). fold ka m a u i in U,B,D,H.
 unfold headFitsO in Room. fold m ka u in Room. unfold finalPlanO. fold m ka u. rewrite U in *. replace (S v-1) with v in * by lia. intros Lt Tg.
 pose proof (count_tight ka i t _ _ v B D Ex H Price) as Ct.
 destruct (firstTag ka (tailOffsetO o m) (tailSeedO o m) v) as [p|] eqn:Tp;[|contradiction].
 exact (plan_seriesT ka _ _ v i t g p K B D ltac:(lia) Tp Room H ltac:(unfold expOK in *;lia) Pay C).
Qed.
Theorem stop_series_room o n h t g :
 let ka:=level n in let m:=S n in let a:=trailIndexO ka o h in let u:=turnsLeftO o m h in let i:=i0K ka+(a-2) in
 4<=a -> firstIndex o h=i0K ka+a -> 2*h+4<=cntA m o -> 1<=t -> expOK i (2+t) ->
 (2^pK ka<=1280*Yq ka i (2+t))%Z -> exactRoom ka i t g -> (capK ka<=tokJ ka i (t+1))%Z -> (L6K ka<=g)%N ->
 (seriesW ka g t (tailSeedO o m+1) u (trlO ka i t g [] (finalPlanO o n h)) \/
  seriesT ka (Z.to_N (Z.of_N g-4*((tokJ ka (i+2) (t+2)-14)/3)-12)) t (tailSeedO o m+1) u
    (trlO ka i t g [] (finalPlanO o n h)) /\ (14<tokJ ka (i+2) (t+2))%Z) /\
 1<=u /\ (2*t<=firstIndex o h+2 -> 2*t+2*u<=cntA m o+2).
Proof.
 intros ka m a u i A4 X N T Ex Price Room C Pay. assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (stop_turns o n h A4 X N) as (v & U & B & D & H & Le). fold ka m a u i in U,B,D,H,Le.
 split;[|split;[lia|unfold firstIndex;destruct o;cbn [origin];lia]].
 pose proof (stop_lean o n h t g A4 X N Ex Price (or_intror Room) C Pay) as Ln. revert Ln. cbv zeta. fold ka m a u i. unfold finalPlanO. fold m ka u.
 rewrite U. replace (S v-1) with v by lia. intro Ln.
 pose proof (fun Q => plan_seriesW ka _ _ v i t g K B D (count_tight ka i t _ _ v B D Ex H Price) Q H ltac:(unfold expOK in *;clear - Ex;lia) Pay C) as W.
 destruct (le_lt_dec (firstCount ka (tailOffsetO o m) (tailSeedO o m) v+2) t) as [Lt|Lt];[left;exact (W (or_introl Lt))|].
 destruct (firstTag ka (tailOffsetO o m) (tailSeedO o m) v) as [p|];[right;apply Ln;[exact Lt|discriminate]|left;exact (W (or_intror eq_refl))].
Qed.
End lin3v21_stop.

Module lin3xp0_three.
(* The series of CrossThree with a lean head. The room is asked at the closing gap g itself (headFits or exactRoom at
   g), not in the six-gap as in lin3f01_site.roomGuard. *)
Import lin3e221_loop lin3r_rules lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e368_origin lin3e36_res lin3e83_law lin3e35_kap lin3f01_enter lin3e478_moves
 lin3e705_end lin3f01_trail lin3e787_stop lin3e700_space lin3v21_tight.
Local Opaque trailIndex.
Theorem three_series_strip n q g :
 let k:=level n in let m:=S n in let t:=S (3+2*(q+2)) in
 let h:=18+4*q+2 in let a:=trailIndex k h in let u:=turnsLeft m h in
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 lin3e787_stop.chooseStop k q=lin3e787_stop.CrossThree -> headFits n h t \/ lin3v09_head.exactRoom k (i0K k+(a-2)) t g ->
 lin3v21_three.leanHead n h t ->
 (L6K k<=g)%N ->
 (seriesT k (lin3v21_three.leanGap k (i0K k+(a-2)) t g) t (tailSeed m+1) u (trlO k (i0K k+(a-2)) t g [] (plan k (tailOffset m) (u-1))) /\
  (14<tokJ k (i0K k+(a-2)+2) (t+2))%Z) /\
 1<=u /\ 2*t+2*u<=cntA m false+2 /\ 4<=a /\ firstIndex false h=i0K k+a /\ 2*h+4<=cntA m false.
Proof.
 intros k m t h a u Room Count Stop Guard (Ns & Tg) Pay.
 destruct (lin3h96_even.three_price n q Room Stop) as (V & Ch). fold k t in V. fold k in Ch.
 destruct (lin3h96_even.even_facts n q 2 1 t (20+8*(q+2)+2) Room Count ltac:(lia) ltac:(lia) ltac:(unfold t;lia) ltac:(lia) ltac:(fold k;lia)) as (A4 & X & N & Ea & Ex & C & T2).
 fold k m h a in A4,X,N,Ea,C,T2. rewrite <-Ea in V,Ex,C. destruct (turns_spec m h N) as (U1 & L). fold u in U1,L.
 split;[|split;[exact U1|split;[unfold t,h in *;lia|exact (conj A4 (conj X N))]]].
 exact (lin3v21_stop.stop_lean false n h t g A4 X N Ex ltac:(fold k;change (lin3h94_tail.trailIndexO k false h) with a;lia) Guard C Pay Ns Tg).
Qed.
End lin3xp0_three.

Module lin3xt6_three.
(* CrossThree with a lean head for every route: the pass over the trail (lean_route), its use at the machine's stop (three_route) and the exit
   (three_exit_route). *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e368_origin lin3e36_res lin3e83_law lin3e35_kap
 lin3f01_enter lin3e478_moves lin3e213_train lin3e93_sweep lin3e223_place lin3e20_zone lin3h96_series lin3e705_end lin3f01_trail lin3f01_site lin3e700_space
 lin3e714_reserve lin3e731_render lin3e136_foldv lin3e51_wakef lin3v21_tight lin3xt6_core lin3xt6_route lin3e220_choice lin3e223_token lin3e712_rest
 lin3e699_guard lin3e787_stop.
Local Opaque trailIndex previousGaps.
Definition outW {o n} (RT:Route o n) u t := rt_w RT+u*(PK (level n)+3)+t+(2*PK (level n)+3)+3-(lin3h94_tail.tailSeedO o (S n)+1).
Definition outP {o n} (RT:Route o n) u t c (e:sst) := lin3e714_reserve.margin (rt_r RT+1) (p4 (upperP (level n))) K1 (1-rt_x RT) (outW RT u t) c e.
Theorem lean_route o n (RT:Route o n) Fb h a t g cr R Rr :
 let m:=S n in let k:=level n in let u:=lin3h94_tail.turnsLeftO o m h in let gl:=lin3v21_three.leanGap k (i0K k+(a-2)) t g in
 4<=a -> firstIndex o h=i0K k+a -> 2*h+4<=cntA m o -> 1<=t -> 2*t+2*u<=cntA m o+2 -> 4<=u ->
 seriesT k gl t (lin3h94_tail.tailSeedO o m+1) u (trlO k (i0K k+(a-2)) t g [] (plan k (lin3h94_tail.tailOffsetO o m) (u-1))) ->
 (14<tokJ k (i0K k+(a-2)+2) (t+2))%Z ->
 (Z.of_N g<=64*p4 (upperP k))%Z -> lin3e105_skel.rN g=3 -> (p4 (P0K k)<=Z.of_N gl)%Z ->
 bchk (2*PK k+3) cr=true -> (p4 (upperP k)<=Z.of_N (cr-bneed (2*PK k+3))<=64*p4 (upperP k))%Z ->
 den R 0inf=itemV (Bword (PK k) cr) (den Rr 0inf) ->
 rt_land RT Fb h a t g R (outP RT u t (lin3e105_skel.rN (cr-bneed (2*PK k+3)))) Rr.
Proof.
 intros m k u gl A4 Xa N T1 Sm U4 Ser T14 Cap Res3 Lr Bc Cw HR.
 assert (K:3<=k) by (unfold k,level;lia).
 pose proof (count_smallO o n) as Cs. fold m k in Cs.
 destruct (rt_bit RT) as (X1 & Xf). destruct (rt_res RT) as (R0 & R1). pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tag. fold k m in Sz,Tag.
 assert (Gl:(Z.of_N gl<=Z.of_N g)%Z /\ lin3e105_skel.rN gl=3).
 { assert (Pg:(0<Z.of_N gl)%Z).
   { assert (P0:(0<p4 (P0K k))%Z) by apply lin3e213_train.four_pos. lia. }
   unfold gl,lin3v21_three.leanGap in Pg |- *.
   split;[lia|]. rewrite gap_res by lia. exact Res3. }
 destruct Gl as (Gl1 & Gl2).
 apply (rt_open RT);[exact A4|exact Xa|exact N|]. fold k. intros d0 D0.
 destruct (lean_word (rt_r RT) k (rt_x RT) (rt_f RT) (rt_w RT) _ u t gl _ cr d0 X1 Xf R0 R1 K Ser ltac:(clear - Cs Sm T1 U4 k m u;lia) ltac:(clear - Cs Sm T1 U4 k m u;lia) ltac:(clear - Tag m;lia) Sz ltac:(clear - Cap Gl1 Lr gl k;lia) Gl2 Bc Cw D0)
   as (w & obj & len & e & Step & W & M & Eq).
 exists obj,len,e. split;[exact Step|]. split.
 - unfold outP,outW. fold k m. replace (rt_w RT+u*(PK k+3)+t+(2*PK k+3)+3-(lin3h94_tail.tailSeedO o m+1)) with w by lia. exact M.
 - exact (Eq R Rr HR).
Qed.
Import lin3e221_loop lin3r_rules lin3e134_tok lin3e36_res lin3e83_law lin3e93_sweep lin3e51_wakef lin3xt6_route.
Local Opaque headFits.
Local Transparent lin3f01_trail.headFits.
Theorem three_route n (RT:Route false n) q Fb g cr R Rr :
 let m:=S n in let k:=level n in let t:=S (3+2*(q+2)) in
 let h:=18+4*q+2 in let a:=trailIndex k h in let u:=turnsLeft m h in
 let p:=2*PK k+3 in let gl:=lin3v21_three.leanGap k (i0K k+(a-2)) t g in
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 lin3e787_stop.chooseStop k q=lin3e787_stop.CrossThree ->
 headFits n h t \/ lin3v09_head.exactRoom k (i0K k+(a-2)) t g -> lin3v21_three.leanHead n h t -> 4<=u ->
 (L6K k<=g)%N -> (Z.of_N g<=64*p4 (upperP k))%Z -> lin3e105_skel.rN g=3 ->
 (p4 (P0K k)<=Z.of_N gl)%Z ->
 bchk p cr=true -> (p4 (upperP k)<=Z.of_N (cr-bneed p)<=64*p4 (upperP k))%Z ->
 den R 0inf=itemV (Bword (PK k) cr) (den Rr 0inf) ->
 rt_land RT Fb h a t g R (outP RT u t (lin3e105_skel.rN (cr-bneed p))) Rr.
Proof.
 intros m k t h a u p gl Room Room2 Stop Guard Lh U4 Pay Cap Res3 Lr Bc Cw HR.
 destruct (lin3xp0_three.three_series_strip n q g Room Room2 Stop Guard Lh Pay) as ((Ser & T14) & U1 & Sm & A4 & Xa & N).
 exact (lean_route false n RT Fb h a t g cr R Rr A4 Xa N ltac:(unfold t;clear;lia) Sm U4 Ser T14 Cap Res3 Lr Bc Cw HR).
Qed.
Theorem three_exit_at n (RT:Route false n) q rear h' a t g R Fb :
 let m:=S n in let k:=level n in let d:=3+2*(q+2) in let h:=18+4*q+2 in let u:=turnsLeft m h in
 lin3e223_cycle.gates k (20+8*q+8) (S (S (3+2*q))) -> stopSpec k (20+8*(q+2)) (3+2*(q+2)) CrossThree -> chooseStop k q=CrossThree ->
 lin3f01_site.threeRoom n q -> lin3v21_three.leanHead n h (S d) ->
 (p4 (P0K k)<=Z.of_N (lin3v21_three.leanGap k (i0K k+(trailIndex k h-2)) (S d)
    (N.of_nat (countM k (firstIndex false (18+4*q)+2) (S (2+d))+3))))%Z ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false -> 4<=u ->
 lin3f01_site.tailData n q rear CrossThree h' a t g R -> (L6K k<=g)%N ->
 h'=h /\ t=S d /\ rt_land RT Fb h' a t g R (outP RT u (S d) 3) (trailRuns (previousGaps k q) rear).
Proof.
 intros m k d h u Gt Spec Stop Guard Lh Lr Room Room2 U4 TD Pay.
 destruct TD as (Ea & s & mm & CD & TDm). cbv zeta in TDm. fold k in Ea,TDm,CD.
 destruct TDm as (Hh & Ht & Hg & HR).
 destruct (lin3v16_threes.three_price_at n q s mm Room Gt Spec Stop CD) as (Rg & Cg & Bc & Cr & Res).
 cbv zeta in Rg,Cg,Bc,Cr,Res. fold k in Rg,Cg,Bc,Cr,Res. fold d in Rg,Cg,Bc,Cr,Res,HR,Hg,Ht.
 set (j:=firstIndex false (18+4*q)) in *.
 set (w:=lowerGap k j d (bigToken s mm)) in *.
 set (O:=trailRuns (previousGaps k q) rear) in *.
 replace (S (S (18+4*q))) with h in Hh by (unfold h;lia).
 subst h' t. split;[reflexivity|]. split;[reflexivity|].
 unfold lin3f01_site.threeRoom in Guard. cbv zeta in Guard. fold k d j in Guard.
 replace (S (S (18+4*q))) with h in Guard by (unfold h;lia).
 rewrite <-Hg in Lr,Guard.
 change (S (2+d)) with (2+S d) in Hg. rewrite <-Hg in Rg,Cg.
 assert (HI:den R 0inf=itemV (Bword (PK k) (N.of_nat (residueM k (j+2) (2+S d) w))) (den O 0inf)).
 { rewrite HR. exact (lin3f15_child.older_item k _ O). }
 rewrite Ea.
 pose proof (three_route n RT q Fb g _ R O Room Room2 Stop Guard Lh U4 Pay Cg Rg Lr Bc Cr HI) as T.
 cbv zeta in T. fold k m in T. rewrite Res in T. exact T.
Qed.
Theorem three_exit_route n (RT:Route false n) q rear h' a t g R Fb :
 let m:=S n in let k:=level n in let d:=3+2*(q+2) in let h:=18+4*q+2 in let u:=turnsLeft m h in
 7<=k -> lastTurn k=q -> chooseStop k q=CrossThree ->
 lin3f01_site.threeRoom n q -> lin3v21_three.leanHead n h (S d) ->
 (p4 (P0K k)<=Z.of_N (lin3v21_three.leanGap k (i0K k+(trailIndex k h-2)) (S d)
    (N.of_nat (countM k (firstIndex false (18+4*q)+2) (S (2+d))+3))))%Z ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false -> 4<=u ->
 lin3f01_site.tailData n q rear CrossThree h' a t g R -> (L6K k<=g)%N ->
 h'=h /\ t=S d /\ rt_land RT Fb h' a t g R (outP RT u (S d) 3) (trailRuns (previousGaps k q) rear).
Proof.
 intros m k d h u K7 Last Stop Guard Lh Lr Room. pose proof (PeanoNat.Nat.lt_le_incl _ _ K7) as K. pose proof (stop_exact k _ K Last) as Test. rewrite Stop in Test.
 exact (three_exit_at n RT q rear h' a t g R Fb (lin3f16_gates.previous_gates k q K Last (proj1 Room)) Test Stop Guard Lh Lr Room).
Qed.
End lin3xt6_three.
