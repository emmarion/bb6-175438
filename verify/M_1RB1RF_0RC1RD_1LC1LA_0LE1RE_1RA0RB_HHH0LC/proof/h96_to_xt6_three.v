(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c5_to_xv5_slot d0_to_e18_cycle e121_to_e202_path e131_to_f79_base e134_to_i06_rear e137_to_e293_walk e17_to_e54_endl e206_to_e618_low
 e20_to_xh4_ser e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e227_to_e373_lift e270_to_e615_leaf e37_to_e127_toti e445_to_i49_final
 e450_to_xw2_fold e478_to_f03_fits e488_to_e607_rise e494_to_h10_route e702_to_xd9_head e702_to_xu6_ser e708_to_v21_tight e74_to_e96_ind e83_to_e105_model e89_to_e493_accept e89_to_e701_range f01_to_f03_head
 f01_to_xw2_walk xm9_to_xs8_wroute.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3v21_stop.
(* The series behind a stop, when only the exact room of the closing gap is known: full, or with one object in its last word. *)
(* the lean side: the first count does not fit below the trail and its token has a tag *)
Import Individual62 lin3e221_loop lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e92_crossz
 lin3f01_tight lin3f11_walk lin3f11_trail lin3h94_tail lin3h94_fold lin3v09_head lin3v21_tight lin3h96_stop.
Definition leanHeadO o n h t : Prop := let m:=S n in let k:=level n in let v:=turnsLeftO o m h-1 in
 t<firstCount k (tailOffsetO o m) (tailSeedO o m) v+2 /\ firstTag k (tailOffsetO o m) (tailSeedO o m) v<>None.
(* The count and tag at the first unit determine the register exit
   before either the closing gap or the word behind it is supplied. *)
Definition head_test o n h t : bool :=
 let m:=S n in let k:=level n in let v:=turnsLeftO o m h-1 in
 if le_lt_dec (firstCount k (tailOffsetO o m) (tailSeedO o m) v+2) t then false
 else match firstTag k (tailOffsetO o m) (tailSeedO o m) v with Some _=>true | None=>false end.
Theorem stop_series_room o n h t g :
 let ka:=level n in let m:=S n in let a:=trailIndexO ka o h in let u:=turnsLeftO o m h in let i:=i0K ka+(a-2) in
 4<=a -> firstIndex o h=i0K ka+a -> 2*h+4<=cntA m o -> 1<=t -> expOK i (2+t) ->
 (2^pK ka<=1280*Yq ka i (2+t))%Z -> exactRoom ka i t g -> (capK ka<=tokJ ka i (t+1))%Z -> (L6K ka<=g)%N ->
 (if head_test o n h t then
   seriesT ka (lin3v21_three.leanGap ka i t g) t (tailSeedO o m+1) u
    (trlO ka i t g [] (finalPlanO o n h)) /\ (14<tokJ ka (i+2) (t+2))%Z
  else ~leanHeadO o n h t /\ seriesW ka g t (tailSeedO o m+1) u (trlO ka i t g [] (finalPlanO o n h))) /\
 1<=u /\ (2*t<=firstIndex o h+2 -> 2*t+2*u<=cntA m o+2).
Proof.
 intros ka m a u i A4 X N T Ex Price Room C Pay. assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (stop_turns o n h A4 X N) as (v & U & B & D & H & Le). fold ka m a u i in U,B,D,H,Le.
 split;[|split;[lia|unfold firstIndex;destruct o;cbn [origin];lia]].
 unfold leanHeadO,head_test,finalPlanO. fold ka m u.
 rewrite U. replace (S v-1) with v by lia.
 pose proof (count_tight ka i t _ _ v B D Ex H Price) as Ct.
 pose proof (fun Q=>plan_seriesW ka _ _ v i t g K B D Ct Q H ltac:(unfold expOK in *;clear - Ex;lia) Pay C) as W.
 destruct (le_lt_dec (firstCount ka (tailOffsetO o m) (tailSeedO o m) v+2) t) as [Lt|Lt].
 - split;[intros [H1 _];lia|exact (W (or_introl Lt))].
 - destruct (firstTag ka (tailOffsetO o m) (tailSeedO o m) v) as [p|] eqn:Tg.
   + refine (plan_seriesT ka _ _ v i t g p K B D ltac:(lia) Tg (or_intror Room) H _ Pay C).
     unfold expOK in *. lia.
   + split;[intros [_ H1];contradiction|exact (W (or_intror eq_refl))].
Qed.
End lin3v21_stop.

Module lin3xt6_lser.
(* A third refusal always leaves the closing gap made at the second
   token. Inspecting the first count and tag decides the route before
   any tape or rear word is supplied. *)
Import lin3e221_loop lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e368_origin lin3e36_res lin3e83_law lin3e787_stop lin3f11_walk lin3h94_tail
 lin3h94_fold lin3h05_origin lin3e227_relay lin3v21_tight lin3v21_stop lin3e220_choice lin3e35_kap lin3e93_sweep.
Theorem series_threeL o n Q :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S k) in let t:=S d in let a:=trailIndexO ka o h in
 let u:=turnsLeftO o m h in let i:=i0K ka+(a-2) in
 let g:=N.of_nat (countM ka (j+2) (2+t)+3) in let gl:=lin3v21_three.leanGap ka i t g in
 let trail:=trlO ka i t g [] (finalPlanO o n h) in
 first_dateO o ka<=Q -> 2*k+12<=cntA m o -> stopSpec ka j d CrossThree ->
 4<=a /\ firstIndex o h=i0K ka+a /\ 2*h+4<=cntA m o /\ 1<=u /\
 2*t+2*u<=cntA m o+2 /\ (L6K ka<=g)%N /\
 ((~leanHeadO o n h t /\ seriesW ka g t (tailSeedO o m+1) u trail) \/
  (seriesT ka gl t (tailSeedO o m+1) u trail /\ (14<tokJ ka (i+2) (t+2))%Z /\ (p4 (P0K ka)<=Z.of_N gl)%Z)).
Proof.
 intros ka m k j d h t a u i g gl trail L Room Test.
 assert (N:2*h+4<=cntA m o) by (unfold h;lia).
 destruct (lin3h96_stop.stop_index o n Q 2 h t L ltac:(unfold h;fold k;lia)
   ltac:(unfold t;fold d;lia) ltac:(unfold t;fold d;lia)) as (K & A4 & X & Ei & Td & Lg & Ex).
 fold ka a i j d in K,A4,X,Ei,Lg,Ex.
 assert (E:i=j+2) by lia.
 destruct (lin3xt6_gap.third_gap ka j d K Lg Test) as (_ & P & C & Pay & Rm & Lr).
 fold t g in P,C,Pay,Rm,Lr. rewrite <-E in P,C,Rm,Lr.
 destruct (stop_series_room o n h t g A4 X N ltac:(unfold t;lia) Ex P Rm C Pay)
   as (S1 & U1 & S3).
 refine (conj A4 (conj X (conj N (conj U1 (conj (S3 Td) (conj Pay _)))))).
 destruct (head_test o n h t).
 - destruct S1 as (T & B). right. exact (conj T (conj B Lr)).
 - left. exact S1.
Qed.
End lin3xt6_lser.

Module lin3xt6_three.
(* The older word is crossed on the same side in both cases except
   when a lean head forces the K1 exit. *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e368_origin lin3e36_res lin3e83_law lin3e35_kap
 lin3f01_enter lin3e478_moves lin3e213_train lin3e93_sweep lin3e223_place lin3e20_zone lin3h96_series lin3e705_end lin3f01_trail lin3e700_space
 lin3e714_reserve lin3e734_hold lin3e51_wakef lin3v21_tight lin3xt6_core lin3xt6_route lin3e220_choice lin3e223_token lin3e712_rest
 lin3e699_guard lin3e787_stop.
Local Opaque trailIndex previousGaps.
Definition outW {o n} (RT:Route o n) u t := rt_w RT+u*(PK (level n)+3)+t+(2*PK (level n)+3)+3-(lin3h94_tail.tailSeedO o (S n)+1).
Definition outP {o n} (RT:Route o n) u t c := lin3e714_reserve.margin (rt_r RT+1) (p4 (upperP (level n))) K1 (1-rt_x RT) (outW RT u t) c.
Theorem lean_route o n (RT:Route o n) h a t g cr R Rr :
 let m:=S n in let k:=level n in let u:=lin3h94_tail.turnsLeftO o m h in let gl:=lin3v21_three.leanGap k (i0K k+(a-2)) t g in
 4<=a -> firstIndex o h=i0K k+a -> 2*h+4<=cntA m o -> 1<=t -> 2*t+2*u<=cntA m o+2 -> 4<=u ->
 seriesT k gl t (lin3h94_tail.tailSeedO o m+1) u (trlO k (i0K k+(a-2)) t g [] (plan k (lin3h94_tail.tailOffsetO o m) (u-1))) ->
 (14<tokJ k (i0K k+(a-2)+2) (t+2))%Z ->
 (Z.of_N g<=64*p4 (upperP k))%Z -> lin3e105_skel.rN g=3 -> (p4 (P0K k)<=Z.of_N gl)%Z ->
 bchk (2*PK k+3) cr=true -> (p4 (upperP k)<=Z.of_N (cr-bneed (2*PK k+3))<=64*p4 (upperP k))%Z ->
 den R 0inf=Bword (PK k) cr (den Rr 0inf) ->
 rt_land RT h a t g R (outP RT u t (lin3e105_skel.rN (cr-bneed (2*PK k+3)))) Rr.
Proof.
 intros m k u gl A4 Xa N T1 Sm U4 Ser T14 Cap Res3 Lr Bc Cw HR.
 assert (K:3<=k) by (unfold k,level;lia).
 pose proof (count_smallO o n) as Cs. fold m k in Cs.
 destruct (rt_bit RT) as (X1 & Xf). destruct (rt_res RT) as (R0 & R1). pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tag. fold k m in Sz,Tag.
 destruct (lin3xm9_core.lean_rest k _ _ _ K Lr T14) as (Gl1 & Gl2).
 change (Z.of_N gl<=Z.of_N g)%Z in Gl1. rewrite Res3 in Gl2.
 apply (rt_open RT);[exact A4|exact Xa|exact N|]. fold k. intros d0 D0.
 destruct (lean_word (rt_r RT) k (rt_x RT) (rt_f RT) (rt_w RT) _ u t gl _ cr d0 X1 Xf R0 R1 K Ser ltac:(clear - Cs Sm T1 U4 k m u;lia) ltac:(clear - Cs Sm T1 U4 k m u;lia) ltac:(clear - Tag m;lia) Sz ltac:(clear - Cap Gl1 Lr gl k;lia) Gl2 Bc Cw D0)
   as (w & obj & len & e & Step & W & M & Eq).
 exists obj,len,e. split;[exact Step|]. split.
 - unfold outP,outW. fold k m. replace (rt_w RT+u*(PK k+3)+t+(2*PK k+3)+3-(lin3h94_tail.tailSeedO o m+1)) with w by lia. exact M.
 - exact (Eq R Rr HR).
Qed.
Import lin3xs8_wroute lin3xs8_wcore lin3e709_walk lin3e227_relay lin3h05_origin lin3f11_walk.
Lemma lean_side o n (RT:Route o n) u t c :
 behindP RT u t false c=outP RT u t c.
Proof.
 unfold behindP,olderX,outP,outW.
 pose proof (rt_size RT). pose proof (rt_tag RT).
 f_equal. lia.
Qed.
(* Two stops leave exactly the same older word. The origin changes
   only the initial index and date. Choose the side once, before the
   tape behind the word is known. *)
Import lin3h94_tail lin3e96_ind lin3e36_resK lin3xh4_ser lin3e221_blocks lin3e223_cycle.
Section Older.
Variables (o:bool) (n q:nat) (RT:Route o n) (mode:lin3e787_stop.stopKind).
Local Notation m := (S n).
Local Notation k := (level n).
Local Notation p := (pairsO o q).
Local Notation j := (nextEight (indexO o q+8)).
Local Notation d := (twoExtra (S (S (countO o q)))).
Local Notation h := (S (S p)).
Local Notation a := (trailIndexO k o h).
Local Notation t := (S d).
Local Notation u := (turnsLeftO o m h).
Local Notation g := (N.of_nat (countM k (j+2) (2+t)+3)).
Hypothesis First : first_dateO o k<=q.
Hypothesis Space : 2*p+24<=cntA m o.
Hypothesis Fit : fitsK k (pairBase k o p+10).
Hypothesis Test : stopSpec k j d mode.
Hypothesis Kind : mode=CrossThree \/ mode=MergeTwo /\
 (15*lin3e701_range.deficit k (j+2) (2+t)<=352*4^Z.of_nat (PK k))%Z.

Lemma older_word Rr c : lin3i39_tail.beforeShiftO o n q (den Rr 0inf) c ->
 exists cr R dst,c -[tm]->+ dst /\ (L6K k<=g)%N /\ den R 0inf=Bword (PK k) cr (den Rr 0inf) /\
 tailAtO o n (Lres m) h a t g R dst /\ lin3v08_bill.fullPrice k g cr.
Proof.
 intro Start.
 assert (Able:enables k j d /\ enables k (j+2) t).
 { destruct Kind as [E|[E _]];rewrite E in Test;split;[exact (proj1 Test)|exact (proj1 (proj1 (proj2 Test)))|exact (proj1 Test)|exact (proj1 (proj2 Test))]. }
 destruct (lin3v20_arrive.stop_arrival o n q Rr mode c ltac:(unfold lin3e223_cycle.fourMore;clear - Space;lia) Fit Test (proj1 Able) Start)
   as (mid & Path & (A & s & x & C & Bound & After) & Ej).
 pose proof (lin3v08_bill.full_price k _ _ j d s x ltac:(unfold level;lia) A C (proj1 Able) (proj2 Able)) as Price.
 pose proof (lin3h07_shift.shift_index o k q First) as Index.
 pose proof (lin3v20_tail4.large_line o n q First) as Large.
 exists (N.of_nat (cycleRear k j d (lowerGap k j d (bigToken s x)))).
 destruct Kind as [E|[E Band]];rewrite E in Test,After.
 - destruct (lin3xm9_tail.finish_three o n p j d _ (Lres m) Rr mid Ej Index ltac:(clear - Space;lia) Fit Large Test After)
     as (dst & Run & Pay & At).
   eexists. exists dst. split;[exact (progress_evstep_trans _ _ _ _ Path Run)|].
   split;[exact Pay|]. split;[exact (lin3f15_child.older_item k _ Rr)|exact (conj At Price)].
 - destruct (lin3xm9_tail.full_second o n p j d _ (Lres m) Rr mid Ej Index ltac:(clear - Space;lia) Fit Large
     (proj2 Able) (proj2 (proj2 Test)) (fun K V Data=>lin3v04_base.base_merge k (j+2) t K V Data Band) Bound After)
     as (R & dst & Run & Pay & Eq & At).
   exists R,dst. split;[exact (progress_trans _ _ _ _ Path Run)|]. split;[exact Pay|]. split;[|exact (conj At Price)].
   rewrite Eq,<-lin3f15_child.older_item,lin3f01_enter.older_runs. reflexivity.
Qed.

Theorem older_read :
 firstIndex o h=i0K k+a /\ 2*h+4<=cntA m o /\
 exists side,(mode=CrossThree -> lin3v21_stop.leanHeadO o n h t -> side=false) /\
 forall Rr c,lin3i39_tail.beforeShiftO o n q (den Rr 0inf) c ->
 exists R dst,c -[tm]->+ dst /\ tailAtO o n (Lres m) h a t g R dst /\
 rt_land RT h a t g R (behindP RT u t side 3) Rr.
Proof.
 assert (N:2*h+4<=cntA m o) by (clear - Space;lia).
 pose proof (space_turnsO o m p h Space ltac:(lia)) as U.
 set (i:=i0K k+(a-2)). set (gl:=lin3v21_three.leanGap k i t g).
 set (trail:=trlO k i t g [] (lin3h94_fold.finalPlanO o n h)).
 assert (RouteData:4<=a /\ firstIndex o h=i0K k+a /\
   (((mode=MergeTwo \/ ~lin3v21_stop.leanHeadO o n h t) /\
     ((L6K k<=g)%N -> seriesW k g t (tailSeedO o m+1) u trail /\ 2*t+2*u<=cntA m o+2)) \/
    (seriesT k gl t (tailSeedO o m+1) u trail /\ (14<tokJ k (i+2) (t+2))%Z /\
     (p4 (P0K k)<=Z.of_N gl)%Z /\ 2*t+2*u<=cntA m o+2))).
 { destruct Kind as [E|[E _]];rewrite E in Test.
   - destruct (lin3xt6_lser.series_threeL o n q First ltac:(clear - Space;lia) Test) as (A & X & _ & _ & Sm & _ & Alt).
     split;[exact A|]. split;[exact X|]. destruct Alt as [(No & W)|(T & Small & Low)].
     + left. exact (conj (or_intror No) (fun _=>conj W Sm)).
     + right. exact (conj T (conj Small (conj Low Sm))).
   - destruct (merge_series o n q false First ltac:(clear - Space;lia) (proj1 (proj2 Test)) (proj2 (proj2 Test)))
       as ((A & X & _) & _ & Wide). exact (conj A (conj X (or_introl (conj (or_introl E) (Wide g))))). }
 destruct RouteData as (A & X & Alt). split;[exact X|]. split;[exact N|].
 destruct Alt as [(No & Wide)|(T & Small & Low & Sm)].
 - exists (lastSide (rt_f RT) u). split;[intros E L;destruct No;[congruence|contradiction]|].
   intros Rr c Start. destruct (older_word _ _ Start) as (cr & R & dst & Run & Pay & Eq & At & Price).
   exists R,dst. split;[exact Run|]. split;[exact At|]. destruct (Wide Pay) as (W & Sm).
   apply (rt_open RT);[exact A|exact X|exact N|].
   exact (older_action o n RT h a t g cr R Rr W Sm U Pay Price Eq).
 - exists false. split;[reflexivity|]. intros Rr c Start.
   destruct (older_word _ _ Start) as (cr & R & dst & Run & _ & Eq & At & Rg & Cg & Bc & Cr & Res).
   exists R,dst. split;[exact Run|]. split;[exact At|]. rewrite lean_side.
   pose proof (lean_route o n RT h a t g cr R Rr A X N ltac:(lia) Sm U T Small Cg Rg Low Bc Cr Eq) as Read.
   cbv zeta in Read. rewrite Res in Read. exact Read.
Qed.
End Older.
End lin3xt6_three.
