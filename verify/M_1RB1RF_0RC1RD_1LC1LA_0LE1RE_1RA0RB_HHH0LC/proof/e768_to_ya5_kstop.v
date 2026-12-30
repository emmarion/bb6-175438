(* 26 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_s3_walk c5_to_xv5_slot c7_to_e531_head d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e101_to_i18_meter e110_to_e766_turn
 e112_to_e216_room e121_to_e202_path e122_to_i44_rear e131_to_f79_base e134_to_i06_rear e137_to_e293_walk e15_to_e17_bval e206_to_e618_low e20_to_xh4_ser
 e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e225_to_e226_exit e227_to_e373_lift e235_to_x75_room e237_to_xx0_contact e270_to_e615_leaf
 e27_to_e38_up e311_to_e525_entry e318_to_i23_rows e331_to_e709_stage e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e38_to_e38_fin e39_to_w48_pow
 e40_to_e273_merge e407_to_e490_ten e415_to_e415_join e445_to_i49_final e450_to_xw2_fold e478_to_e478_gen e478_to_f03_fits e488_to_e607_rise e494_to_h10_route e495_to_e498_short
 e516_to_e581_gate e556_to_i44_tape e558_to_e583_call e573_to_e601_four e595_to_e595_range e623_to_w03_size e702_to_xd9_head e702_to_xu6_ser e708_to_v21_tight e724_to_xv5_poly
 e726_to_xu2_inst e74_to_e96_ind e772_bounds_to_bounds e774_to_e775_base e774_to_xu9_res e83_to_e105_model e84_to_e734_frozen e89_to_e493_accept e89_to_e701_range e9_to_e16_pi
 ex4_to_xp0_read exi_to_xx3_fit exv_to_zg_exit f01_to_f03_head f01_to_xw2_walk f10_to_f10_stage f80_to_xv9_deep h17_to_x17_mark h96_to_xt6_three r_to_t_count
 v06_to_x47_face v07_to_xw2_touch xm9_to_xs8_wroute.
From L3 Require lin3x71_child lin3x75_tail.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation enoughSlot := lin3e776_enough.enoughSlot.

Module lin3i47_put.
Import Individual62 lin3e659_bound lin3e716_rear lin3e716_iter.
Local Opaque wideMarker.
Local Transparent rearAfter savedCount.
Lemma put_rear d r u0 m0 q B :
 u0<=q ->
 lin3e716_rear.putRear d r (S q) (wideMarker d r q) (rearAfter d r u0 m0 (S (q-u0)) B)=
   rearAfter d r u0 m0 (S (S q-u0)) B.
Proof.
 intro H. replace (S q-u0) with (S (q-u0)) by lia.
 cbn [rearAfter savedCount].
 replace (u0+S (q-u0)) with (S q) by lia. replace (u0+(q-u0)) with q by lia. reflexivity.
Qed.
End lin3i47_put.

Module lin3v19_hbot.
(* One full root step beyond twice the contact size. *)
Definition baseH k D := 2*D+lin3e223_place.upperP k+4.
End lin3v19_hbot.

Module lin3xu5_route.
(* CrossOne. The first count and tag select the exit before the rear
   word is known. The token from the opening pays for either walk. *)
Import lin3e221_loop lin3r_rules lin3e37_lean lin3e137_cnt lin3e221_blocks lin3e368_origin lin3e36_res lin3e36_resK lin3e35_kap lin3e213_train
 lin3e709_walk lin3e227_relay lin3e223_place lin3e20_zone lin3h05_origin lin3h94_tail lin3f16_price lin3e704_size lin3e224_rear
 lin3e223_cycle lin3x75_room lin3xt6_route lin3xt6_core lin3h96_series lin3v21_stop lin3f27_link lin3e93_sweep lin3e707_token lin3e83_law lin3e92_crossz
 lin3e714_reserve lin3i03_meter lin3x03_tape.
Definition oneFront o n f h t :=
 let b:=lastSide f (turnsLeftO o (S n) h) in
 if head_test o n h t then (if b then FV else FE) else (if b then F1 else FE).
Definition oneW {o n} (RT:Route o n) u t := rt_w RT+u*(PK (level n)+3)+t-(tailSeedO o (S n)+1).
Definition extra x fr := match fr with F1=>0 | FE=>1-x | FV=>2-x end.
Definition atWidth {o n} (RT:Route o n) w fr (e:sst) :=
 let x:=rt_x RT in
 exists c,(fr=FV -> c=3) /\
  margin (rt_r RT+1) (p4 (upperP (level n))) (fK fr) (match fr with F1=>1-x | _=>x end) (w+extra x fr) c e.
Definition oneP {o n} (RT:Route o n) u t := atWidth RT (oneW RT u t).
Theorem one_route o n (RT:Route o n) Q s0 m0 R :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let a:=trailIndexO ka o k in let u:=turnsLeftO o m k in
 let g:=(bigToken s0 m0-2)%N in
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA m o ->
 gates ka (indexO o Q+8) (S (S (countO o Q))) -> carryData ka (indexO o Q+8) (S (S (countO o Q))) s0 m0 ->
 ~enables ka j d -> 4<=u ->
 rt_land RT k a d g R (oneP RT u d (oneFront o n (rt_f RT) k d)) R.
Proof.
 intros ka m k j d a u g L Count Gt Cd Bad U4.
 set (i:=i0K ka+(a-2)).
 destruct (lin3h96_stop.stop_index o n Q 0 k d L (eq_sym (Nat.add_0_r _))
    ltac:(fold d;lia) ltac:(fold d;lia)) as (K & A4 & X & Ei & Td & Lg & Ex).
 fold ka a i j d in K,A4,X,Ei,Lg,Ex. rewrite Nat.add_0_r in Ei.
 assert (N:2*k+4<=cntA m o) by (unfold k,pairsO in *;lia).
 assert (D1:1<=d) by (unfold d,twoExtra;lia).
 assert (Price:(2^pK ka<=1280*Yq ka i (2+d))%Z).
 { rewrite <-Ei in Bad,Lg. refine (lin3f01_enter.cross_fail _ _ _ K _ Ex Bad).
   apply (lin3e308_test.four_valid _ _ _ Lg). lia. }
 assert (Cap:(capK ka<=tokJ ka i (d+1))%Z).
 { destruct Gt as (_ & _ & _ & (En & _)).
   replace i with (indexO o Q+8+6) by (unfold j,nextEight in Ei;lia).
   exact (proj2 (enable_down _ _ _ (d+1) K En ltac:(unfold d,twoExtra;lia))). }
 pose proof (big_gap ka _ (carry_token _ _ _ _ _ K Gt Cd)) as Pay.
 destruct (carried_token ka _ _ s0 m0 K Gt Cd) as ((Tlo & Thi) & Tm).
 assert (Eg:Z.of_N g=(Z.of_N (bigToken s0 m0)-2)%Z).
 { unfold g. rewrite N2Z.inj_sub;[reflexivity|]. unfold bigToken. lia. }
 rewrite <-Eg in Tlo,Thi,Tm.
 assert (Rg:lin3e105_skel.rN g=3).
 { unfold lin3e105_skel.rN. apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod. exact Tm. }
 destruct (room_token ka i d g K D1 Ex Price ltac:(lia)) as (Room & Lr).
 destruct (stop_series_room o n k d g A4 X N D1 Ex Price Room Cap Pay) as (Ser & _ & Sm).
 specialize (Sm Td). fold ka m a i u in Ser,Sm,Pay.
 pose proof (count_smallO o n) as Cs. fold m ka in Cs.
 destruct (rt_bit RT) as (X1 & Xf). destruct (rt_res RT) as (R0 & R1).
 pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tag. fold ka m in Sz,Tag.
 apply (rt_open RT);[exact A4|exact X|exact N|]. fold ka. intros d0 D0.
 unfold oneFront. fold m u. set (b:=lastSide (rt_f RT) u).
 destruct (head_test o n k d).
 - destruct Ser as (Ser & T14).
   destruct (lin3xm9_core.lean_rest ka i d g K Lr T14) as (Gl & Gr). rewrite Rg in Gr.
   destruct (lean_close (rt_r RT) ka (rt_x RT) (rt_f RT) (rt_w RT) _ u d _ _ d0 X1 Xf R0 R1 K Ser
     ltac:(lia) ltac:(lia) ltac:(lia) Sz ltac:(split;[exact Lr|eapply Z.le_trans;[exact Gl|clear - Thi;lia]]) Gr D0)
     as (w & obj & len & e & Step & W & _ & _ & M & Eq). fold b in W,M.
   exists obj,len,e. split;[exact Step|]. split;[|exact (Eq R)].
   exists 3. split;[reflexivity|].
   replace w with (oneW RT u d+extra (rt_x RT) (if b then FV else FE)) in M
     by (unfold oneW;fold ka m;destruct b;cbn [extra];clear - Sz Tag W X1;lia).
   destruct b;exact M.
 - destruct Ser as (_ & Ser). pose proof (proj1 (proj1 (last_gap ka K))) as Glo.
   destruct (lin3xs8_wcore.wide_readX (rt_r RT) ka (rt_x RT) (rt_f RT) (rt_w RT) _ u d g _ d0 X1 Xf R0 R1 K Ser
     ltac:(lia) ltac:(lia) ltac:(lia) Sz ltac:(clear - Glo Pay Thi;lia) D0) as (c & obj & len & e & Step & Cc & M & Eq).
   fold b in Cc,M. rewrite Rg in Cc.
   exists obj,len,e. split;[exact Step|]. split;[|exact (Eq R)]. exists c. split.
   + destruct b;discriminate.
   + destruct b;exact M.
Qed.
Lemma width_entered o n (RT:Route o n) w fr M R dst :
 rt_r RT=8%Z -> rt_x RT=1 ->
 metAt M (S n) (atWidth RT w fr) (lin3b2_rle.den R) dst ->
 exists c,(fr=FV -> c=3) /\ enteredF M (S n) fr (w+slack fr) c R dst.
Proof.
 intros Er Ex (e & W & G & p & (c & Cc & Me) & Rest). rewrite Er,Ex in Me.
 exists c. split;[exact Cc|]. exists e,W,G,p. split;[destruct fr;exact Me|exact Rest].
Qed.
End lin3xu5_route.

Module lin3xt6_reg.
(* A pinch or fold reads a head digit 1 with residue bound 8. *)
Import Individual62 lin3xt6_core lin3xt6_route.
Record RegRoute {o} n (RT:Route o n) (M:Z) : Prop := mkReg {
 rg_r : rt_r RT=8%Z; rg_x : rt_x RT=1;
 rg_land : forall h a t g R Q Rr,rt_land RT h a t g R Q Rr -> metLand o n M h a t g R Q Rr }.
Lemma reg_pinch n Ev Two : RegRoute n (route_odd n Ev Two) (wP n).
Proof. split;[reflexivity|reflexivity|intros;assumption]. Qed.
Lemma reg_fold {o} n Ev One : RegRoute n (route_even o n Ev One) (wF n).
Proof. split;[reflexivity|reflexivity|intros;assumption]. Qed.
(* A full fourth merge always makes two root visits. Keep the actual
   landing and its reading together so the child can start from that
   tape and the other routes can continue with the same meter. *)
Import lin3r_rules lin3b2_rle lin3e221_loop lin3e137_cnt lin3e36_resK lin3e368_origin
 lin3h05_origin lin3e227_relay lin3h94_tail lin3e223_place lin3e709_walk lin3xu5_route
 lin3xh4_ser lin3xs8_wroute lin3e35_kap lin3e705_end lin3e36_res lin3e96_ind.
Definition reaches {o n} (RT:Route o n) Q T c :=
 exists h a t g R dst,c -[tm]->* dst /\
 firstIndex o h=i0K (level n)+a /\ 2*h+4<=cntA (S n) o /\
 tailAtO o n (Lres (S n)) h a t g R dst /\ rt_land RT h a t g R Q T.
Definition fullEnd {o n} (RT:Route o n) h t T c :=
 reaches RT (wideP RT (turnsLeftO o (S n) h) t) T c.
Theorem full_pass o n (RT:Route o n) q R T c :
 let k:=level n in let m:=S n in let p:=pairsO o q in
 let d:=twoExtra (S (S (countO o q))) in let h:=S (S (S (S p))) in
 first_dateO o k<=q -> 2*p+24<=cntA m o ->
 fitsK k (pairBase k o p+10) -> lin3xs8_full.mergeFull k (nextEight (indexO o q+8)) d ->
 lin3i39_tail.beforeShiftO o n q (den R 0inf) c ->
 lin3e672_lean.walks (upperP k) (atDateO o k (S q)) [] R [] T ->
 fullEnd RT h (S (S d)) T c.
Proof.
 intros k m p d h FD Room Fit Bd Start Act.
 assert (N:2*p+12<=cntA m o) by lia.
 destruct (lin3v20_arrive.stop_arrival o n q R lin3e787_stop.MergeFour c ltac:(unfold lin3e223_cycle.fourMore;fold p m;lia) Fit
   (proj1 Bd) (proj1 (proj1 (proj1 Bd))) Start) as (mid & Rise & Site & _).
 destruct (lin3xs8_ftail.tail_fullO o n q R R T [] [] mid FD N Fit Bd Site eq_refl Act)
   as (g & src & Run & Pay & Cap & At).
 destruct Bd as ((_ & _ & _ & En & No) & _).
 destruct (merge_series o n q true FD N En No) as ((A4 & Xa & _) & _ & Trail).
 destruct (Trail g Pay) as (Ser & Sm).
 pose proof (lin3e700_space.space_turnsO o m p h Room ltac:(unfold h;lia)) as U.
 assert (H:2*h+4<=cntA m o) by (unfold h;lia).
 exists h,(trailIndexO k o h),(S (S d)),g,T,src. split;[exact (progress_evstep _ _ _ (progress_trans _ _ _ _ Rise Run))|].
 split;[exact Xa|]. split;[exact H|]. split;[exact At|].
 exact (wide_route o n RT h _ (S (S d)) g T A4 Xa H ltac:(lia) Sm U Ser Pay Cap).
Qed.
Lemma meter_read {o n} (RT:Route o n) M w fr (P:lin3e93_sweep.sst->Prop) T c :
 RegRoute n RT M -> (forall s,P s -> atWidth RT w fr s) -> reaches RT P T c ->
 exists dst b,c -[tm]->+ dst /\ (fr=lin3f27_link.FV -> b=3) /\
   lin3x03_tape.enteredF M (S n) fr (w+lin3x03_tape.slack fr) b T dst.
Proof.
 intros [Er Ex Land] Out (h & a & t & g & R & mid & Path & _ & _ & At & Read).
 destruct (Land _ _ _ _ _ _ _ Read mid At) as (dst & Move & Hit).
 destruct (width_entered o n RT _ _ _ _ _ Er Ex (lin3i03_meter.met_weaken _ _ _ _ _ _ Out Hit)) as (b & C & En).
 exists dst,b. exact (conj (evstep_progress_trans _ _ _ _ Path Move) (conj C En)).
Qed.
Lemma wide_front {o n} (RT:Route o n) u t s :
 wideP RT u t s -> atWidth RT (oneW RT u t) (lin3i39_rows.entryFront (lastSide (rt_f RT) u)) s.
Proof.
 intros (b & M). exists b. unfold wideW,oneW in *. destruct (lastSide (rt_f RT) u);
   split;try discriminate;cbn [extra lin3i39_rows.entryFront] in *;
   try rewrite Nat.add_0_r in M;try rewrite Nat.add_0_r;exact M.
Qed.
End lin3xt6_reg.

Module lin3xs4_stop.
(* A regular stop reaches date j, either q or q+1. The saved word
   always ends at j, including the new marker in the second case. *)
Import lin3e659_bound lin3e257_measured lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e699_guard lin3e223_place lin3e83_law lin3e35_kap lin3e705_end
 lin3e787_stop lin3e504_hist lin3e91_chain lin3e700_space lin3e712_rest lin3e93_sweep.
Local Opaque wideMarker upperP lastTurn previousGaps.
Definition siteR n := lin3e787_shift.beforeShift n (lastTurn (level n)).
Import lin3e716_iter.
Definition stopAt n i j : Prop :=
 let k:=level n in let q:=lastTurn k in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 q<=j<=S q /\ lin3f27_link.feeBound d r j /\
 exists M fr w,fr<>lin3f27_link.FV /\ lin3v14_face.capF n i M /\
 lin3w11_size.available (lin3e41_tow.dP (lin3e584_row.profile k i)) (upperP k) q (lin3e671_law.rootDate k) i w /\
 forall u m B c,u<=q -> siteR n (rearAfter d r u m (S (q-u)) B) c ->
 exists mid,c -[tm]->+ mid /\ lin3i03_meter.metAt M (S n)
  (lin3i47_metfront.frontR 9 (upperP k) fr (w+wideMarker d r j)) (den (rearAfter d r u m (S (j-u)) B)) mid.
(* From the site to the trail, for any rear. *)
Import lin3e368_origin lin3e787_site.
Import lin3xt6_three.
(* A pair farther down the trail takes one turn away. That turn
   costs PK+3, exactly the width restored by the pair. Thus every
   short stop has the first width, possibly with one extra cell. *)
Import lin3xt6_core lin3xt6_route lin3xt6_reg lin3xs8_wcore lin3xs8_wroute lin3i03_meter lin3e36_res lin3e709_walk lin3e456_mar
 lin3xu5_route lin3x03_tape lin3e137_cnt.
Import lin3h94_tail lin3h05_origin lin3e227_relay lin3e96_ind.
(* The register's width is measured at the first pair. At either
   origin the first pair determines the reference width. *)
Definition widthAt {o n} (RT:Route o n) q :=
 oneW RT (turnsLeftO o (S n) (pairsO o q)) (twoExtra (S (S (countO o q)))).
Definition lands {o n} (RT:Route o n) q Q : Prop :=
 forall rear src,lin3i39_tail.beforeShiftO o n q (den rear 0inf) src -> reaches RT Q rear src.
Definition passAt {o n} (RT:Route o n) q : Prop :=
 exists fr e (Q:sst->Prop),e<=1 /\ (forall s,Q s -> atWidth RT (widthAt RT q+e) fr s) /\ lands RT q Q.
Definition shortPass n (RT:Route false n) := passAt RT (lastTurn (level n)).
Section Pass.
Variables (o:bool) (n q:nat) (RT:Route o n).
Local Notation k := (level n).
Local Notation h := (pairsO o q).
Local Notation j := (nextEight (indexO o q+8)).
Local Notation d := (twoExtra (S (S (countO o q)))).
Hypothesis FD : first_dateO o k<=q.
Hypothesis Space : 2*h+24<=cntA (S n) o.
Hypothesis Fit : lin3e36_resK.fitsK k (pairBase k o h+10).

Theorem first_pass : stopSpec k j d CrossOne -> passAt RT q.
Proof.
 intro St. set (fr:=oneFront o n (rt_f RT) h d).
 exists fr,0,(atWidth RT (widthAt RT q) fr).
 split;[lia|]. split;[rewrite Nat.add_0_r;auto|].
 intros rear src Start.
 assert (Count:2*pairsO o (S q)<=cntA (S n) o) by (unfold pairsO in *;lia).
 destruct (lin3x75_tail.tail_oneO_any o n q rear src FD Count Fit St Start) as (s & x & mid & Run & Gt & Cd & At).
 pose proof (one_route o n RT q s x rear FD Count Gt Cd St (space_turnsO o (S n) h h Space ltac:(lia))) as Read.
 destruct (slot_indexO k o h (lin3h07_shift.shift_index o k q FD)) as (_ & X & _).
 do 6 eexists. split;[exact Run|]. split;[exact X|]. split;[|exact (conj At Read)]. lia.
Qed.

Theorem older_pass mode : stopSpec k j d mode ->
 mode=CrossThree \/ mode=MergeTwo /\ (15*lin3e701_range.deficit k (j+2) (2+S d)<=352*4^Z.of_nat (PK k))%Z ->
 passAt RT q.
Proof.
 intros Test Kind.
 destruct (older_read o n q RT mode FD Space Fit Test Kind) as (Xa & N & b & _ & Site).
 set (u:=turnsLeftO o (S n) (S (S h))).
 set (fr:=if b then lin3f27_link.FV else lin3f27_link.F1).
 exists fr,(if b then 0 else 1),(behindP RT u (S d) b 3).
 split;[destruct b;lia|]. split.
 - intros s M. exists 3. split;[reflexivity|].
   assert (Turns:turnsLeftO o (S n) h=u+2).
   { apply (turns_gap o (S n) h (S (S h)) 2);lia. }
   pose proof (rt_size RT) as Size. pose proof (rt_tag RT) as Tag. pose proof (proj1 (rt_bit RT)) as X.
   assert (W:widthAt RT q+(if b then 0 else 1)+extra (rt_x RT) fr =
     rt_w RT+u*(PK k+3)+S d-(tailSeedO o (S n)+1)+(2*PK k+3)+3+(if b then 1-rt_x RT else 0)).
   { unfold widthAt,oneW,fr. rewrite Turns,Nat.mul_add_distr_r.
     clear - Size Tag X. destruct b;cbn [extra];lia. }
   rewrite W. unfold fr. destruct b;exact M.
 - intros rear src Start. destruct (Site rear src Start) as (R & dst & Run & At & Read).
   do 6 eexists. split;[exact (progress_evstep _ _ _ Run)|].
   exact (conj Xa (conj N (conj At Read))).
Qed.
End Pass.

Lemma ordinary_width n (RT:Route false n) q :
 widthAt RT q=oneW RT (turnsLeft (S n) (18+4*q)) (3+2*(q+2)).
Proof. unfold widthAt. rewrite (proj2 (ordinary_date q)). reflexivity. Qed.

(* The reference pair belongs to the last date reached. A further
   root visit consumes all the room for a possible extra cell. *)
Definition finalVisit n j :=
 let k:=level n in let q:=lastTurn k in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 q<=j<=S q /\ lin3f27_link.feeBound d r j /\
 forall RT:Route false n,exists fr e (Q:sst->Prop),
  e<=1 /\ 2*j+e<=2*q+2 /\ (fr=lin3f27_link.FV -> 0<wideMarker d r j) /\
  (forall s,Q s -> atWidth RT (widthAt RT j+e) fr s) /\
  forall u m B src,u<=q -> siteR n (rearAfter d r u m (S (q-u)) B) src ->
  reaches RT Q (trailRuns (previousGaps k j) (rearAfter d r u m (S (j-u)) B)) src.
Theorem regular_pass n0 i j : let n:=S n0 in let k:=level n in let q:=lastTurn k in
 k=i+6 -> k mod 4=2 \/ k mod 4=3 -> finalVisit n j -> stopAt n i j.
Proof.
 intros n k q Kz R (Date & Fee & Pass).
 assert (Reg:exists (RT:Route false n) M,RegRoute n RT M /\ lin3v14_face.capF n i M).
 { destruct R as [M2|M3].
   - destruct (lin3i05_law.two_left n M2) as (Ev & Tw).
     exists (route_odd n Ev Tw),(wP n). split;[apply reg_pinch|exact (lin3ex4_pass.cap_pinch n0 i M2)].
   - destruct (lin3i16_three.three_left n M3) as (Ev & Tw).
     exists (route_even false n Ev Tw),(wF n). split;[apply reg_fold|exact (lin3ex4_pass.cap_fold n0 i M3)]. }
 destruct Reg as (RT & M & RG & Cap).
 destruct (Pass RT) as (fr & e & P & E & T & Pos & Out & Run).
 fold n k q in Date,T. rewrite ordinary_width in Out.
 set (w:=oneW RT (turnsLeft (S n) (18+4*j)) (3+2*(j+2))+e) in *.
 (* The route already bounds the initial register and head charge.
    Apply the common height budget once and pass it to the reader. *)
 pose proof (rt_size RT) as Size. pose proof (rt_tag RT) as Tag. fold k in Size.
 pose proof (proj2 (lin3w11_size.regular n i (18+4*j) Kz ltac:(fold k q;lia)) w) as Win.
 cbv zeta in Win. fold k q in Win. specialize (Win ltac:(unfold w,oneW;fold k;clear - Size Tag T;lia)).
 assert (Big:64<=w).
 { pose proof (lin3e699_bound.root_before_stop k ltac:(lia)) as Before.
   unfold w,oneW. clear - Before Size Tag Date. lia. }
 split;[exact Date|]. split;[exact Fee|]. exists M,(settle fr),w.
 split;[destruct fr;discriminate|]. split;[exact Cap|]. split;[exact Win|].
 intros u m B src U Site.
 destruct (meter_read RT M _ _ P _ src RG Out (Run u m B src U Site)) as (dst & c & Move & C & En).
 refine (lin3v08_fold.read_gaps n j M fr c _ _ src dst ltac:(lia) Big _ _ Move En).
 - pose proof (lin3v05_step.limit_top k i Kz) as Lim. change (lin3e20_zone.Pnx (PK k)) with (upperP k) in Lim.
   pose proof (lin3v06_grow.wide_le (lowD k 3) (lin3e504_hist.due k 0) j) as Mk.
   pose proof (proj1 (proj2 Win)) as Bnd. fold k q. clear - Bnd Lim Date Mk.
   pose proof (Nat.Div0.mul_div_le j 2). lia.
 - intro V. exact (conj (C V) (Pos V)).
Qed.
End lin3xs4_stop.

Module lin3xt2_prod.
Import lin3e659_bound lin3e257_measured lin3e41_tow lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e699_guard lin3e671_law lin3e223_place lin3e35_kap lin3e504_hist
 lin3e716_iter.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation FV := lin3f27_link.FV.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation limit := lin3e714_train.limit.
Local Notation siteR := lin3xs4_stop.siteR.
Local Opaque rootDate rearAfter upperP lastTurn.
Record rootG := mkG { gU:nat; gH:nat; gB:list run->list run; gF:lin3f27_link.front }.
Section Product.
Variable (n0:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Local Notation d := (lowD k 3).
Local Notation r := (lin3e504_hist.due k 0).
Local Notation P := (upperP k).
Definition rearG (R:rootG) (B:list run) : list run := rearAfter d r (gU R) (gH R) (S (q-gU R)) (gB R B).
Definition walkB (R:rootG) : nat := (S (S q)-C)*(P+3)+gU R+3*P+12.
Definition WalkG (R:rootG) : Prop :=
 C<=gU R<=S C /\
 forall j,q<=j<=S q -> lin3f27_link.feeBound d r j ->
 forall fr y s,fr<>FV -> Pnx P+39<=y -> y+walkB R+P+6<=limit P ->
 lin3i47_metfront.frontR 9 P fr (y+wideMarker d r j) s ->
 exists o l e y',lin3i03_meter.StepM s o l e /\ lin3i42_link.stateG 10 (Pnx P) (gF R,3) y' e /\
 y<=y'+1 /\ y'<=y+walkB R /\ y+(S (j-gU R))*(P+3)<=y'+1 /\
 forall X,den (rearAfter d r (gU R) (gH R) (S (j-gU R)) (gB R X)) 0inf=o (den X 0inf).
(* The same root works at both possible return dates. Starting at C+1
   leaves the cost of one more pass available for the bottom word. *)
Theorem walk_seed u h B f gr :
 6<=k -> 2*(8*k+64)<=C -> u=C /\ gr<=3*P+10 \/ u=S C /\ gr<=4*P+13 ->
 h<=u -> lin3v13_root.ready k u h ->
 (forall y s,Pnx P+36<=y -> y+4*P+13<=limit P -> lin3v13_scan.endsAt 9 P y s ->
  exists o l e,lin3i03_meter.StepM s o l e /\ lin3i42_link.stateG 10 (Pnx P) (f,3) (y+gr) e /\
  forall X,den (B X) 0inf=o (den X 0inf)) ->
 WalkG (mkG u h B f).
Proof.
 intros K Big Cs Hh (Tags & Keep) Rd. pose proof (proj1 (lin3f18_sweep.root_before k K)) as Late.
 assert (U:C<=u<=S C) by lia. split;[exact U|].
 unfold walkB. cbn [gU gH gB gF]. intros j J Last fr y s Nf Lo Hi (b & Fs).
 destruct (lin3xf5_scan.root_through k r u h (S j) ltac:(lia) ltac:(lia) ltac:(lia)
   (lin3e735_plain.plain_root false k (lin3r_rules.le_4_6 _ K)) Keep Tags ltac:(replace (S j-1) with j by lia;exact Last)) as (Ok & Gd & _).
 replace (S j-u) with (S (j-u)) in Gd by lia.
 replace (wideMarker d r j) with (savedCount d r u h (S (j-u))) in Fs by
   (unfold savedCount;replace (u+(j-u)) with j by lia;reflexivity).
 set (t:=S (j-u)) in *. assert (Hp:P<=Pnx P /\ 40<=Pnx P)
   by (pose proof (eq_refl:P=Pnx (PK k)) as Pe;unfold Pnx in *;lia).
 pose proof (Nat.mul_le_mono_r t (S (S q)-C) (P+3) ltac:(lia)) as W0.
 assert (W:t*(P+3)+h+gr<=(S (S q)-C)*(P+3)+u+3*P+12).
 { destruct Cs as [(E & G)|(E & G)].
   - lia.
   - pose proof (Nat.mul_le_mono_r (S t) (S (S q)-C) (P+3) ltac:(lia)) as B1.
     rewrite Nat.mul_succ_l in B1. lia. }
 destruct (lin3v13_scan.rewind_read d r u h t 9 fr y b s B gr (lin3i42_link.stateG 10 (Pnx P) (f,3))
   ltac:(lia) ltac:(unfold lin3f10_guard.rOK;lia) Ok Nf Gd ltac:(lia) ltac:(change (dP d) with P;lia) Fs)
   as (o & l & e & y' & Run & M & W1 & W2 & D).
 { change (dP d) with P. intros e En.
   exact (lin3v13_scan.at_size _ _ _ _ _ (Rd (y+t*(P+3)+h) e ltac:(lia) ltac:(lia) En)). }
 change (dP d) with P in W1,W2. exists o,l,e,y'.
 split;[exact Run|]. split;[exact M|]. split;[lia|]. split;[lia|]. split;[lia|exact D].
Qed.

End Product.
End lin3xt2_prod.

Module lin3xt2_site.
(* After any placement the remaining visits and the stop depend
   only on the start date, the number of markers and the actual rear. *)
Import lin3e221_loop lin3r_rules lin3e504_hist lin3e257_measured lin3e671_law lin3e669_entry lin3e259_index lin3e716_rear lin3e716_iter lin3e700_space
 lin3e699_guard lin3e699_bound lin3e787_shift lin3e787_stop lin3e787_site.
Local Notation rootDate := lin3e671_law.rootDate.
Local Opaque lin3h15_e504_hist.due rootDate lastTurn rearAfter beforeShift.
Theorem kept_site n u m B R z c :
 let k:=level n in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 6<=k -> rootDate k<=u<=S (rootDate k) -> lin3v13_root.ready k u m ->
 onRoot n R u z c -> kept d r u m R z B ->
 exists dst,c -[tm]->+ dst /\ lin3xs4_stop.siteR n (rearAfter d r u m (S (lastTurn k-u)) B) dst.
Proof.
 intros k d r K Range [_ Ready] At Old.
 pose proof (root_margin10 k K).
 destruct (visits_to_shift n u m B R z c K ltac:(fold k;lia) Ready At Old) as (mid & Run & Sh).
 exists mid. exact (conj Run Sh).
Qed.
End lin3xt2_site.

Module lin3xu3_back.
Import Individual62 lin3e20_zone lin3e105_skel lin3e93_sweep lin3e774_residue.
Lemma value_zero d r C : lin3e41_tow.LvD d -> lin3e573_order.valueAt d r C 0=lin3e570_row.rowIn d r C.
Proof. intro D. unfold lin3e573_order.valueAt,lin3e530_ledger.passAt. rewrite lin3e567_order.marker_zero by exact (proj1 (proj2 D)). reflexivity. Qed.
(* a fee that holds the frozen child word with room to spare: true of every fee without an older word behind it *)
Local Opaque p4 lin3e573_order.valueAt.
Definition fullFee P (g:N) : Prop := (446*(scale P*scale P)<=Z.of_N g<=64*p4 (Pnx P))%Z /\ rN g=3.
End lin3xu3_back.

Module lin3xv7_root.
(* The numbers of the root and of its ladder tape on rung j, and the terms of a reading: readP h mg P B f gr, readX (the same at a level), slotPrice, endF, endG. *)
Import Individual62 lin3r_rules lin3b2_rle lin3e20_zone lin3e35_kap lin3e223_place lin3e671_law lin3e714_train lin3b1_jump lin3e9_inv lin3e259_index
 lin3e774_residue.
Local Open Scope list_scope. Local Open Scope nat_scope.
Local Notation F1 := lin3f27_link.F1.
Local Notation contact := lin3x05_guard.contact.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation rN := lin3e105_skel.rN.
Local Opaque rootDate lin3e93_sweep.p4.
Local Opaque upperP.
Lemma p4_scale P : (p4 P=scale P)%Z. Proof. rewrite lin3e93_sweep.p4_eq. reflexivity. Qed.

(* readP x mg P B f gr : the register (digit x) in front of the rear B at the place P leaves it with front f and size + gr. x = 1 is the register of pinch, fold and line, x = 0 the child's. *)
Local Notation digit := lin3xu3_core.digit.
(* The entrance fixes the exact growth. The exit and the tape
   behind the register do not depend on how the register arrived. *)
Definition readAt side x mg P (B:list run->list run) f gr : Prop :=
 forall y s,Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P ->
 lin3xx3_fit.entryB side x mg P y s ->
 exists o l e,lin3i03_meter.StepM s o l e /\
   lin3xu3_core.at0 x (mg+1) (Pnx P) f (y+gr) e /\ forall X,den (B X) 0inf=o (den X 0inf).
Definition readP := readAt false.
Definition readX x mg k := readP x mg (upperP k).
Lemma rok_nine : lin3f10_guard.rOK 9 /\ lin3f10_guard.rOK (9+1).
Proof. unfold lin3f10_guard.rOK. lia. Qed.
(* Both the root and the upper rows use the prices u and v at
   the two dates immediately before the visit. A single word
   only needs a full fee. *)
Definition slotPrice P (u v:Z) (g:N) (b:option N) : Prop := match b with
 | None => lin3xu3_back.fullFee P g
 | Some gf => g=lin3e271_full.train_cost P u v /\
     lin3e722_price.earlyPrice P u /\ lin3e722_price.earlyPrice P v /\ lin3h97_link.pairOK P g gf end.
Lemma end_fit P g b {u v} : lin3e38_sz.RegSz P -> slotPrice P u v g b -> (p4 P<=Z.of_N g<=64*p4 (Pnx P))%Z /\ lin3xt2_read.wordAt P (rN g) b.
Proof.
 intro R. pose proof (lin3e38_sz.A_big P R) as Bg. destruct b as [gf|];cbn [slotPrice lin3xt2_read.wordAt].
 - intros (_ & _ & _ & (((Ya & Yb) & Yr) & W)). split;[lia|exact (conj Yr W)].
 - intros ((Fl & Fu) & Fr). split;[|exact Fr]. split;[|exact Fu]. rewrite (p4_scale P). change (4^Z.of_nat P)%Z with (scale P) in Bg. clear - Bg Fl;nia.
Qed.
(* The same fee occurs at an odd date of the root and an even
   date of an ordinary row. In either case it also pays for the turn. *)
Lemma end_enough P g b {u v} : lin3e38_sz.RegSz P -> slotPrice P u v g b -> lin3e776_enough.enoughSlot P g.
Proof.
 intro R. destruct b as [gf|].
 - intros (-> & U & V & _). exact (lin3e776_enough.fee_enough P u v R (proj1 U) (proj1 V)).
 - intros ((Fl & _) & _). unfold lin3e776_enough.enoughSlot.
   pose proof (lin3e38_sz.n_A P R). pose proof (lin3e38_sz.A_big P R).
   unfold lin3e774_residue.scale in *. nia.
Qed.
Lemma held_end P G a : lin3e38_sz.RegSz P -> lin3e288_reserve.rich P G -> (0<=a)%Z ->
 let g:=lin3e288_reserve.hold P G a in
 (Z.of_N g<=64*p4 (Pnx P))%Z -> rN g=3 -> lin3xu3_back.fullFee P g.
Proof.
 intros R Rich Pos g Up Fr. split;[split;[|exact Up]|exact Fr].
 pose proof (lin3xu3_num.hold_big P G a R Rich Pos). unfold g. nia.
Qed.
Definition endF (b:option N) : lin3f27_link.front := match b with None => F1 | Some _ => lin3f27_link.FV end.
Definition endG x P (b:option N) : nat := match b with None => 2*P+(6+x) | Some _ => 4*P+13 end.
Definition slotGain (side:bool) x P b :=
 if side then endG x P b-x else endG x P b.
Definition slotReads x mg P b B := forall side,
 readAt side x mg P B (endF b) (slotGain side x P b).
(* The root uses the exact size. A row only needs an upper bound. *)
Definition rowRead side x P mg f B :=
 lin3xu3_core.readG (lin3xx3_fit.entryB side x mg P) x (4*P+13) (4*P+13) P mg f B.
Lemma read_bound x mg P B b : x<=1 -> slotReads x mg P b B ->
 forall side,rowRead side x P mg (endF b) B.
Proof.
 intros H R side. apply (lin3xu3_core.exact_read _ x (slotGain side x P b)).
 - destruct side,b;cbn [slotGain endG];lia.
 - exact (R side).
Qed.
End lin3xv7_root.

Module lin3e768_prior.
Import lin3e41_tow lin3e42_fast lin3e570_row lin3e525_tick lin3e288_reserve lin3e230_cost lin3e288_class lin3e565_seed lin3e570_block lin3e565_tail
 lin3e729_caller lin3e583_block lin3e549_fee lin3e566_stream lin3e566_core lin3e570_slots.
Local Opaque rowPrice rowGap feeAt.
Definition threePaid d r h :=
 forall u,localDate (S h)<=u<localDate (S h)+3 -> rowFund d r u.
Lemma extend_ready d r h :
 let u:=localDate (S h) in
 RegA (dP d) -> routePaid d r h -> threePaid d r h ->
 (0<=rowPrice d r (u+3))%Z ->
 rowReady d r h /\ (0<=thirdGap (dP d) (savedAt d r u (rowGap d r h)))%Z.
Proof.
 intros u R A F X. pose proof (route_lv _ _ _ A) as D.
 pose proof (proj1 (proj2 D)) as L.
 pose proof (route_rich _ _ _ R A) as G.
 unfold threePaid in F. fold u in F.
 pose proof (proj1 (price_bounds _ _ _ (F u ltac:(lia)))) as P0.
 pose proof (price_bounds _ _ _ (F (S u) ltac:(lia))) as P1.
 pose proof (proj1 (price_bounds _ _ _ (F (S (S u)) ltac:(lia)))) as P2.
 split.
 - split;[exact D|]. split;[exact R|]. split;[exact (route_prices _ _ _ A)|].
   rewrite <-step_core by exact L. split;[|exact G].
   destruct (row_diagonal d r (S h) L) as (B & C & E & H).
   unfold payable4. cbv zeta. rewrite <-B,<-C,<-E,<-H.
   exact (conj P0 (conj P1 (conj P2 X))).
 - unfold savedAt. apply rich_gap;[exact R|exact G|exact P0|].
   pose proof (max_width _ D). lia.
Qed.
Lemma date_three h : thirdDate h=localDate (S h).
Proof. unfold thirdDate,localDate. lia. Qed.
Lemma phase_three d r y :
 let h:=thirdLength y in let u:=thirdDate h in
 y=u+3 ->
 returnFields d r y=((u+3)/2,sixGap (dP d),Some (feeAt d r u),Some (savedAt d r u (rowGap d r h))).
Proof.
 intros h u H. unfold returnFields. cbv zeta. fold h u.
 replace (y-u) with 3 by lia. apply odd_slots.
 unfold u,thirdDate. rewrite Nat.add_mod by lia.
 replace (4*h) with (2*h*2) by lia. rewrite Nat.mod_mul by lia. reflexivity.
Qed.
End lin3e768_prior.

Module lin3xt2_even.
(* The middle fee is far above KR + toll. *)
Import Individual62 lin3r_rules lin3e9_unit lin3e35_kap lin3e227_upper.
Lemma middle_big P v : lin3e42_fast.RegA P -> lin3e722_price.earlyPrice P v -> (KR P+tollL P<=Z.of_N (lin3e735_fee.middleFee P v))%Z.
Proof.
 intros R (B & _). pose proof (proj1 R) as L.
 pose proof (proj1 (lin3e722_place.gain_band P v R B)).
 pose proof (lin3e38_sz.L_A _ L). unfold tollL,lin3e735_fee.middleFee.
 rewrite Z2N.id by lia. rewrite (lin3e38_sz.KR_R _ L) at 1. rewrite (lin3e38_sz.UK_R _ L). lia.
Qed.
End lin3xt2_even.

Module lin3xv4_visit.
(* The visit changes the first gap. The fee, word and upper rows remain intact. *)
Import lin3e41_tow lin3e318_three lin3e323_base lin3e525_tick lin3e570_row lin3e573_order lin3e594_prefix lin3e659_bound lin3e664_prefix lin3e672_lean
 lin3e695_drop lin3e695_turn lin3e716_rear lin3e665_align lin3r_rules lin3b2_rle lin3e20_zone lin3e227_upper lin3e9_unit lin3e695_edge lin3e257_budget
 lin3e594_pass lin3e664_solid.
(* The root and every other row can use the same turn at any marked
   position. Earlier markers land because this one missed the toll. *)
Theorem lean_turn d r u h G a b T :
 let P:=dP d in let x:=valueAt d r u h in
 viable d r -> rapid d -> h<=u ->
 (forall i,i<h -> (dlo d<=valueAt d r u i<=AP P)%Z ->
    lin3e15_ucls.LandG (dcl d) P (Z.to_N (valueAt d r u i))) ->
 lin3e675_drop.dropAt d x (fall d x) -> intact d r u h ->
 lin3xt2_walk.lean_room P x G -> (AP P<x<tollL P)%Z ->
 lin3e716_turn.slotWalk d r u h G a b T
   (trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G (fall d x) a b T)).
Proof.
 intros P x V A U Land Drop Old Room E.
 destruct (landed_prefix d r u h V (before_toll d r u h V A U (proj2 E)) Land) as (Paid & Next).
 exists (afterLean d r u h),(lin3xt2_walk.leanRearG P x G (fall d x) a b T). split.
 - exact (lin3xt2_walk.slot_leanG d r u h (fall d x) G a b T V Room U Old Paid E Drop).
 - split;[exact Next|]. unfold afterLean. cbn [runsZ runsA runsB]. rewrite split_trail. reflexivity.
Qed.
End lin3xv4_visit.

Module lin3xv7_three.
(* The ladder's root part at C = 3 mod 4. The tape is that of C = 1, but the row's older frozen word (size 2P + 3) stands behind, so the pass goes on
   through it and leaves on KV (front FV), growth 4P + 13.
   three_room: the rest of the fee holds the rung's word when the lowered charge A' (= A on rung 0, A - 8 X on rung 1) has 150 A' <= 3999 X. This is so
   on rung 0 up to 399.9 X and for every contact x <= AP on rung 1. *)
Import Individual62 lin3r_rules lin3e9_unit lin3e35_kap lin3b1_jump lin3e35_hcr lin3e227_upper lin3e774_residue lin3e775_bill lin3e775_walk lin3xu2_core
 lin3xu2_seed.
Local Open Scope list_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation F1 := lin3f27_link.F1.
Local Notation bnE := lin3v07_zero.bnE.
Local Opaque tollL AP KR shortCost LpN.
(* the rest of the root's fee f at C = 3 holds the frozen word of rung 0 *)
Theorem three_room P b c y n T : lin3e42_fast.RegA P -> lin3e39_sz.ChSz P -> (P mod 4=0)%nat -> lin3e722_price.earlyPrice P b -> lin3e722_price.earlyPrice P c ->
 150*lin3e772_index.chargeAt P y<=3999*scale P ->
 (n=P -> T=lin3e775_seed.lowStart P y) -> lin3xu9_mark.shortStop P n T ->
 lin3xu3_num.pays P n T (lin3e271_full.train_cost P b c) 1.
Proof.
 intros RA Ch M4 Eb Ec Hi Sk St. pose proof St as (S1 & S2 & S3 & S4 & T4). pose proof (proj1 RA) as R.
 destruct (lin3e722_place.train_band P b c RA M4 Eb Ec) as (Fe & F1 & _). unfold lin3e229_hit.hitCost in Fe.
 set (f:=lin3e271_full.train_cost P b c) in *.
 pose proof (lin3e38_sz.A_big P R) as Bg. pose proof (lin3e38_sz.n_A P R) as NA. pose proof (lin3e38_sz.L_A P R) as LA.
 pose proof (lin3e38_sz.KR_R P R) as KE. pose proof (lin3e38_sz.UK_R P R) as TE. pose proof (lin3e38_lvk.OG_R P R) as OG. pose proof (proj1 R) as P0.
 assert (TE':tollL P=8*Z.of_N (LpN P)-3*Z.of_nat P-4) by exact TE.
 pose proof (lin3xu3_num.need_form P R Ch) as Nd. change (4^Z.of_nat P) with (scale P) in *.
 destruct (lin3xu3_num.back_marks P n T R Ch M4 St) as (_ & Cb & C4 & Cf).
 set (cost:=shortCost (P+(P-n)) n T) in *. set (bn:=Z.of_N (bnE (2*P+2))) in *. set (X:=scale P) in *.
 assert (XX:1000000*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;(clear - Bg X;lia)).
 assert (Key:15*cost<=1533*(X*X)).
 { rewrite Cf. pose proof (scale_pos n) as N0. destruct (Nat.eq_dec n P) as [En|En].
   - pose proof (Sk En) as Tp. subst n. fold X. unfold lin3e775_seed.lowStart in Tp. fold X in Tp.
     assert (B:X*(100*(-T))<=X*(266*X)) by (apply Z.mul_le_mono_nonneg_l;(clear - Bg Hi LA Tp X;lia)). replace (X*(100*(-T))) with (100*(X*(-T))) in B by ring. replace (X*(266*X)) with (266*(X*X)) in B by ring. clear - B Bg C4 Cf LA NA Nd Tp X XX bn cost;lia.
   - assert (S5:4*scale n<=X) by (unfold X;rewrite <-scaleS;unfold scale;apply Z.pow_le_mono_r;clear - S1 En;lia). set (s:=scale n) in *.
     assert (B:s*(-T)<=s*(8*s)) by (apply Z.mul_le_mono_nonneg_l;(clear - N0 S4 s;lia)). replace (s*(8*s)) with (8*(s*s)) in B by ring.
     assert (B2:(4*s)*(4*s)<=X*X) by (apply Z.mul_le_mono_nonneg;(clear - En N0 S1 S3 S5 X s;lia)). replace ((4*s)*(4*s)) with (16*(s*s)) in B2 by ring. clear - B B2 Bg C4 Cf En Hi NA Nd S1 X XX bn cost s;lia. }
 assert (B0:0<=(128*X+1)*b) by (apply Z.mul_nonneg_nonneg;[lia|exact (proj1 Eb)]). pose proof (proj1 Ec) as C0.
 pose proof (N2Z.is_nonneg (bnE (2*P+2))) as Bp. fold bn in Bp.
 assert (Fit:X<=Z.of_N f-4-cost-bn) by (clear - B0 Bg C0 C4 Cf F1 Fe KE Key LA Nd OG P0 S1 S2 TE' X XX bn cost f;lia).
 apply lin3xu3_num.pays_of_room;[lia|exact S1|exact F1|].
 rewrite lin3xv7_root.p4_scale. exact Fit.
Qed.
(* the price band of a rung for a contact in the slot marker *)
End lin3xv7_three.

Module lin3xw3_fall.
(* A register that fell j times, read by the next one.  One statement for every price: the visit has left the labels ls, v and the child (q,n,T) (lin3xu2_core.fallsTo); nothing is asked of the way they were made.
   fallen    : the premises: sizes, the strip j of the price x, the labels at least 4^f + 2, f any floor index (lin3xx3_fit.floorOK)
   fall_facts: the marks fit, the token is 0 mod 4, the bill is at most 274 X^2 and 0 mod 4
   fall_read : the reading at either head digit;   fall_slot : the whole slot with its older word *)
Import Individual62 lin3r_rules lin3b2_rle lin3e20_zone lin3e35_kap lin3e714_train lin3b1_jump lin3e35_hcr lin3e774_residue lin3e775_bill lin3e775_walk
 lin3xu2_core lin3xu2_row.
Local Open Scope list_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation rN := lin3e105_skel.rN.
Local Notation RegSz := lin3e38_sz.RegSz.
Local Notation ChSz := lin3e39_sz.ChSz.
Local Notation limit := lin3e714_train.limit.
Local Opaque lin3e93_sweep.p4 shortCost shortToken LpN.
Definition fallen P f j x ls q n T v : Prop :=
 (RegSz P /\ ChSz P /\ (P mod 4=0)%nat) /\ ((j+f<=P)%nat /\ lin3xx3_fit.floorOK P f) /\
 fallsTo P j x ls q n T v /\ lin3xu9_visit.endSizes P (p4 f+2) (64*p4 (Pnx P)) ls n T v.
Section Fall.
Variables (P f j:nat) (x:Z) (ls:list Z) (q n:nat) (T v:Z).
Hypothesis H : fallen P f j x ls q n T v.
Local Notation marks := (List.map (fun m=>Z.to_N (m-2)) (List.app ls [v])).
Local Notation back g R := (trailRuns (dropped (List.app ls [v]) (shortToken n T)) (shortTape g R q n T)).
Theorem fall_facts :
 length ls=j /\ (1<=n<=P)%nat /\ q=(P-j+(P-n))%nat /\ Forall (lin3xx3_fit.fitF P f) marks /\
 lin3xx3_fit.fitF P f (Z.to_N (shortToken n T-2)) /\ rN (Z.to_N (shortToken n T-2))=0%nat /\
 0<=shortCost (P+(P-n)) n T<=274*(scale P*scale P) /\ shortCost (P+(P-n)) n T mod 4=0 /\
 (n=P -> T=lin3e775_seed.lowStart P (lowered P j x)) /\ lin3xu9_mark.shortStop P n T.
Proof.
 destruct H as ((Rg & Ch & M4) & (J2 & Fo) & (Len & _ & _ & N & Q & _ & Sk) & St & _ & All).
 pose proof (lin3xx3_fit.floor_le P f Fo) as Hf.
 rewrite <-lowered_seed in Sk.
 destruct (lin3xu3_num.back_marks P n T Rg Ch M4 St) as ((R0 & Tk) & Cb & C4 & _).
 split;[exact Len|]. split;[exact N|]. split;[lia|]. split;[|split;[unfold lin3xx3_fit.fitF;lia|split;[exact R0|split;[exact Cb|split;[exact C4|split;[exact Sk|exact St]]]]]].
 rewrite Forall_map. eapply Forall_impl;[|exact All]. intros m Hm. unfold lin3xx3_fit.fitF. cbv beta in Hm. rewrite Z2N.id by (pose proof (lin3f27_link.p4_nonneg f);lia). lia.
Qed.
Local Open Scope nat_scope.
Theorem fall_read (b:bool) x0 mg g r y s :
 (if b then 0 else x0)<=1 -> (Z.of_N g<=64*p4 (Pnx P))%Z -> lin3xu3_num.pays P n T g r ->
 lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y ->
 y+4*P+13<=limit P -> lin3xx3_fit.entryB b x0 mg P y s ->
 exists o l e,lin3i03_meter.StepM s o l e /\
  lin3e714_reserve.margin (mg+1) (p4 (Pnx P)) lin3e93_sweep.K1 (1-x0) (y+2*P+6+(if b then 0 else x0)) r e /\
  forall R,den (back g R) 0inf=o (den R 0inf).
Proof.
 intros X01 Gu Rm R0 R1 Y Lim Fr.
 destruct fall_facts as (Len & N & Q & All & Tk & T0 & _ & _ & _ & _ & _ & Neg & _).
 destruct H as (_ & (J2 & Fo) & _).
 exact (lin3xx3_fit.tape_read b x0 mg P f j (List.app ls [v]) q n T g r y s X01 Fo J2
          ltac:(rewrite length_app;cbn [length];lia) N Q All Tk T0 ltac:(lia) Gu Rm R0 R1 Y ltac:(lia) Fr).
Qed.
(* Starting at F1 saves exactly the leading digit x0. The optional
   older word sees the same register and residue on both paths. *)
Theorem fall_slot x0 mg g b {u w} :
 x0<=1 -> lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) ->
 lin3e42_fast.RegA P -> lin3xv7_root.slotPrice P u w g b ->
 (b<>None -> (150*lin3e772_index.chargeAt P (lowered P j x)<=3999*scale P)%Z) ->
 lin3xv7_root.slotReads x0 mg P b (fun R=>back g (runsB P b R)).
Proof.
 intros X01 R0 R1 RA End Bound. pose proof H as ((Rg & Ch & M4) & _).
 destruct (lin3xv7_root.end_fit P g b Rg End) as ((_ & Gu) & Se).
 destruct fall_facts as (_ & N & _ & _ & _ & _ & Cb & _ & Sk & St).
 pose proof (proj1 Rg) as Big.
 intros side y s Y Lim Fr. set (a:=if side then 0 else x0).
 assert (A:a<=1) by (unfold a;destruct side;lia).
 destruct b as [gf|];unfold lin3xv7_root.slotGain;cbn [lin3xv7_root.endF lin3xv7_root.endG].
 - destruct End as (-> & Eu & Ev & _). destruct Se as (_ & Pb & _ & Rb).
   pose proof (lin3xv7_three.three_room P u w _ n T RA Ch M4 Eu Ev
     (Bound ltac:(discriminate)) Sk St) as Rm.
   destruct (fall_read side x0 mg _ 1 y s A Gu Rm R0 R1 Y Lim Fr)
     as (o1 & l1 & e1 & S1 & M1 & D1).
   assert (R:(1<=mg+1)%Z) by (unfold lin3f10_guard.rOK in R1;lia).
   destruct (lin3xu3_core.lone_word (mg+1) P (1-x0) (y+2*P+6+a) e1 gf
     (Nat.le_sub_l 1 x0) R ltac:(lia) Ch ltac:(lia) ltac:(lia) Pb Rb M1) as (e & It & End).
   do 2 eexists. exists e. split.
   + exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ S1 It).
   + split;[|intro R';rewrite D1,lin3f23_bottom.frozen_rear;reflexivity].
     replace (1-(1-x0)) with x0 in End by lia.
     replace (y+(if side then 4*P+13-x0 else 4*P+13)) with
       (y+2*P+6+a+(1-x0)+(2*P+3)+3) by (unfold a;destruct side;lia).
     exact End.
 - pose proof (lin3xu3_num.rest_ok P n T g Rg Ch (proj2 N) (proj1 (proj1 End)) Se (proj2 Cb)) as Rm.
   destruct (fall_read side x0 mg g 3 y s A Gu Rm R0 R1 Y Lim Fr)
     as (o & l & e & S1 & M1 & D1).
   exists o,l,e. split;[exact S1|]. split;[|exact D1].
   replace (y+(if side then 2*P+(6+x0)-x0 else 2*P+(6+x0))) with
     (y+2*P+6+a) by (unfold a;destruct side;lia).
   exact M1.
Qed.
End Fall.
End lin3xw3_fall.

Module lin3xw4_visit.
(* A row visited deep: the climber passes the slot marker, lands at size P - 1 and falls into the fee.  Any row, no level.
   any_turn : a scan at any marker count leads to the same turn for the root and the middle rows.
     strip S i  : highBack P i  (form index i a variable: (512 - 160/4^(i+1)) X < 15 A <= (512 - 40/4^(i+1)) X)
     whole train: leanBack P i  (15 A > 512 X and the train falls whole after i drops: fellAll)
   The visit asks x >= toll P - toll (P-1) + 9 P + 102, that is x >= 8 X + 9 P + 99.  Below that (AP = 8 X - 3 P - 12 up) the landing at size P - 1 does not exist: `sliver`. *)
Import lin3e41_tow lin3e318_three lin3e525_tick lin3e530_ledger lin3e570_row lin3e573_order lin3e594_prefix lin3e659_bound lin3e664_prefix lin3e672_lean
 lin3e695_drop lin3e695_turn lin3e716_rear lin3e665_align lin3r_rules lin3b2_rle lin3e20_zone lin3e34_tr lin3e227_upper lin3e9_unit lin3e672_budget
 lin3e695_edge lin3e257_budget lin3e729_caller lin3e664_solid.
Local Notation highBack := lin3xu2_row.highBack.
Local Notation leanBack := lin3xu2_row.leanBack.
Local Notation highScan := lin3xu2_row.highScan.
Definition landing P (x:Z) : Prop := (AP P<x<tollL P /\ 9*Z.of_nat P+102<=x-tollL P+tollL (P-1) /\ x-tollL P+tollL (P-1)<=AP (P-1))%Z.
(* ---- any price below the toll: the marker, the scan up to the slot, the turn and the row of visits after it; the two ways past the slot (landing, or price at most AP) are cases *)
Local Transparent valueAt.
Definition scanned (Scan:ldat->Z->list Z->Prop) d r u h :=
 let P:=dP d in let a:=rowIn d r u in let rs:=saved d r u h in
 Scan d a rs /\ lastPaid P a rs=valueAt d r u h /\
 removelast (newL P a rs)=saved d r (S u) h /\ intact d r (S u) h.
(* For a deep turn, the word b goes with the tape below the fee.
   The scan supplies both the new ledger and its intactness. *)
Definition deepWalk d r u h (back:nat->Z->N->list run->list run) g :=
 let P:=dP d in let x:=valueAt d r u h in
 forall b T,lin3e716_turn.slotWalk d r u h (sixGap P) (Some g) b T (back P x g (runsB P b T)).
Section Turn.
Variables (d:ldat) (r:Z) (u h:nat).
Local Notation P := (dP d).
Local Notation a := (rowIn d r u).
Local Notation rs := (saved d r u h).
Local Notation x := (valueAt d r u h).
Lemma any_turn Scan back g :
 scanned Scan d r u h ->
 (forall R,walks P a [(passGaps d r u h++[sixGap P],Some g,None)] R
   [(lin3e11_inv.gapsOf P (removelast (newL P a rs)),None,None)] (back P x g R)) ->
 deepWalk d r u h back g.
Proof.
 intros (_ & _ & RL & New) W b T. rewrite RL in W.
 do 2 eexists. split;[exact (W (runsB P b T))|]. split;[exact New|reflexivity].
Qed.
(* Instantiating a scan at zero reads the slot without consuming it. *)
Lemma seed_row : viable d r -> exists Y,(Z.of_N Y-Z.of_N (lin3e9_unit.bOf (S P) 0)=a)%Z.
Proof.
 intro V. pose proof (lin3e669_align.floor_value d r u 0 V ltac:(lia)) as A0.
 rewrite (lin3xu3_back.value_zero d r u (proj1 V)) in A0.
 pose proof (proj1 (proj2 (proj2 (proj2 (proj1 V))))) as LO.
 exists (Z.to_N (a+Z.of_N (lin3e9_unit.bOf (S P) 0))). rewrite Z2N.id by lia. lia.
Qed.
Lemma high_slot : viable d r -> scanned highScan d r u h -> exists f b G,lin3xu2_core.highSlot P x f b G.
Proof.
 intros V (Sc & LP & _). destruct (seed_row V) as (Y & E).
 destruct (lin3xu2_row.enter_row d a rs 0%N 0%N Y Sc (N.le_0_l _) E) as (_ & f & b & G & _ & _ & Sl & _).
 rewrite LP in Sl. exists f,b,G. exact Sl.
Qed.
Lemma low_slot : viable d r -> scanned lin3xd0_row.shortScan d r u h -> exists e f b,lin3xt9_core.ddSlot P x e f b.
Proof.
 intros V (Sc & LP & _). destruct (seed_row V) as (Y & E).
 destruct (lin3xd0_row.cross_short d a rs 0%N 0%N Y Sc (N.le_0_l _) E) as (_ & f & b & _ & E0 & CD & _).
 rewrite LP in CD. exists (lin3e15_ucls.ue (dcl d)),f,b. exact (conj E0 CD).
Qed.
Hypothesis H2 : 2<=dh d.
Hypothesis W : lin3xu2_seed.windowed P (dh d) x.
Theorem low_walk i g : scanned lin3xd0_row.shortScan d r u h -> dh d+i<P ->
 lin3xu2_core.onStrip P i x -> enoughSlot P g -> deepWalk d r u h (fun P=>lin3xu2_row.cascadeBack P i) g.
Proof.
 intros S0 J On Fee. refine (any_turn _ _ _ S0 _). destruct S0 as (Sc & LP & _). intro R.
 pose proof (lin3xu2_row.cascade_row d a rs g R i Sc H2 J) as G. cbv zeta in G. rewrite LP in G. exact (G W On Fee).
Qed.
Hypothesis High : scanned highScan d r u h.
Theorem strip_walk i g : dh d+S i<P -> lin3xu2_core.onStrip P (S i) x -> enoughSlot P g ->
 deepWalk d r u h (fun P=>highBack P i) g.
Proof.
 intros J On Fee. refine (any_turn _ _ _ High _). destruct High as (Sc & LP & _). intro R.
 pose proof (lin3xu2_row.high_row d a rs g R i Sc H2 J) as G. cbv zeta in G. rewrite LP in G. exact (G W On Fee).
Qed.
Theorem train_walk i g : dh d+S i<P -> (512*lin3e774_residue.scale P<15*lin3e772_index.chargeAt P x)%Z ->
 (let '(_,(q,_,T,_)):=lin3xu2_core.cascadeH P i x in lin3xu2_core.fellAll q T) ->
 deepWalk d r u h (fun P=>leanBack P i) g.
Proof.
 intros J Hi Fell. refine (any_turn _ _ _ High _). destruct High as (Sc & LP & _). intro R.
 pose proof (lin3xu2_row.lean_row d a rs g R i Sc H2 J) as G. cbv zeta in G. rewrite LP in G. exact (G W Hi Fell).
Qed.
End Turn.
Section Any.
Variables (d:ldat) (r:Z) (u:nat).
Local Notation P := (dP d).
Local Notation h := (u/2).
Local Notation x := (valueAt d r u h).
Hypothesis V : viable d r.
Hypothesis Rap : rapid d.
Hypothesis Top : (x<tollL P)%Z.
Lemma half : h<=u. Proof. pose proof (Nat.Div0.mul_div_le u 2). lia. Qed.
Lemma mark_half : wideMarker d r u=h.
Proof.
 destruct (lin3e664_prefix.usable d r u V) as (M & _). destruct (lt_dec (wideMarker d r u) h) as [J|J];[|lia].
 pose proof (proj1 (first_iff d r u V Rap) (or_introl J)) as W. change (tollL P<=x)%Z in W. lia.
Qed.
End Any.
(* The same high contact occurs in the middle rows and at an odd
   root. The root has one more marker, so keep the count explicit. *)
Lemma high_scan d r u h :
 let P:=dP d in let x:=valueAt d r u h in let a:=rowIn d r u in let rs:=saved d r u h in
 viable d r -> rapid d -> h<=u -> lin3e316_wide.wide d -> dh d<=P-1 ->
 (forall i,i<h -> (dlo d<=valueAt d r u i<=AP P)%Z ->
   lin3e15_ucls.LandG (dcl d) P (Z.to_N (valueAt d r u i))) ->
 (x mod lin3e9_inv.mZ (dh d)=dc d)%Z -> landing P x ->
 scanned highScan d r u h.
Proof.
 intros P x a rs V Rap H W Hw Paid Dig ((Pr1 & Pr2) & Lo & Hi).
 pose proof (before_toll d r u h V Rap H Pr2) as Now.
 destruct (lin3e669_scan.scan_prefix d r u h h V H (le_n _) Now Paid) as (Gap & B & Pd & LP & RL & New).
 split;[|exact (conj LP (conj RL New))]. pose proof V as (D & Rg & _).
 pose proof (proj1 Rg) as Big. fold P in Rg,Big.
 pose proof (proj1 (lin3e672_budget.two_landings P Rg)) as AP0.
 pose proof W as (_ & Ud & _). pose proof (lin3e695_drop.digit_bound d W) as Ub.
 assert (Rz:lin3e15_cross.RangeZG (dcl d) (P-1) (x-tollL P+tollL (P-1))).
 { split.
   - unfold lin3e15_ucls.RloG. lia.
   - pose proof (lin3e9_inv.AP_closed (P-1) ltac:(lia)) as A1. pose proof (lin3e17_law.LpN_Z (P-1)) as L1. lia. }
 unfold highScan,lin3xu2_row.highScan. fold a rs P x in LP,RL |- *. rewrite LP,RL.
 split;[exact D|]. split;[exact Rg|]. split;[exact Gap|]. split;[exact B|]. split;[exact Pd|].
 split;[lia|].
 rewrite <-Z.sub_sub_distr.
 refine (lower_landing d x (P-1) W _). unfold leanAt. fold P. split;[lia|exact (conj Hw (conj Dig Rz))].
Qed.
Theorem row_scan d r u :
 let h:=u/2 in viable d r -> rapid d -> durable d r u -> linedUp d -> markedFrom d r u ->
 dh d<=dP d-1 -> landing (dP d) (valueAt d r u h) -> scanned highScan d r u h.
Proof.
 intros h V Rap Long Line Dig Hw Ld.
 exact (high_scan d r u h V Rap (half u) (proj1 Line) Hw
    (fun i I=>Long u i (le_n _) (Nat.lt_le_incl _ _ I)) (Dig u h (le_n _) (le_n _)) Ld).
Qed.
(* A short scan lands inside the slot marker. The turn on strip n
   leaves n+1 markers, a token and the short word of size 2P+3-n. *)
Theorem short_scan d r u : viable d r -> durable d r u -> (valueAt d r u (u/2)<=AP (dP d))%Z ->
 scanned lin3xd0_row.shortScan d r u (u/2).
Proof.
 intros V Long Cap. exact (lin3e669_scan.scan_core d r u (u/2) V (half u)
   (fun i=>Long u i (le_n _)) Cap).
Qed.
End lin3xw4_visit.

Module lin3xw4_num.
(* The numbers of the deep tape on strip S i, i a variable, X = 4^P.
   strip_price : on a positive strip the lowered charge satisfies 15 A <= 382 X.
   high_fallen : the visit leaves a fallen register (lin3xw3_fall.fallen), for any floor f.
   deep_slot   : the lowered charge permits both kinds of fee here. *)
(* the price of a strip, in X *)
Import Individual62 lin3r_rules lin3e20_zone lin3e35_kap lin3e774_residue lin3xu2_core lin3xu2_seed.
Local Open Scope list_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation RegSz := lin3e38_sz.RegSz.
Local Notation ChSz := lin3e39_sz.ChSz.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Opaque lin3e93_sweep.p4.
Lemma strip_price P i x : (S (S i)<=S P)%nat -> onStrip P (S i) x -> 15*chargeAt P (lowered P (S i) x)<=382*scale P.
Proof.
 intros J [_ Hi]. rewrite (raise_last (S i) P ltac:(lia)),Z.add_assoc,<-lowered_seed,scaleS in Hi.
 pose proof (lin3xu9_mark.scale_mono (P-S i) (P-1) ltac:(lia)).
 assert (E:scale P=4*scale (P-1)) by (rewrite <-scaleS;f_equal;lia).
 unfold lin3e775_seed.lowStart in Hi. lia.
Qed.
(* past AP the visit leaves a fallen register, any floor f *)
Theorem high_fallen P f h i x : RegSz P -> ChSz P -> (P mod 4=0)%nat -> (2<=h)%nat -> (h+S i<P)%nat -> (S i+f<=P)%nat -> lin3xx3_fit.floorOK P f ->
 windowed P h x -> (exists a b G,highSlot P x a b G) -> onStrip P (S i) x -> let '(ws,(q,n,T,v)):=cascadeH P i x in lin3xw3_fall.fallen P f (S i) x (sixLabel P::ws) q n T v.
Proof.
 intros Rg Ch M4 H2 J J2 Fo W (a & b & G & Sl') On.
 pose proof (lin3xu9_visit.high_visit P h x a b G i f (Pnx P) Rg H2 J
   (lin3xu9_cast.fam_windowed P h x W) Sl' On ltac:(unfold Pnx;lia)) as Vis.
 destruct (cascadeH P i x) as [ws [[[q n] T] v]]. destruct Vis as (Fl & _ & Sizes).
 exact (conj (conj Rg (conj Ch M4)) (conj (conj J2 Fo) (conj Fl Sizes))).
Qed.
(* Every positive strip on this branch gives the required bound,
   including when the fee has an older word behind it. *)
Local Open Scope nat_scope.
Theorem deep_slot P f h i x {u v} :
 lin3e42_fast.RegA P -> P mod 4=0 -> 2<=h -> h+S i<P -> S i+f<=P ->
 lin3xx3_fit.floorOK P f -> windowed P h x -> (exists a b G,highSlot P x a b G) -> onStrip P (S i) x ->
 forall x0 mg g b,x0<=1 -> lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) ->
 lin3xv7_root.slotPrice P u v g b ->
 lin3xv7_root.slotReads x0 mg P b (fun R=>lin3xu2_row.highBack P i x g (runsB P b R)).
Proof.
 intros RA M4 H2 J J2 Fo W Sl On x0 mg g b X01 R0 R1 End.
 pose proof (high_fallen P f h i x (proj1 RA) (proj1 (proj2 RA)) M4 H2 J J2 Fo W Sl On) as F.
 pose proof (strip_price P i x ltac:(lia) On) as Xl. pose proof (scale_pos P).
 unfold lin3xu2_row.highBack. destruct (cascadeH P i x) as [ws [[[q n] T] last]].
 exact (lin3xw3_fall.fall_slot _ _ _ _ _ _ _ _ _ F x0 mg g b X01 R0 R1 RA End ltac:(lia)).
Qed.
End lin3xw4_num.

Module lin3xx7_read.
(* The numbers and the reading of the tape cascadeBack P j at any row price at most AP; see lin3xw4_visit.low_walk.
   At a low strip only a fee with an older word needs the lowered charge bound. *)
Import Individual62 lin3r_rules lin3e9_unit lin3e20_zone lin3e35_kap lin3b1_jump lin3e774_residue lin3e775_bill lin3e775_walk lin3xu2_core lin3xu2_row
 lin3xu2_seed.
Local Open Scope list_scope. Local Open Scope nat_scope.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation rN := lin3e105_skel.rN.
Local Notation RegSz := lin3e38_sz.RegSz.
Local Notation ChSz := lin3e39_sz.ChSz.
Local Opaque lin3e93_sweep.p4 AP shortCost shortToken.
Section Low.
Variables (P h j:nat) (x:Z).
Hypothesis RA : lin3e42_fast.RegA P.
Let Rg := proj1 RA.
Let Ch := proj1 (proj2 RA).
Hypothesis M4 : (P mod 4=0)%nat.
Hypothesis H2 : (2<=h)%nat.
Hypothesis J : (h+j<P)%nat.
Hypothesis J2 : (j<=P/2)%nat.
Hypothesis W : windowed P h x.
Hypothesis Sl : exists e a b,lin3xt9_core.ddSlot P x e a b.
Hypothesis On : onStrip P j x.
(* up to AP the visit leaves a fallen register *)
Lemma low_fallen : let '(ws,(q,n,T,v)):=cascade P j x in lin3xw3_fall.fallen P (P/2) j x ws q n T v.
Proof.
 destruct Sl as (e & a & b & Sl0). pose proof (Nat.div_mod P 2 ltac:(lia)) as D2. pose proof (lin3xx3_fit.half_floor P ltac:(pose proof (proj1 Rg);lia)) as Fo.
 pose proof (lin3xu9_visit.slot_visit P h x a b e j (P/2) (Pnx P) Rg H2 J
   (lin3xu9_cast.fam_windowed P h x W) Sl0 On ltac:(unfold Pnx;lia)) as Vis.
 destruct (cascade P j x) as [ws [[[q n] T] v]]. destruct Vis as (Fl & _ & Sizes & _).
 refine (conj (conj Rg (conj Ch M4)) (conj (conj _ Fo) (conj Fl Sizes))). lia.
Qed.
Theorem read_slot x0 mg g b {u v} : x0<=1 -> lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) ->
 lin3xv7_root.slotPrice P u v g b ->
 (b<>None -> (150*lin3e772_index.chargeAt P (lowered P j x)<=3999*scale P)%Z) ->
 lin3xv7_root.slotReads x0 mg P b (fun R=>cascadeBack P j x g (runsB P b R)).
Proof.
 intros X01 R0 R1 End Bound. pose proof low_fallen as F.
 unfold cascadeBack. destruct (cascade P j x) as [ws [[[q n] T] last]].
 exact (lin3xw3_fall.fall_slot _ _ _ _ _ _ _ _ _ F x0 mg g b X01 R0 R1 RA End Bound).
Qed.
End Low.
End lin3xx7_read.

Module lin3e774_entry.
Import lin3e41_tow lin3e230_enter lin3e276_trail lin3e35_cst lin3e230_cost lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3e9_unit lin3e9_inv lin3e20_asc
 lin3e20_zone lin3e276_enter lin3e525_tick lin3e530_ledger lin3e570_row lin3e594_prefix lin3e664_prefix lin3e665_align lin3e695_turn lin3e767_cross
 lin3e769_ready lin3e774_inside.
Local Open Scope Z_scope.
Local Opaque rowPrice passGaps.
Theorem train_entry d r u z g gf s n Y :
 let P:=dP d in let x:=rowPrice d r u in
 viable d r -> durable d r u -> markedFrom d r u -> present d r u z ->
 trainPrice d x -> (4100<=g)%N -> slotReady P x g -> 0<=thirdGap P gf ->
 (s<=2*LpN (S P))%N -> Z.of_N Y-Z.of_N (bOf (S P) s)=rowIn d r u ->
 exists Bs j m, left_labels P (rowList d r u) (rowIn d r u) s n Bs /\ ge2 Bs /\
 measured_child P x g j m /\
 forall l Rt, upAt P l s n Y (denZ P [(passGaps d r u (u/2)++[sixGap P],Some g,Some gf)] Rt) -[tm]->+
 upAt (Pnx P) (ls l (btoks Bs)) j m (Z.to_N (thirdGap P gf)) (den Rt 0inf).
Proof.
 intros P x V Long Dig Pres Band Hg W U S0 R.
 pose proof (proj1 V) as D. pose proof (proj1 (proj2 V)) as Sz.
 destruct (to_slot d r u z s n Y V Long (proj1 (train_limits _ _ Sz Band)) Pres S0 R)
   as (Bs & a0 & b0 & Path & EBl & Due).
 destruct (train_merge d x _ _ _ _ _ a0 b0 D Sz Band (Dig u _ (le_n _) (le_n _)) Path Due)
   as (a & b & Rem & rho & m & X & M & O & Q).
 assert (Z0:left_labels P (rowList d r u) (rowIn d r u) s n Bs).
 { unfold left_labels,rowList. unfold rowIn.
   assert (Le:(u/2<=u)%nat) by (pose proof (Nat.Div0.mul_div_le u 2);lia).
   rewrite (drop_ledger _ _ _ (proj1 (proj2 D)) u (u/2)%nat P Le).
   unfold ledger,tagged. replace (S u-1)%nat with u by lia.
   rewrite map_map. exact EBl. }
 fold P in M,O,Q. replace (PEof P) with (2*S P+2)%nat in Q by (unfold PEof;lia).
 exact (lin3e526_child.child_from P x g gf _ (left_labels P (rowList d r u) (rowIn d r u)) s n Y Bs a b _ rho m (proj1 D) W Hg U X M Z0 O Q).
Qed.
End lin3e774_entry.

Module lin3e774_pass.
Import lin3e41_tow lin3e230_cost lin3e20_zone lin3e525_tick lin3e672_lean lin3e570_row lin3e530_ledger lin3e594_prefix lin3e664_prefix lin3e665_align
 lin3e695_turn lin3e768_pass lin3e769_ready lin3e774_inside lin3e774_entry.
Local Opaque thirdGap.
Theorem train_parent d r u z g gf R v T :
 let P:=dP d in let x:=rowPrice d r u in let h:=u/2 in
 viable d r -> durable d r u -> markedFrom d r u -> present d r u z ->
 trainPrice d x -> (4100<=g)%N -> slotReady P x g -> (0<=thirdGap P gf)%Z ->
 walks (Pnx P) (further P x g gf) [] R v T ->
 walks P (rowIn d r u) [(passGaps d r u h++[sixGap P],Some g,Some gf)] R
   ((passGaps d r (S u) h++[backGap P x g],None,None)::v) T.
Proof.
 intros P x h V Long Dig Pres Band Hg Check U Child.
 pose proof (lin3e673_carry.parent_from P (rowIn d r u) (passGaps d r u h++[sixGap P]) (rowList d r u) g gf x [] R v T U
   (fun s n Y S0 E=>train_entry d r u z g gf s n Y V Long Dig Pres Band Hg Check U S0 E) Child) as W.
 unfold rowList,rowIn in W.
 rewrite drop_ledger in W by (pose proof (proj1 (proj2 (proj1 V)));pose proof (Nat.Div0.mul_div_le u 2);lia).
 exact W.
Qed.
End lin3e774_pass.

Module lin3w37_chain.
(* After the root, a possible extra visit is part of the first row.
   Its lower bound will restore the missing part of the height. *)
Import Individual62 lin3b2_rle lin3e20_zone lin3e37_lean lin3e41_tow lin3e108_l1s lin3e112_join lin3e221_loop lin3e223_place lin3e584_row lin3e705_end
 lin3e706_single lin3e706_join lin3f27_link lin3v19_hbot.
(* The reader and the child see the very same incoming word. *)
Definition atReturn n (read:side->Prop) dst : Prop :=
 exists g R,lin3f02_child.atChild (S n) (tailSeed (S n)+1) g R dst /\
   read (incoming (S n) (tailSeed (S n)+1) g R 0inf).
Definition childHeadX n z (b:bool) fr U dst : Prop :=
 let k:=level n in let P:=Pnx (upperP k) in let D:=dP (profile k (S z)) in
 atReturn n (fun word=>
 exists e y obj len,lin3f79_base.StepOKL (scE (S n)) obj len e /\
   frontAt 21 P fr y e /\ baseH k D<=y+(if b then P+2 else 0) /\ y<=4*D /\
   word=obj (den U 0inf)) dst.
End lin3w37_chain.

Module lin3v16_mfour.
Import lin3e221_loop lin3r_rules lin3e699_guard lin3e705_end lin3e705_gate.
Local Notation tailPairs := lin3e705_gate.tailPairs.
Local Opaque lastTurn.
Definition uWide n : nat := turnsLeft (S n) (tailPairs (lastTurn (level n))).
End lin3v16_mfour.

Module lin3x93_route.
Import Individual62 lin3e38_sz lin3e41_tow lin3e223_place lin3e257_measured lin3e504_update lin3e505_pay lin3e504_hist lin3e259_index lin3e549_bounds
 lin3e557_band lin3e557_fields lin3e507_seq lin3e229_hit lin3e255_tick lin3e271_full lin3e42_fast lin3e38_fin
 lin3e288_class.
Theorem hit_bandE P b c x : RegSz P ->
 (0<=b -> 4*b<=4^Z.of_nat P -> 0<=c -> 4*c<=4^Z.of_nat P -> b<=x ->
 15*(12*Z.of_nat P+16+4*x)<=352*4^Z.of_nat P ->
 4*Z.of_nat (2*S P+2)+8<=hitY P b c x /\ 15*hitY P b c x+16<=44*4^Z.of_nat (2*S P+2))%Z.
Proof.
 intros Reg B0 B1 C0 C1 O X. pose proof (A_big _ Reg). pose proof (n_A _ Reg).
 replace (Z.of_nat (2*S P+2)) with (Z.of_nat P+Z.of_nat P+4)%Z by lia.
 rewrite !Z.pow_add_r by lia. change (4^4)%Z with 256%Z. unfold hitY.
 replace (Z.of_nat (2*S P+2)) with (2*Z.of_nat P+4)%Z by lia.
 set (A:=(4^Z.of_nat P)%Z) in *.
 assert (0<=A*(x-b))%Z by (apply Z.mul_nonneg_nonneg;lia).
 assert (0<=A*b)%Z by (apply Z.mul_nonneg_nonneg;lia).
 replace (A*(32+128*(x-b)))%Z with (32*A+128*(A*(x-b)))%Z by ring.
 assert (A*(x-b)=A*x-A*b)%Z by ring.
 pose proof (Z.mul_le_mono_nonneg_l _ _ A ltac:(lia) X) as X1.
 replace (A*(15*(12*Z.of_nat P+16+4*x)))%Z with (180*(A*Z.of_nat P)+240*A+60*(A*x))%Z in X1 by ring.
 replace (A*(352*A))%Z with (352*(A*A))%Z in X1 by ring.
 assert (0<=A*Z.of_nat P)%Z by (apply Z.mul_nonneg_nonneg;lia).
 split;lia.
Qed.
(* At the first payment above the ceiling both lines use the same bound. *)
Local Transparent lin3h16_e507_seq.fee lowD.
Section Line.
Context {LINE_ : lin3h15_base.Line}.
Theorem over_edge k u :
 let P:=upperP k in let d:=rootAge u in let x:=lin3h15_e505_pay.exitPay k (callDate u) (S (S d)) in
 6<=k -> lin3h68_root.firstOverL LINE_ k (callDate u) ->
 (15*(12*Z.of_nat P+16+4*x)<=352*4^Z.of_nat P)%Z ->
 lin3e582_route.childReady (2*S P+2) (lin3e229_hit.hitValue P x (Z.of_N (lin3h16_e507_seq.fee k d))).
Proof.
 intros P d x K F X. set (h:=lin3h16_e512_hit.payWidth k d). set (y:=lin3h15_e505_pay.exitPay k).
 assert (EC:callDate u=2*d+3) by (unfold callDate,d,rootAge;lia).
 pose proof (proj1 F (2*d+2) ltac:(lia)) as L. unfold lin3h68_root.limitL in L.
 assert (B:forall q m,(q<=2*d+2)%nat -> m=markerAt 2 q -> (0<=y q m<=M2K k)%Z).
 { intros q m Q M. exact (lin3h17_e557_band.actual_range k q m (2*d+2) ltac:(lia) Q L M). }
 pose proof (B (2*d+1) (S d) ltac:(lia) ltac:(unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 0);lia)) as B1.
 pose proof (B (2*d+2) (S d) ltac:(lia) ltac:(unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 1);lia)) as C1.
 assert (O:(y (2*d+1)%nat (S d)<=x)%Z).
 { unfold x,y. rewrite EC,<-!lin3h15_e505_pay.mark_out by lia. unfold lin3h15_e504_update.mark. rewrite !lin3h15_e504_hist.written_value by lia.
   apply lin3h17_e546_order.old_order;lia. }
 pose proof (max_width _ (root_ok k ltac:(lia))) as M. change (4*M2K k<=4^Z.of_nat P)%Z in M.
 pose proof (proj1 (regA_PL k 1 ltac:(lia))) as Reg. change (RegSz P) in Reg.
 assert (E:hitValue P x (Z.of_N (lin3h16_e507_seq.fee k d))=hitY P (y (2*d+1)%nat (S d)) (y (2*d+2)%nat (S d)) x).
 { change (hitValue (dP (lowD k 3)) x (Z.of_N (train_cost (dP (lowD k 3)) (y (2*d+1)%nat (S d)) (y (2*d+2)%nat (S d))))=
     hitY P (y (2*d+1)%nat (S d)) (y (2*d+2)%nat (S d)) x).
   rewrite (train_price (lowD k 3) _ _ (root_ok k ltac:(lia)) (proj1 B1) (proj1 C1)).
   exact (hit_closed P _ _ x Reg). }
 pose proof (hit_bandE P (y (2*d+1)%nat (S d)) (y (2*d+2)%nat (S d)) x Reg (proj1 B1) ltac:(lia) (proj1 C1) ltac:(lia) O X) as Band.
 assert (Eh:hitY P (y (2*d+1)%nat (S d)) (y (2*d+2)%nat (S d)) x=lin3h16_e512_hit.realHit k d x).
 { unfold lin3h16_e512_hit.realHit. replace (2*d+1)%nat with (S d+d)%nat by lia. replace (2*d+2)%nat with (S d+S d)%nat by lia.
   unfold y. rewrite !lin3h17_e516_origin.rise_mark by (clear - K;lia). reflexivity. }
 rewrite E.
 rewrite Eh in Band |- *.
 apply (lin3x71_child.root_edge _ h h 3);[lia|exact (proj2 Band)|].
 exact (@lin3x15_pay.all_payment LINE_ k d x ltac:(lia) ltac:(lia)).
Qed.
End Line.
End lin3x93_route.

Module lin3ya6_mid.
(* The occupied root at C = 1 mod 4 merges the held gap. The same
   crossed labels and exact prices also drive the carry at C = 3. *)
Import lin3e41_tow lin3e276_trail lin3e35_cst lin3r_rules lin3t_round lin3b1_jump lin3r13_psi lin3s7_blk lin3e9_unit lin3e27_merge lin3e34_tr lin3e525_tick
 lin3e40_cross lin3e38_sz lin3v12_mid lin3e672_lean lin3m2_ahalf lin3d27_death lin3e17_val lin3k_phi.
Import lin3e223_place lin3e570_row lin3e594_prefix lin3e664_solid lin3e257_measured
 lin3e573_order lin3e259_index lin3e288_reserve lin3e735_fee lin3x08_tick.
Local Open Scope nat_scope.
Local Opaque lin3h15_e504_hist.due.
(* Without a second word the same scan leaves the row above unchanged. *)
Theorem mid_walk b k C G a z R :
 let d:=lowD k 3 in let r:=@lin3h15_e504_hist.due b k 0 in
 let P:=dP d in let m:=markerAt 2 C in let x:=valueAt d r C m in
 4<=k -> lin3h68_root.firstOverL b k C -> lin3x05_three.mergePriceL b k C ->
 rich P G -> (0<=a)%Z -> (4100<=hold P G a)%N ->
 walks P (rowIn d r C) (lvOf P (saved d r C m,sixGap P,Some (hold P G a),None)::z) R
   (lvOf P (saved d r (S C) m,middleFee P x,None,Some (save P G a x))::z) R /\ intact d r (S C) m.
Proof.
 intros d r P m x K F Price Rich Pos Hg.
 destruct Price as (_ & Mg & Cap). destruct (short_scanL b k C K F Cap) as (Scan & LP & RL & New).
 fold d r P m x in Scan,LP,RL,New. split;[|exact New].
 pose proof (lin3v12_slot.large_any P x G a
   (lin3e42_fast.regA_PL k 1 ltac:(lia)) Rich Pos Cap) as Room.
 rewrite <-RL. intros X Y s n Hs EX EG l0.
 assert (Er:(Z.of_N Y-Z.of_N (bOf (S P) s)=rowIn d r C)%Z) by (clear - EG;lia).
 destruct (mid_labels _ _ _ x s n Y Scan LP Mg Hs Er) as (Bs & u & v & h & rho & t & Path & Merge & Lbl & O & V).
 unfold left_labels in Lbl. rewrite EX in Lbl.
 pose proof (proj1 (proj1 Scan)) as HP. fold P in HP.
 exact (row_merge P (KR P) s n Y X x _ _ _ z _ _ _ _ _ _ ltac:(clear - HP;lia)
   Path Merge Hg Room O V Lbl R l0).
Qed.
End lin3ya6_mid.

Module lin3xx7_ready.
(* At the last date, three funded visits and a nonnegative fourth
   price suffice. The saved gap fits and the child gets its own input. *)
Import lin3e41_tow lin3e42_fast lin3e230_cost lin3e525_tick lin3e565_seed lin3e566_stream lin3e566_weight lin3e570_row lin3e570_block lin3e570_slots
 lin3e570_ready lin3e583_block lin3e768_prior.
Local Opaque rowPrice rowGap feeAt further.
Lemma last_send d r h u :
 let t:=thirdDate h in
 RegA (dP d) -> u=t+3 ->
 (forall j,j<=h -> routePaid d r j) ->
 (forall v,v<u -> rowFund d r v) -> (0<=rowPrice d r u)%Z ->
 (0<=thirdGap (dP d) (savedAt d r t (rowGap d r h)))%Z /\
 further (dP d) (rowPrice d r u) (feeAt d r t) (savedAt d r t (rowGap d r h))=childClock d r h.
Proof.
 intros t R E Pay Fund X. subst u. unfold t in *.
 destruct (extend_ready d r h R (Pay h (le_n _))) as [A B].
 - intros v V. apply Fund. rewrite date_three. lia.
 - rewrite <-date_three. exact X.
 - rewrite <-date_three in B. split;[exact B|].
   change (sentAt d r (thirdDate h) (rowGap d r h)=childClock d r h).
   rewrite date_three,sent_gap by exact (proj1 (proj2 (proj1 A))).
   refine (stream_law d r h _). intros j J. destruct (Nat.eq_dec j h) as [->|N];[exact A|].
   exact (route_ready _ _ _ R (Pay j J) (Pay (S j) ltac:(lia))).
Qed.
End lin3xx7_ready.

Module lin3xx7_slot.
(* The final price can exceed the row ceiling. Its charge still bounds
   the hit in the interval where any accepted window takes the child. *)
Import lin3e41_tow lin3e42_fast lin3e570_row lin3e570_slots lin3e572_short lin3e573_order lin3e573_land
 lin3e769_ready lin3e772_index.
Local Opaque rowPrice rowFund capital.
Lemma wide_slot d r t u :
 let P:=dP d in let x:=rowPrice d r u in
 RegA P -> (0<=capital d r)%Z -> u=t+3 ->
 (forall v,v<u -> rowFund d r v) ->
 (15*chargeAt P x<=352*4^Z.of_nat P)%Z ->
 priceAccepts d r (S t) x -> slotReady P x (feeAt d r t).
Proof.
 intros P x R C E F Ch A. unfold x in *. subst u.
 pose proof (F (S t) ltac:(lia)) as B. pose proof (F (S (S t)) ltac:(lia)) as D.
 destruct (price_cap _ _ _ B) as [B0 B1]. destruct (price_cap _ _ _ D) as [D0 D1].
 pose proof (row_order d r (S t) (t+3) (proj1 (proj1 B)) C ltac:(lia)) as O.
 destruct (lin3x93_route.hit_bandE P _ _ _ (proj1 R) B0 B1 D0 D1 O Ch) as [L H].
 unfold slotReady,feeAt. rewrite (price_hit d r (S t) _ R B D).
 destruct (A ltac:(unfold P in L;lia)) as (a & j & k & W).
 apply (lin3x71_child.all_edge _ a j k _);[unfold P in *;lia|unfold P in *;lia|exact W].
Qed.
End lin3xx7_slot.

Module lin3yc1_form.
(* The root row of a level when it does not pay at its own date: one form for every kind of level.

   b (a lin3h15_base.Line, implicit)  false: the root of a child, pinch or fold level;  true: the root of the line. It fixes the start mass of the root row:
              the deck lowD k 3 is the same on both sides, only the seed `due b k 0` differs. The starting mass on the line is 1/16336 of the regular one (lin3h68_root.mass_scale).
   n          the level, k = level n, P = upperP k (all rows below the root row are read at place P), X = 4^P;
   C          the root date: the first date at which the root row is over its limit. false: lin3e671_law.rootDate k;  true: lin3yb1_own.rootC k;
   m, t       C = 4m + 12 + t with t <= 3: m whole turns of four visits since the first call, and t visits more;
   x          = lin3yb1_mnum.lx k C, the price of the marker (C+1)/2 at date C;  A = 12 P + 16 + 4 x.

   rootForm h mg : the one visit from date C to date C+1. The slot at C is read off the last call (cutRow, lin3x03_quiet); from this slot the visit walks to a
              kept row with j markers and bottom Br (visitTo); and the register that comes back later, with head digit h (0: child, 1: pinch, fold and line) and margin mg,
              reads Br, leaves front f and is gr sizes longer (readP). The last clause, all older prices at C are <= AP, is what the line's tags need.

   Where the premises rootDay enter:
     6 <= k                       the sizes (RegSz), everywhere;
     firstOverL b k C             the limit holds before C: the slot and its prices (lin3yb1_mslot), and the residue of x (lin3yb1_mnum.lx_res);
                                  it fails at C: the row still has a contact, x is the price of the last marker;
     2 (8k+64) <= C               enough growth both at the last marker (lin3yc1_miss.root_adic)
                                  and two dates earlier, for the fee (lin3yb1_ladder3.fee_clear);
     C = 4m+12+t, t <= 3          which of the four slots stands at C.

   Classes with this form:   lin3yc1_miss.miss_form    AP < x < toll, C even or odd;
                             lin3yb1_ladder3.high_form  C odd, x <= AP and 352 X < 15 A.
                             lin3xx9_root.extra_form    C odd, only the extra marker pays;
                             lin3xy3_mid.one_form       C = 1 mod 4 and 15 A <= 352 X.
                             lin3ya6_miss9.empty_form   C even, x <= AP, one more marker at C+1.
   A root that pays on the previous markers starts at C.
   At C = 3 mod 4 with 15 A <= 352 X, rootTurn true calls row two once more.
   Both openings use lin3ya7_roots.place_slot to pay for this
   placement and to read the tape it leaves. *)
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place.
Section Form.
Context {LINE_ : lin3h15_base.Line}.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation low n := (lin3e257_measured.lowD (level n) 3).
Local Notation seed n := (@lin3h15_e504_hist.due LINE_ (level n) 0).
Local Notation up n := (upperP (level n)).
(* Before the last placement the lower tape R may change to T by a
   single visit to row two. With no call the two tapes are identical. *)
Definition rowUse k m (again:bool) (R T:list run) : Prop :=
 let price:=lin3e570_row.rowIn (lin3e41_fin.d3K k) (@lin3h22_values.amountAt LINE_ k 0) (S m) in
 if again then lin3e672_lean.walks (Pnx (upperP k)) price [] R [] T else T=R.
Definition visitTo again (n m C j:nat) (G:N) (a b:option N) (B:list run->list run) : Prop :=
 lin3h15_e505_step.fundsAt (level n) C (markerAt 2 C,G,a,b) ->
 lin3e664_solid.intact (low n) (seed n) C (markerAt 2 C) ->
 forall R T,rowUse (level n) m again R T ->
   lin3e716_turn.slotTurn (low n) (seed n) C (markerAt 2 C) j G a b R (B T).
Definition rootTurn (again:bool) (h:nat) (mg:Z) (n m t C:nat) : Prop := exists j G a b Br f gr,
 markerAt 2 C<=j<=S (markerAt 2 C) /\
 lin3x03_quiet.cutRow n m t=(markerAt 2 C,G,a,b) /\ visitTo again n m C j G a b Br /\
 lin3xv7_root.readP h mg (up n) Br f gr /\ (again=true -> f=lin3f27_link.FE) /\
 (if again then 1 else up n+3)<=gr /\ j+gr<=markerAt 2 C+4*up n+13 /\
 (forall i,i<j -> (lin3e573_order.valueAt (low n) (seed n) C i<=lin3e9_unit.AP (up n))%Z).
Definition rootForm := rootTurn false.
Definition visitAt (n C:nat) (G:N) (a b:option N) (B:list run->list run) : Prop :=
 lin3e664_solid.intact (low n) (seed n) C (markerAt 2 C) ->
 forall R,lin3e716_turn.slotWalk (low n) (seed n) C (markerAt 2 C) G a b R (B R).
Theorem form_from h mg n m t C G a b Br f gr : lin3x03_quiet.cutRow n m t=(markerAt 2 C,G,a,b) -> visitAt n C G a b Br -> lin3xv7_root.readP h mg (up n) Br f gr -> up n+3<=gr<=4*up n+13 ->
 (forall j,j<S C/2 -> (lin3e573_order.valueAt (low n) (seed n) C j<=lin3e9_unit.AP (up n))%Z) -> rootForm h mg n m t C.
Proof.
 intros A B D E F. exists (markerAt 2 C). exists G,a,b,Br,f,gr.
 split;[lia|]. split;[exact A|]. split.
 { intros _ I R T Eq. change (T=R) in Eq. subst T. exact (B I R). }
 split;[exact D|]. split;[discriminate|].
 split;[lia|]. split;[lia|]. unfold markerAt. rewrite Nat.add_1_r. exact F.
Qed.
Definition rootDay (n m t C:nat) : Prop := 6<=level n /\ lin3h68_root.firstOverL LINE_ (level n) C /\ 2*(8*level n+64)<=C /\ C=4*m+12+t /\ t<=3.
End Form.
End lin3yc1_form.
