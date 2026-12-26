From BusyCoq Require Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e407_relay lin3e408_train lin3e407_stack lin3e408_fund.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3c3_marker.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e228_loop lin3e227_relay lin3e223_cycle lin3e255_tick lin3e223_place lin3e221_loop lin3e255_run lin3e236_turns lin3e137_cnt lin3e369_depth lin3e368_origin lin3e20_zone lin3e228_two lin3e35_kap lin3e222_child lin3e203_ret lin3e359_return lin3e25_body lin3e213_train lin3r_rules lin3e233_train lin3e366_train lin3e373_return lin3e371_drain lin3e224_cross lin3e236_back lin3e372_entry lin3e372_law lin3e372_blank lin3e370_initial lin3e368_opening lin3e366_join lin3e359_end lin3e209_supply lin3e222_guard lin3e96_ind lin3e91_chain lin3e373_fund lin3e373_cost lin3e374_dates lin3e236_fresh lin3e375_entry lin3e257_budget lin3e374_clock lin3e375_size lin3e375_bounds lin3e238_cross lin3e377_exit lin3e377_date lin3e377_bridge lin3e377_prices lin3e377_step lin3e377_law lin3e243_range lin3e378_bounds lin3e245_window lin3e245_fire lin3e378_both lin3e379_bounds lin3e379_tests lin3e379_resolve lin3e246_phase lin3e246_stop lin3e93_sweep lin3e408_resume lin3e408_save lin3e380_keep lin3e381_guards lin3e408_restart lin3e397_restart.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition bottomSix := Lres 3 (Fb1R 3).
Local Opaque bottomSix.
Definition at_firstStop n (rear:nat -> list _ -> Prop) :=
 exists v b Rt c mid dst,
 let ka:=level n in let i:=atIndex n in let t:=atWait n in
 (p4 (atSize n)<=Z.of_nat v<=16*p4 (atSize n))%Z /\ rear b Rt /\
 c0 -[tm]->+ c /\ atRow n bottomSix v Rt c /\ c -[tm]->+ mid /\
 TowerBoth n (branch n) (atPair n+12) (i+24) (t+6) bottomSix Rt
   [root ka 0 0 0] [triple ka i t [] v] mid /\
 mid -[tm]->+ dst /\ atStop n bottomSix v Rt dst.
Lemma at_from_entry n v b Rt c (rear:nat -> list _ -> Prop) :
 initialTests n -> (p4 (atSize n)<=Z.of_nat v<=16*p4 (atSize n))%Z ->
 rear b Rt -> c0 -[tm]->+ c -> atRow n bottomSix v Rt c -> at_firstStop n rear.
Proof.
 intros Tests V R Run Row.
 destruct (opening_collision _ _ _ _ _ Tests V Row) as (mid & dst & Path).
 exists v,b,Rt. exists c,mid,dst. exact (conj V (conj R (conj Run (conj Row Path)))).
Qed.
Definition at_available n (rear:nat->list run->Prop) :=
 let z:=middleSize n in
 exists v Rt rs dst,
 (p4 z<=Z.of_nat v<=120*p4 z)%Z /\ rear v Rt /\ length rs=2 /\
 c0 -[tm]->+ dst /\ freshState n bottomSix Rt rs v dst.
Theorem at_preserve_credit_tag n Fb r d lim extra :
 let ka:=level n in
 Lres (S n) Fb=bottomSix ->
 Fin r -> (0<=extra)%Z -> jumpBudget ka (d-extra)%Z -> window ka 12 1 2 ->
 initialTests n -> branch n=false -> firstRelay_tag n Fb r d lim c0 ->
 at_firstStop n (reserved_tag ka r lim extra).
Proof.
 intros ka LeftEq R Nonneg Budget W Tests Branch (f & y & mid & (((Far & Max) & Tag) & L & U & _) & _ & Run & Relay). rewrite LeftEq in Relay. clear LeftEq.
 assert (J:2*fourMore 14<=cntA (S n) false).
 { pose proof (kL_ge (S n));unfold cntA,fourMore;destruct (Nat.even (S n));lia. }
 assert (Short:smallTrain ka (depthD ka) y f).
 { pose proof (wideD ka) as (Z0 & B). unfold smallTrain. split.
   - unfold upperP,Pnx,PK in Z0. lia.
   - split;[unfold qHigh,depthD,sizeD,z3,above,spanD,next_size,end_size,tsize,upperP,Pnx,childWidth,PK;lia|]. split;[exact L|]. split;[exact U|].
     unfold jumpBudget in Budget. fold ka in Far.
     pose proof (Z.pow_nonneg 4 (Z.of_nat (jumpSize ka (throughD ka (depthD ka))+3)) ltac:(lia)).
     unfold power in *. lia. }
 destruct (priced_train_tag _ _ _ _ _ _ _ _ _ _ _ R Short W J Relay)
   as (v & h & Rt & dst & Cost & Stored & Move & H).
 destruct Cost as (V & Left & Same).
 assert (Scale:atSize n=throughD ka (depthD ka)) by (unfold atSize;rewrite Branch;reflexivity).
 refine (at_from_entry n v h Rt dst _ Tests _ _ (progress_trans _ _ _ _ Run Move) _).
 - rewrite Scale. exact (lower_price _ _ V).
 - unfold reserved_tag,paidRear,tagged. cbv zeta. split;[split;[exact Stored|]|];
     unfold jumpBudget in Budget; fold ka in Far; clear - Far Left Budget Nonneg Max Same Tag;
     unfold ka in *; cbv zeta in *; pose proof (Z.pow_nonneg 4 (Z.of_nat (jumpSize (level n) (throughD (level n) (depthD (level n)))+3)) ltac:(lia)); unfold power in *; lia.
 - unfold atRow,atPair,atIndex,atWait. rewrite Branch. exact (H 0 0 0 []).
Qed.
Theorem at_save_regular_tag n r lim extra :
 let ka:=level n in
 let z:=jumpSize ka (throughD ka (depthD ka)) in
 branch n=false -> Fin r -> initialTests n ->
 at_firstStop n (reserved_tag ka r lim (extra+needFar false (even4 ka) z)) ->
 at_available n (savedFar_tag n r lim extra).
Proof.
 intros ka z Branch R (W & _) (v & h & Rt & c & mid & src & V & ((Tail & Budget) & Rem) &
   P & _ & Q & (_ & Al & I0 & _ & Id & _) & X &
   (Len & _ & Pass & Ready) & _ & _ & Short & Small & Stop).
 set (i:=atIndex n) in *. set (t:=atWait n) in *.
 set (st:=triple ka i t [] v).
 assert (W3:window ka (i+24) (t+6) 2).
 { exact (window_tail ka i t 2 3 W (le_n _)). }
 assert (J:2*fourMore (atPair n+12)<=cntA (S n) (branch n)).
 { pose proof (kL_ge (S n)). unfold fourMore,atPair,lin3e368_origin.origin,cntA.
   destruct (branch n), (Nat.even (S n));lia. }
 pose proof (proj2 (proj2 (proj2 Ready))) as (_ & Fit).
 replace (thrice nextEight i) with (i+24) in Fit by (unfold thrice,twice,nextEight;lia).
 replace (thrice twoExtra t) with (t+6) in Fit by (unfold thrice,twice,twoExtra;lia).
 pose proof (scales_jump ka) as Scale.
 destruct (priced_db_tag ka (i+24) (t+6) _ Rt st v src 3 _ h r ltac:(unfold ka,level;lia)
   Al Fit Scale Tail Budget Pass Short Small Stop) as (m & Move & Data).
 destruct (resume_priced_tag n (branch n) (atPair n+12) (i+24) (t+6) bottomSix st _ h r m I0 Id J W3 Al Fit R Scale Data)
   as (y & f & R1 & dst & (Range & Cost) & Rear & Count & Run & Tower).
 specialize (Tower 0 0 0 []). rewrite as_fresh,Nat2N.id in Tower,Count.
 exists y,R1. eexists. exists dst.
 split;[unfold middleSize;rewrite Branch;exact (even_cap _ _ Range)|].
 split.
 - unfold savedFar_tag,middleSize. rewrite Branch. exists f.
   split;[unfold tagged in *;clear - Rem Cost;unfold z,ka in *;lia|exact Rear].
 - split.
   + exact (eq_trans Count Len).
   + split;[exact (progress_trans _ _ _ _ P (progress_trans _ _ _ _ Q
    (progress_trans _ _ _ _ X (evstep_progress_trans _ _ _ _ Move Run))))|].
   unfold freshState,i,t,atPair,atIndex,atWait in *. destruct (branch n);exact Tower.
Qed.
Definition at_withTests_tag n r lim extra :=
 let ka:=level n in let irr:=branch n in
 let k:=pairsB irr 8 0 in let i:=indexB irr 8 0 in let t:=waitB irr 8 0 in
 exists R v b dst,
 let left:=restAt ka irr (cntA (S n) irr) (k+60) bottomSix in
 series3 ka (seedBalance n) 14 /\ upperTests ka (seedBalance n) v /\ (p4 (shape n)<=Z.of_nat v)%Z /\
 tagged lim extra b /\
 mk6 *> trainE (shape n) b r=den R 0inf /\
 c0 -[tm]->+ dst /\
 FourthState ka 0 0 (i+96) (t+24) 12 left (seedBalance n) v 3
   (stoppedOdd (fourthSize ka) (den R 0inf) dst).
Theorem at_retain_tests_tag n r lim extra :
 1<=n -> branch n=false -> Fin r -> initialTests n -> lifts3 (level n) 3 ->
 (0<=extra)%Z -> at_available n (savedFar_tag n r lim extra) -> at_withTests_tag n r lim extra.
Proof.
 intros N0 Br F Test L E (y & Rt & ts & src & Price & (g & ((Paid & Max) & Tag) & Tail) & Len & P & Row).
 assert (A:(needFar (branch n) (even4 (level n)) (middleSize n)<=Z.of_nat g)%Z) by lia.
 assert (One:entryOne n bottomSix y g r src).
 { split;[exact Price|]. split;[exact A|]. exists Rt,ts. exact (conj Len (conj Tail Row)). }
 assert (Clock:oneClock n bottomSix r y g src).
 { split;[exact Price|]. exists g,Rt. split;[rewrite Br;reflexivity|].
   split;[exact A|]. split;[exact Tail|].
   replace (2,N.of_nat (y-2),@None N,@None N) with (brief (freshL ts y))
      by (unfold brief,freshL;cbv zeta;rewrite Len;reflexivity).
   apply date_single;[exact (conj I (conj eq_refl Len))|exact Row]. }
 pose proof (opening_refusal _ _ _ _ _ _ N0 Test F Clock) as H.
 pose proof (seven_shifts _ _ _ _ _ _ N0 Test One) as Cost.
 pose proof (restart_bound _ _ _ _ _ _ Test One) as Cap.
 replace (farArg (branch n) (middleSize n) g) with g in Cap by (rewrite Br;reflexivity).
 pose proof (third_guards n N0 Test) as (_ & J & _ & W).
 rewrite Br in Paid. pose proof (keep_extra n y g extra Br Paid) as Keep.
 pose proof (restart_le n bottomSix y g r src Br Test One) as SmallGap.
 pose proof (restart_mod n y g Br) as Same.
 destruct (restartMap n y g) as [v b]. specialize (Keep Cap).
 destruct H as (R & rs & z & c & Q & ((Low & B) & _) & (Size & Start) & Rear & Boundary).
 set (irr:=branch n) in *.
 destruct (resolve n irr (pairsB irr 8 0) (indexB irr 8 0) (waitB irr 8 0) bottomSix R rs z
   (seedBalance n) v c (proj2 Test) L W Size J Cost (conj Low Cap) Start Boundary)
   as (s & mid & dst & _ & _ & Run & Edge & Tests & T & Stop).
 exists R,v,b,dst. split;[exact (fourteen_shifts _ _ _ _ _ _ N0 Test One)|].
 split;[exact Tests|]. split;[exact Low|]. split;[unfold tagged;pose proof (four_pos (shape n)) as Positive;clear - Keep SmallGap Max Tag Same B Positive;lia|]. split;[rewrite Br in Rear;exact Rear|].
 split;[|exact Stop].
 exact (progress_trans _ _ _ _ P (progress_trans _ _ _ _ Q (progress_trans _ _ _ _ Run T))).
Qed.
