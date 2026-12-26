From BusyCoq Require Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3c3_marker.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e137_cnt lin3e368_origin lin3e359_return lin3e25_body lin3e213_train lin3r_rules lin3e372_entry lin3e368_opening lin3e374_dates lin3e236_fresh lin3e257_budget lin3e374_clock lin3e375_size lin3e375_bounds lin3e238_cross lin3e377_exit lin3e377_date lin3e377_bridge lin3e377_prices lin3e377_step lin3e377_law lin3e243_range lin3e378_bounds lin3e245_window lin3e245_fire lin3e378_both lin3e379_bounds lin3e379_tests lin3e379_resolve lin3e246_phase lin3e246_stop lin3e380_keep lin3e381_guards.
Import ListNotations.
From L3 Require Import lin3e408_restart lin3e408_save lin3e397_restart lin3e407_stack lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition withTests_tag n r lim extra :=
 let ka:=level n in let irr:=branch n in
 let k:=pairsB irr 8 0 in let i:=indexB irr 8 0 in let t:=waitB irr 8 0 in
 exists l R v b dst,
 let left:=restAt ka irr (cntA (S n) irr) (k+60) l in
 series3 ka (seedBalance n) 14 /\ upperTests ka (seedBalance n) v /\ (p4 (shape n)<=Z.of_nat v)%Z /\
 tagged lim extra b /\
 mk6 *> trainE (shape n) b r=den R 0inf /\
 c0 -[tm]->+ dst /\
 FourthState ka 0 0 (i+96) (t+24) 12 left (seedBalance n) v 3
   (stoppedOdd (fourthSize ka) (den R 0inf) dst).
Theorem retain_tests_tag n r lim extra :
 1<=n -> branch n=false -> Fin r -> initialTests n -> lifts3 (level n) 3 ->
 (0<=extra)%Z -> available n (savedFar_tag n r lim extra) -> withTests_tag n r lim extra.
Proof.
 intros N0 Br F Test L E (l & y & Rt & ts & src & Price & (g & ((Paid & Max) & Tag) & Tail) & Len & P & Row).
 assert (A:(needFar (branch n) (even4 (level n)) (middleSize n)<=Z.of_nat g)%Z) by lia.
 assert (One:entryOne n l y g r src).
 { split;[exact Price|]. split;[exact A|]. exists Rt,ts. exact (conj Len (conj Tail Row)). }
 assert (Clock:oneClock n l r y g src).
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
 pose proof (restart_le n l y g r src Br Test One) as SmallGap.
 pose proof (restart_mod n y g Br) as Same.
 destruct (restartMap n y g) as [v b]. specialize (Keep Cap).
 destruct H as (R & rs & z & c & Q & ((Low & B) & _) & (Size & Start) & Rear & Boundary).
 set (irr:=branch n) in *.
 destruct (resolve n irr (pairsB irr 8 0) (indexB irr 8 0) (waitB irr 8 0) l R rs z
   (seedBalance n) v c (proj2 Test) L W Size J Cost (conj Low Cap) Start Boundary)
   as (s & mid & dst & _ & _ & Run & Edge & Tests & T & Stop).
 exists l,R,v,b,dst. split;[exact (fourteen_shifts _ _ _ _ _ _ N0 Test One)|].
 split;[exact Tests|]. split;[exact Low|]. split;[unfold tagged;pose proof (four_pos (shape n)) as Positive;clear - Keep SmallGap Max Tag Same B Positive;lia|]. split;[rewrite Br in Rear;exact Rear|].
 split;[|exact Stop].
 exact (progress_trans _ _ _ _ P (progress_trans _ _ _ _ Q (progress_trans _ _ _ _ Run T))).
Qed.
