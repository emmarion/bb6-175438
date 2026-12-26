From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e137_cnt lin3e20_zone lin3e221_loop lin3e226_space lin3e227_relay lin3e228_two lin3e236_deposit lin3e236_fresh lin3e236_turns lin3e237_amount lin3e237_cycle lin3e237_meet lin3e243_affine lin3e243_place lin3e244_five lin3e245_fire lin3e245_meet lin3e246_phase lin3e246_stop lin3e255_tick lin3e256_join lin3e368_origin lin3e369_depth lin3e372_split lin3e375_measure lin3e378_visit lin3e379_tests lin3e38_up lin3e93_sweep lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_relay lin3e255_tick lin3e221_loop lin3e38_up lin3e236_turns lin3e137_cnt lin3e369_depth lin3e368_origin lin3e20_zone lin3e228_two lin3r_rules lin3e372_split lin3e236_fresh lin3e236_deposit lin3e226_space lin3e375_measure lin3e237_meet lin3e237_cycle lin3e256_join lin3e243_place lin3e243_affine lin3e378_visit lin3e245_fire lin3e244_five lin3e237_amount.
Import ListNotations.
From L3 Require Import lin3e245_meet lin3e246_phase lin3e246_stop lin3e379_tests lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma meet_refused n irr k i t l Rt rs v c :
 let ka:=level n in let st:=triple ka i t rs v in
 let left:=restAt ka irr (cntA (S n) irr) (k+12) l in
 (p4 (exitSize n)<=Z.of_nat v)%Z -> rs<>[] -> fullRow ka i t rs v 3 ->
 TowerBoth n irr (k+12) (i+24) (t+6) l Rt [root ka 0 0 0] [st] c ->
 exists dst, c -[tm]->+ dst /\ linked3 ka 0 0 i t left Rt rs v dst.
Proof.
 intros ka st left Low R Full Row.
 pose proof Full as (_ & _ & Pass & Ready).
 pose proof Ready as ((P0 & F0) & (P1 & F1) & _ & (Al & Fit)).
 pose proof (fresh_price n rs v (balanceAt ka i t) (balanceAt ka (nextEight i) (twoExtra t))
    (balanceAt ka (twice nextEight i) (twice twoExtra t))
    Low P0 F0 P1 F1) as Fund.
 assert (I1:thrice nextEight i=i+24) by (unfold thrice,twice,nextEight;lia).
 assert (T1:thrice twoExtra t=t+6) by (unfold thrice,twice,twoExtra;lia).
 rewrite I1,T1 in Al,Fit.
 destruct (measure_both _ _ _ _ _ _ _ _ _ _ _ Row Fit Pass Fund) as (dst & Q & Meas).
 rewrite <-I1,<-T1 in Meas.
 destruct Meas as (rs0 & g & gf & a & x & Bs & rho & m & s & inc & E & C & B & T & M & D & Z0).
 fold ka in E,M. fold st in E,M.
 assert (S0a:trainGap st=g) by (rewrite E;reflexivity).
 assert (S1a:backGap st=gf) by (rewrite E;reflexivity).
 pose proof (measure_cycle ka i t rs v g gf rho m s inc ltac:(unfold ka,level;lia)
   R Ready S0a S1a D M) as Values.
 exists dst. split;[exact Q|].
 unfold linked3. cbv zeta. fold st.
 exists g. exists gf,a,x,Bs,rho,m. exists s. exists inc.
 assert (Es:rsOf st=rs0) by (rewrite E;reflexivity). rewrite Es.
 exact (conj E (conj C (conj B (conj T (conj M (conj D (conj Values Z0))))))).
Qed.
Local Opaque lin3e255_run.path tick lin3e41_tow.TInv lin3e369_relay.RelayAt lin3e228_free.Aligned balanceAt.
Theorem short_contact n irr k i t l R rs y r v c edge :
 let ka:=level n in let st:=both3 ka r v in
 let left:=restAt ka irr (cntA (S n) irr) (k+12) l in
 upperTests ka r v ->
 paired n irr k i t l R rs y (shift3 ka 4 r) st c ->
 fullRow ka i t rs y 3 ->
 TowerBoth n irr (k+12) (i+24) (t+6) l R (specs ka 3) [triple ka i t rs y;st] edge ->
 exists dst, edge -[tm]->+ dst /\
 FourthState ka 0 0 i t (length rs) left r v 3
   (stoppedOdd (fourthSize ka) (den R 0inf) dst).
Proof.
 intros ka st left (P & Fund & Narrow & Short & Fit & _)
    (Ne & Low & Sync & Bal & Al & _) Full (_ & U & Rel).
 set (Rt:=runsZ (front3 ka) (zone3 ka st) R).
 assert (One:TowerBoth n irr (k+12) (i+24) (t+6) l Rt [root ka 0 0 0] [triple ka i t rs y] edge).
 { split;[exact (conj (proj1 U) (conj I I))|exact (conj U Rel)]. }
 destruct (meet_refused n irr k i t l Rt rs y edge Low Ne Full One)
    as (mid & Run & Meet).
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (fourth_meet ka 0 0 i t left R rs y _ st v 3 mid K Al Fit P Fund Bal Meet)
    as (src & X & At).
 destruct (fourth_stop ka 0 0 i t left R rs y _ st v 3 src K P Narrow Short At)
    as (dst & Y & Stop).
 exists dst.
 split;[exact (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ Run X) Y)|].
 destruct Full as (_ & _ & Pass & Ready).
 replace (i+24) with (thrice nextEight i) in Pass by (unfold thrice,twice,nextEight;lia).
 replace (t+6) with (thrice twoExtra t) in Pass by (unfold thrice,twice,twoExtra;lia).
 exists rs,y. exact (conj eq_refl (conj Ne (conj Ready (conj Sync (conj Pass Stop))))).
Qed.
