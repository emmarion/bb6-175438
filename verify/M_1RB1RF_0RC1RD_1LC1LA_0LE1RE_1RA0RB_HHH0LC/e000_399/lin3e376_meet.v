From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e228_loop lin3e227_relay lin3e255_tick lin3e221_loop lin3e38_up lin3e236_turns lin3e229_window lin3e137_cnt lin3e369_depth lin3e368_origin lin3e228_two lin3r_rules lin3e372_split lin3e236_fresh lin3e226_space lin3e375_measure lin3e237_amount lin3e237_meet lin3e237_cycle lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem meet_both n irr k i t l Rt rs v c :
 let ka:=level n in let st:=triple ka i t rs v in
 let left:=restAt ka irr (cntA (S n) irr) (k+12) l in
 (p4 (exitSize n)<=Z.of_nat v)%Z -> rs<>[] ->
 lifts ka 3 -> window ka i t 5 ->
 S (S (length rs))<=17*2 -> 2*(k+12)<=cntA (S n) irr ->
 TowerBoth n irr k i t l Rt [root ka 0 0 0] [freshL rs v] c ->
 fullRow ka i t rs v 3 /\
 exists dst, c -[tm]->+ dst /\ linked3 ka 0 0 i t left Rt rs v dst.
Proof.
 intros ka st left Low R L W B0 J H.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (fresh_refusal 5 n irr k i t l Rt rs v c 2 3 ltac:(lia) ltac:(change(3<4);lia)
    L W (le_n _) B0 J H) as (Full & _ & _ & mid & P & Row).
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
 split;[exact Full|].
 exists dst. split;[exact (progress_trans _ _ _ _ P Q)|].
 unfold linked3. cbv zeta. fold st.
 exists g. exists gf,a,x,Bs,rho,m. exists s. exists inc.
 assert (Es:rsOf st=rs0) by (rewrite E;reflexivity). rewrite Es.
 exact (conj E (conj C (conj B (conj T (conj M (conj D (conj Values Z0))))))).
Qed.
