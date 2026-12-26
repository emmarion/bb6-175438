From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e228_loop lin3e227_relay.
Import ListNotations.
From L3 Require Import lin3e255_tick lin3e221_loop lin3e236_turns lin3e229_window lin3e137_cnt lin3e369_depth lin3e368_origin lin3e228_two lin3e216_room lin3r_rules lin3e236_back lin3e372_split lin3e236_fresh lin3e236_place lin3e236_deposit lin3e226_space lin3e375_measure lin3e375_forecast lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition deferred n irr k i t l Rt rs v z c :=
 let ka:=level n in let st:=triple ka i t rs v in
 let j:=i+24 in let u:=t+6 in let left:=restAt ka irr (cntA (S n) irr) (k+12) l in
 exists mid dst, fullRow ka i t rs v 3 /\ c -[tm]->+ mid /\
 TowerBoth n irr (k+12) j u l Rt [root ka 0 0 0] [st] mid /\
 delayedGap ka j u st z /\ mid -[tm]->+ dst /\ placed3 ka 0 0 j u left Rt st z dst.
Theorem delay_branch n irr k i t l Rt rs v z c :
 let ka:=level n in
 (exitSize n<=z /\ front3 ka+5<=z<=front3 ka+front3 ka) ->
 (p4 z<=Z.of_nat v<=120*p4 z)%Z -> lifts ka 3 -> window ka i t 5 ->
 S (S (length rs))<=17*2 -> 2*(k+12)<=cntA (S n) irr ->
 TowerBoth n irr k i t l Rt [root ka 0 0 0] [freshL rs v] c ->
 deferred n irr k i t l Rt rs v z c.
Proof.
 intros ka (A & D & Upper) (Low & Cap) L W B J H.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (fresh_refusal 5 n irr k i t l Rt rs v c 2 3 ltac:(lia) ltac:(change(3<4);lia)
    L W (le_n _) B J H) as (Full & _ & _ & mid & P & Row).
 pose proof Full as (_ & _ & Pass & Ready).
 pose proof Ready as ((P0 & F0) & (P1 & F1) & _ & (Al & Fit)).
 pose proof (fresh_price n rs v (balanceAt ka i t) (balanceAt ka (nextEight i) (twoExtra t))
    (balanceAt ka (twice nextEight i) (twice twoExtra t))
    (Z.le_trans _ _ _ (compare_p4 _ _ A) Low) P0 F0 P1 F1) as Fund.
 assert (I1:thrice nextEight i=i+24) by (unfold thrice,twice,nextEight;lia).
 assert (T1:thrice twoExtra t=t+6) by (unfold thrice,twice,twoExtra;lia).
 rewrite I1,T1 in Al,Fit.
 destruct (measure_both _ _ _ _ _ _ _ _ _ _ _ Row Fit Pass Fund) as (m & Q & Meas).
 destruct (place3 n 0 0 (i+24) (t+6) _ _ _ v m 3 z D Low Pass Meas) as (dst & Path & Place).
 pose proof Place as (g & gf & uu & x & Bs & rho & m0 & s & inc & h & Eq & _ & _ & _ & Fire & _ & _ & Y & G & _).
 assert (Issued:issued ka (i+24) (t+6) (triple ka i t rs v) (deposit s m0 inc) h).
 { exists g. exists gf,rho,m0. exists s. exists inc. exact (conj Eq (conj Fire (conj eq_refl G))). }
 rewrite <-I1,<-T1 in Issued.
 pose proof (seed_delay _ _ _ _ _ _ _ z K Upper Cap Ready Issued Y) as Delay.
 rewrite I1,T1 in Delay.
 exists mid,dst. exact (conj Full (conj P (conj Row (conj Delay (conj (progress_trans _ _ _ _ Q Path) Place))))).
Qed.
