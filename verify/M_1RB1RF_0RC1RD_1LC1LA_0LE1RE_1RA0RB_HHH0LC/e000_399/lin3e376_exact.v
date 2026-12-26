From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e228_free lin3e228_loop lin3e227_relay lin3e223_cycle lin3e255_tick lin3e223_place lin3e221_loop lin3e228_capacity lin3e229_facts lin3e38_up lin3e137_cnt lin3e369_depth lin3e368_origin lin3e235_refresh lin3e20_asc lin3e9_ret lin3e36_res lin3r_rules lin3e230_fire lin3e236_back lin3e236_fresh lin3e235_gaps lin3e236_place lin3e236_deposit lin3e375_walk lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem resume_exact n irr k i t l st Rt z src :
 let ka:=level n in let left:=restAt ka irr (cntA (S n) irr) k l in
 i0K ka+4<=firstIndex irr k -> relayIndex irr k i ->
 2*fourMore k<=cntA (S n) irr -> window ka i t 2 ->
 Aligned ka i t st -> lin3e229_facts.fits ka (balanceAt ka i t) st ->
 placed3 ka 0 0 i t left Rt st z src ->
 exists a h rs dst, (p4 (third ka)<=2*Z.of_N (a-2))%Z /\
 (p4 z<=3*Z.of_nat h)%Z /\ issued ka i t st a h /\
 rs=rebuilt ka (balanceAt ka i t) st /\ length rs=length (rsOf st) /\ src -[tm]->+ dst /\
 TowerBoth n irr (fourMore k) (nextEight i) (twoExtra t) l (stored3 ka h Rt)
   [root ka 0 0 0] [freshL rs (N.to_nat a)] dst.
Proof.
 intros ka left I0 Id J W Al Fit (g & gf & u & x & Bs & rho & m & s & inc & h &
   St & C & L & T0 & Fire & B & Space & Y & Eq & ->).
 set (a:=deposit s m inc) in *.
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (window_both _ _ _ _ _ _ I0 Id W) as F.
 pose proof (window_checks ka i t 2 K W) as Checks.
 pose proof (Checks 0 ltac:(lia)) as (G & _). rewrite !Nat.add_0_r in G.
 assert (C1:checkAt ka (nextEight i) (twoExtra t)).
 { unfold nextEight,twoExtra. replace (S (S t)) with (t+2*1) by lia. exact (Checks 1 ltac:(lia)). }
 assert (T:gates ka (nextEight (nextEight i)) (twoExtra (twoExtra t))).
 { unfold nextEight,twoExtra. replace (i+8+8) with (i+8*2) by lia.
   replace (S (S (S (S t)))) with (t+2*2) by lia. exact (proj1 (Checks 2 ltac:(lia))). }
 destruct (refresh_ok ka i t st a K G C1 Al Fit Space) as (Aligned' & Len & _).
 assert (U:ge2 ([a]++Bs)) by (constructor;[unfold a,deposit,bigToken;lia|exact T0]).
 assert (R:(2<=ret3 ka)%N) by (unfold ret3;lia).
 pose proof (gaps_reset _ _ _ _ _ _ a (stored3 ka h Rt) L) as Gap.
 assert (H:gapsR [a] ([S0]^^(N.to_nat (ret3 ka-2)) *> den (out3 ka h Rt) 0inf) =
    [S0]^^(N.to_nat (a-2)) *> den (stored3 ka h Rt) 0inf) by reflexivity.
 rewrite <- H, <- lin3e9_ret.gapsR_app in Gap.
 destruct (lift_walk n irr k _ (nextEight i) (twoExtra t) l (out3 ka h Rt) u x (ret3 ka) ([a]++Bs) _
    I0 ltac:(unfold relayIndex in Id;unfold nextEight;lia) J F (le_n _) (proj1 C1) T C R U Gap)
    as (dst & Run & Next).
 exists a,h,(rebuilt ka (balanceAt ka i t) st),dst. split;[exact B|]. split;[exact Y|].
 split.
 - exists g. exists gf,rho,m. exists s. exists inc. exact (conj St (conj Fire (conj eq_refl Eq))).
 - split;[reflexivity|]. rewrite <-as_fresh. exact (conj Len (conj Run (conj (conj (proj1 Aligned') (conj I I)) (conj Aligned' Next)))).
Qed.
