From BusyCoq Require Helper TM.
From L3 Require lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3c3_marker lin3e9_inv.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e228_free lin3e228_loop lin3e227_relay lin3e223_cycle.
Import ListNotations.
From L3 Require Import lin3e255_tick lin3e223_place lin3e221_loop lin3e228_capacity lin3e229_facts lin3e38_up lin3e229_test lin3e137_cnt lin3e369_depth lin3e368_origin lin3e230_cross lin3e235_gaps lin3e235_refresh lin3e371_row lin3e20_asc lin3e20_zone lin3e230_loop lin3e38_fin lin3e203_ret lin3e359_return lin3e34_tr lin3e25_body lin3e216_room lin3e36_res lin3e224_rear lin3r_round lin3r_rules lin3e233_middle lin3e233_word lin3e233_mark lin3e233_train lin3e230_fire lin3e230_cost lin3e232_high lin3e232_short lin3e232_train lin3e373_return lin3e373_lift lin3e371_drain lin3e371_end lin3e224_cross lin3e239_mass lin3e375_limit lin3e407_ledger lin3e366_drop lin3e366_train lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition pricedAt_tag ka i t left st e h r dst :=
 let z:=jumpSize ka e in
 exists u x Bs v f,
 carryData ka (nextEight i) (twoExtra t) u x /\
 labelsU ka (balanceAt ka i t) (rsOf st) u x Bs /\ ge2 Bs /\
 (p4 (S z)<=Z.of_nat v<=120*p4 z /\ Z.of_nat h-power z<=Z.of_nat f<=Z.of_nat h /\ Z.of_nat f mod 4=Z.of_nat h mod 4)%Z /\
 dst=lin3w_wipe.CHr (ls (relayLeft ka 0 0 i t left) (btoks Bs)) [2;v] [Tp] (end_train z f r).
Theorem priced_db_tag ka i t left Rt st v c w e h r :
 3<=ka -> Aligned ka i t st -> lin3e229_facts.fits ka (balanceAt ka i t) st ->
 scales3 (third ka) (e-2) -> stored e h r Rt ->
 (2*power (jumpSize ka e)<=Z.of_nat h)%Z ->
 passesU ka w (balanceAt ka i t) st -> tooShort ka st ->
 smallWindow ka (balanceAt ka i t) st ->
 thirdStop ka 0 0 i t left Rt st v c ->
 exists dst, c -[tm]->* dst /\ pricedAt_tag ka i t left st e h r dst.
Proof.
 intros K Al Fit Scale Tail Budget Pass Short Small
   (rs & g & gf & u & x & Bs & rho & m & s & inc & E & C & L & T & J & V & H & ->).
 subst st. destruct Pass as (Y & _).
 assert (F:(0<=thirdGap (upperP ka) gf)%Z) by (clear - V;lia).
 pose proof (proj2 (proj2 (proj1 (high_last _ _ _ K Al Fit)))) as Cap.
 assert (Bound:(Z.of_N (Z.to_N (thirdGap (upperP ka) gf))<=p4 (third ka))%Z).
 { change (2*thirdGap (upperP ka) gf<p4 (third ka))%Z in Short. clear - Short F. lia. }
 pose proof (fired_mass ka _ _ _ _ _ _ _ K Cap Y J Bound) as Mass.
 pose proof (fired_middle ka _ _ _ _ _ _ gf K J Y Small F Short) as M.
 destruct (odd_word (third ka) _ _ _ _ ltac:(destruct Scale;lia) H M) as (W & RepW & Eq).
 destruct (train_return _ _ _ _ _ h Scale M RepW Budget) as (((Lo & Hi) & Cost) & Path).
 unfold stored,trainE in Tail. replace (e-1) with (S (e-2)) in Tail by (destruct Scale;lia).
 rewrite <-Tail,Eq.
 match goal with |- context [cfgS _ _ ?l ?j _] =>
 destruct (Path l j r) as (y & (Low & Price) & Run) end.
 rewrite Nat2N.id in Run. eexists. split;[exact Run|].
 match type of Cost with Z.of_nat ?f = _ => exists u,x,Bs,y,f end.
 split;[exact C|]. split;[exact L|]. split;[exact T|]. split;[|reflexivity].
 split;[split;[exact Low|]|].
 - rewrite Price,Nat2N.id. apply mass_limit;[exact Scale|exact M|exact RepW|
   exact (proj1 (proj2 (proj2 H)))|clear - Mass;lia].
 - match type of Cost with context [billD ?z (valueD ?p ?I)] => pose proof (bill_mod z p I) as Zero end.
   unfold jumpSize. clear - Cost Lo Hi Zero. lia.
Qed.
Definition returnedBounds_tag n irr k i t l st e h r src :=
 let ka:=level n in
 exists v f Rt dst,
 (p4 (S (jumpSize ka e))<=Z.of_nat v<=120*p4 (jumpSize ka e) /\ Z.of_nat h-power (jumpSize ka e)<=Z.of_nat f<=Z.of_nat h /\ Z.of_nat f mod 4=Z.of_nat h mod 4)%Z /\
 jumpRear ka e f r Rt /\
 let fresh:=refresh ka (balanceAt ka i t) (rsOf st) (N.of_nat v) in
 length (rsOf fresh)=length (rsOf st) /\
 src -[tm]->+ dst /\
 forall a b w tail,
 TowerBoth n irr (fourMore k) (nextEight i) (twoExtra t) l Rt
    (root ka a b w::tail) [fresh] dst.
Theorem resume_priced_tag n irr k i t l st e h r src :
 let ka:=level n in let left:=restAt ka irr (cntA (S n) irr) k l in
 i0K ka+4<=firstIndex irr k -> relayIndex irr k i ->
 2*fourMore k<=cntA (S n) irr -> window ka i t 2 ->
 Aligned ka i t st -> lin3e229_facts.fits ka (balanceAt ka i t) st ->
 Fin r -> scales3 (third ka) (e-2) ->
 pricedAt_tag ka i t left st e h r src ->
 returnedBounds_tag n irr k i t l st e h r src.
Proof.
 intros ka left I0 Id J W Al Fit R Scale (u & x & Bs & v & f & Data & Labels & GE & ((Low & High) & Cost) & ->).
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (window_both _ _ _ _ _ _ I0 Id W) as F.
 pose proof (window_checks ka i t 2 K W) as Checks.
 pose proof (Checks 0 ltac:(lia)) as (G & _). rewrite !Nat.add_0_r in G.
 assert (C1:checkAt ka (nextEight i) (twoExtra t)).
 { unfold nextEight,twoExtra. replace (S (S t)) with (t+2*1) by lia. exact (Checks 1 ltac:(lia)). }
 assert (T:gates ka (nextEight (nextEight i)) (twoExtra (twoExtra t))).
 { unfold nextEight,twoExtra. replace (i+8+8) with (i+8*2) by lia.
   replace (S (S (S (S t)))) with (t+2*2) by lia. exact (proj1 (Checks 2 ltac:(lia))). }
 set (z:=jumpSize ka e) in *.
 assert (V:3<=v).
 { pose proof (compare_p4 1 (S z) ltac:(lia)) as B. change (4<=p4 (S z))%Z in B. lia. }
 assert (Space:(B0of (upperP ka) (M2K ka)<=Z.of_N (N.of_nat v-2))%Z).
 { replace (N.of_nat v-2)%N with (N.of_nat (v-2)) by lia.
   refine (upper_space ka 10 v K (le_n _) (Z.le_trans _ _ _ (compare_p4 _ _ _) Low)).
   unfold z,jumpSize,sizeD,z3,throughD,endHeight,third,qHigh,upperP,Pnx. lia. }
 destruct (refresh_ok ka i t st (N.of_nat v) K G C1 Al Fit Space) as (B & Len & _).
 assert (H:Fin (mk6 *> end_train z f r)).
 { unfold end_train. apply Fin_app. apply Fin_pow. apply Fin_trainR.
   apply Fin_app. apply Fin_pow. exact R. }
 destruct H as (Rt & Eq).
 pose proof (gaps_reset _ _ _ _ _ _ (N.of_nat v) Rt Labels) as Gap.
 rewrite <-Eq in Gap. replace (N.to_nat (N.of_nat v-2)) with (v-2) in Gap by lia.
 destruct (lift_saved n irr k _ (nextEight i) (twoExtra t) l (end_train z f r) u x v Bs _
    I0 ltac:(unfold relayIndex in Id;unfold nextEight;lia) J F (le_n _) (proj1 C1) T Data V GE Gap)
    as (dst & Run & Next).
 exists v,f,Rt,dst. split;[exact (conj (conj Low High) Cost)|]. split;[exact Eq|].
 split;[exact Len|]. split;[exact Run|]. intros a b w tail.
 destruct tail;exact (conj (conj (proj1 B) (conj I I)) (conj B Next)).
Qed.
