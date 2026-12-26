From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_cycle lin3e227_relay lin3e235_link lin3e247_paid lin3e257_budget lin3e257_measured lin3e258_forecast lin3e259_block lin3e263_age lin3e263_live lin3e263_scheme lin3e277_rows lin3e279_rows lin3e280_gap lin3e280_walk lin3e281_clear lin3e281_timing lin3e282_funded lin3e282_links lin3e282_reserve lin3e38_k2 lin3e38_up lin3e41_tow lin3e93_sweep lin3r_rules.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e247_paid lin3e277_rows lin3e258_forecast lin3e41_tow lin3e259_block lin3e263_scheme lin3e263_age.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e227_relay lin3e257_budget lin3e279_rows lin3e235_link lin3e20_zone lin3e280_gap lin3e280_walk lin3e38_k2 lin3e223_cycle lin3e257_measured lin3e221_loop lin3e281_timing lin3e282_links lin3e282_reserve lin3e263_live lin3e281_clear lin3e282_funded lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque coin forecast lin3e9_unit.KR Pnx balanceAt rebuild.
Theorem rejoin n N l w f ds s t A b Q top span v c :
 let ka:=level n in let d:=lowD ka w in let tower:=d::f::ds in
 let mode:=established A 1 b in let r:=currentR ka A Q in
 let r':=forecast d r (brief s) in
 2<=A -> TowD tower -> TInv tower (s::t) -> Firstd d r (rsOf s) ->
 timed tower (s::t) mode Q top -> stop_checks tower mode Q r top ->
 (exists a R, residue (f::ds) span v R /\ (2<=a)%N /\
   (p4 (v+size5 (child_size (f::ds)) span)<=Z.of_N (a-2))%Z /\
   resumed n N (pairsAt A Q) (indexAt A Q) (waitingAt A Q) l
    (rebuild (f::ds) t r' a R) s (coin d r s) c) ->
 exists a R dst, residue tower span v R /\ (2<=a)%N /\ c -[tm]->+ dst /\
   LiveInv n N l R tower A 1 b (Q+1) (empty_top top a) dst.
Proof.
 intros ka d tower mode r r' HA D H F X B
   (a & R & E & G & Price & _ & _ & mid & dst & token & _ & Run & Move & End).
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (funded_top d (f::ds) ka 1 span v a K eq_refl D Price) as Cap.
 pose proof (proj1 (tower_links d (f::ds) mode Q r top s t a D (hres2_K ka K) H F X B Cap)) as U.
 pose proof (retained_dates tower (s::t) mode Q top r a X B) as Z0.
 exists a,R,dst. split;[exact E|]. split;[exact G|].
 split;[exact (progress_trans _ _ _ _ Run Move)|].
 refine (enter_live n N l R (ka+5) (ka+6) w (f::ds)
   (cleared tower (s::t) r a) A 1 b (Q+1) _ dst D Z0 _).
 split;[exact U|].
 replace (pairsAt A (Q+1)) with (fourMore (pairsAt A Q)) by (unfold fourMore,pairsAt;lia).
 replace (indexAt A (Q+1)) with (nextEight (indexAt A Q)) by
   (clear - HA;unfold indexAt,nextEight,pairsAt;lia).
 replace (waitingAt A (Q+1)) with (twoExtra (waitingAt A Q)) by
   (clear - HA;unfold waitingAt,twoExtra;lia).
 split;[exact (proj1 End)|].
 change (Relay n N (fourMore (pairsAt A Q)) (nextEight (indexAt A Q)) (twoExtra (waitingAt A Q)) l
   (den (runsZ (dP d) (zoneT tower (cleared tower (s::t) r a) []) R) 0inf) dst).
 rewrite <-(installed_zone d (f::ds) _ R D),installed. exact (proj2 End).
Qed.
