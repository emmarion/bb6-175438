From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e228_loop lin3e229_window lin3e236_fresh lin3e245_window lin3e257_measured lin3e262_seed lin3e289_lower lin3e368_opening lin3e369_depth lin3e374_dates lin3e386_fund lin3e386_row lin3e388_link lin3e389_date lin3e390_bits lin3e390_depth lin3e390_edge lin3e390_guard lin3e391_margin lin3e391_range lin3e391_test lin3e40_w4 lin3e42_fast lin3e93_sweep lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e40_w4 lin3e42_fast lin3e221_loop lin3e262_seed lin3e368_opening lin3e386_fund.
Import ListNotations.
From L3 Require Import lin3e289_lower lin3e390_depth lin3e236_fresh lin3e257_measured lin3e228_loop lin3e229_window lin3e245_window lin3e369_depth lin3e374_dates lin3e386_row lin3e388_link lin3e389_date lin3e390_bits lin3e390_edge lin3e390_guard lin3e391_range lin3e391_margin lin3e391_test lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma early_clock n irr l R ts w xs b y src :
 let ka:=level n in let ds:=threeD ka 3 in
 length ts=30 -> length xs=6 ->
 TowerBoth n irr (pairsB irr 8 48) (indexB irr 8 48) (waitB irr 8 48)
   l R ds [freshL ts w;freshL xs b;row4 y] src ->
 DatedBoth n irr l R ds 8 highMode 48 (empty_fields y) src.
Proof.
 intros ka ds A B T.
 refine (enter_both n irr l R (ka+5) (ka+6) 3 [middle ka 3;highD ka]
   [freshL ts w;freshL xs b;row4 y] 8 highMode 48 (empty_fields y) src
    (sizes_ok ka 3 3 ltac:(unfold ka,level;lia)) _ T).
 exact (conj (conj I (conj eq_refl A))
    (conj (conj I (conj eq_refl B)) (conj (conj I (conj eq_refl eq_refl)) (conj eq_refl eq_refl)))).
Qed.
Lemma block_clock :
 synced 2 highMode 48 63 /\ covers 0 2 highMode 48 63 2590 /\ covers 0 2 highMode 48 64 2590.
Proof. vm_compute. repeat split;try lia;try discriminate. Qed.
Local Opaque lin3e283_scheme.rows_at lin3e283_scheme.scheduled lin3e41_tow.TInv lin3e227_relay.balanceAt outputB short_column covers.
Theorem one_block n irr l R y src :
 let ka:=level n in let D:=highTable ka in let ds:=threeD ka 3 in
 let e:=returnSize n in let top:=empty_fields y in
 let out:=outputB 2 D ka irr highMode 8 48 top 63 in
 branch n=false -> lifts ka 3 -> lifts3 ka 3 ->
 window ka (indexB irr 8 48) (waitB irr 8 48) 75 ->
 (p4 (S e)<=Z.of_nat y<=16*p4 e)%Z ->
 c0 -[tm]->+ src -> DatedBoth n irr l R ds 8 highMode 48 top src ->
 first_request ds (D 3) highMode 48 63 /\
 short_column 2 D highMode 111 (remB ka irr 8 111) e out /\
 exists dst,c0 -[tm]->+ dst /\ at_request n irr l R ds 8 highMode 111 out dst.
Proof.
 intros ka D ds e top out Br L M W Y Path Start.
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (high_uniform ka K L M) as G.
 destruct block_clock as (Sync & B & C).
 pose proof (call111 (lowD ka 3) (middle ka 3) (highD ka) (D 3)) as Full.
 pose proof (sizes_ok ka 3 3 K) as T.
 destruct (priced_request 2 n irr l R 3 (ka+7) (ka+8) 3 0 0 0 8 highMode 48
    top src 13 63 2590%Z c0 ltac:(lia) T G Sync Full B ltac:(lia) ltac:(lia)
    W (span_room n irr 8 48 75 63 W ltac:(lia)) Path Start) as [Early Run].
 split;[exact Early|]. split;[|exact Run].
 destruct (return_spacing n Br) as (Low & Up & _).
 exact (column_test 2 n irr l R 3 (ka+7) (ka+8) 3 0 0 0 8 highMode 48
    src 12 63 2590%Z e y ltac:(lia) T G Sync Full C ltac:(lia) W eq_refl eq_refl
    (lvg4_K ka K) (regA_PL ka 3 K) Low Up Y Start).
Qed.
