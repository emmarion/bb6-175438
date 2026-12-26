From L3 Require lin3e221_loop lin3e228_loop lin3e229_window lin3e245_window lin3e257_measured lin3e262_seed lin3e267_law lin3e272_lift lin3e273_local lin3e368_opening lin3e374_dates lin3e386_fund lin3e388_link lin3e389_date lin3e390_depth lin3e390_guard lin3e391_column lin3e391_front lin3e391_margin lin3e391_range lin3e392_budget lin3e392_tune lin3e40_w4 lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e40_w4 lin3e221_loop lin3e262_seed lin3e368_opening lin3e386_fund.
Import ListNotations.
From L3 Require Import lin3e390_depth lin3e257_measured lin3e228_loop lin3e229_window lin3e245_window lin3e374_dates lin3e388_link lin3e389_date lin3e390_guard lin3e391_range lin3e391_margin lin3e267_law lin3e272_lift lin3e273_local lin3e391_column lin3e391_front lin3e392_budget lin3e392_tune lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e283_scheme.rows_at lin3e283_scheme.scheduled lin3e41_tow.TInv lin3e227_relay.balanceAt outputB lin3e391_test.short_column lin3e390_bits.covers column_input payable.
Theorem block_payment n irr l R y src w :
 let ka:=level n in let D:=highTable ka in let ds:=threeD ka 3 in
 let e:=returnSize n in let top:=empty_fields y in
 let out:=outputB 2 D ka irr highMode 8 48 top 63 in
 branch n=false -> lifts ka 3 -> lifts3 ka 3 ->
 frozenLifts (contactWidth ka) (ka+9) w (target ka 1) ->
 window ka (indexB irr 8 48) (waitB irr 8 48) 75 ->
 (p4 (S e)<=Z.of_nat y<=16*p4 e)%Z ->
 DatedBoth n irr l R ds 8 highMode 48 top src ->
 payable (tuned ka w) (column_input 2 D highMode 111 (remB ka irr 8 111)) out.
Proof.
 intros ka D ds e top out Br L M Gate W Y Start.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct block_clock as (Sync & B & C).
 pose proof (call111 (lowD ka 3) (middle ka 3) (highD ka) (D 3)) as Full.
 destruct (column_budget 2 n irr l R 3 (ka+7) (ka+8) 3 0 0 0 8 highMode 48
    src 12 63 2590%Z y ltac:(lia) (sizes_ok ka 3 3 K) (high_uniform ka K L M)
    Sync Full C ltac:(lia) W eq_refl eq_refl (lvg4_K ka K) Start) as [H Eq].
 pose proof (tuned_payment ka w e _ y K Gate (proj1 (return_spacing n Br)) (proj1 Y) H) as P.
 refine (eq_ind_r (fun z=>payable (tuned ka w) (fst z) (snd z)) P Eq).
Qed.
