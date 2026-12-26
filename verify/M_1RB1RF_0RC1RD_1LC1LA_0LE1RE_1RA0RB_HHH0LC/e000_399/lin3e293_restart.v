From BusyCoq Require Helper Individual62 TM.
From L3 Require lin3b2_rle lin3c9_glue lin3e20_asc lin3e221_loop lin3e223_cycle lin3e223_place lin3e224_rear lin3e227_relay lin3e228_free lin3e228_loop lin3e229_facts lin3e230_cross lin3e230_loop lin3e235_link lin3e236_stack lin3e255_tick lin3e257_budget lin3e257_measured lin3e258_forecast lin3e273_local lin3e277_rows lin3e279_rows lin3e280_gap lin3e292_room lin3e293_unwind lin3e34_tr lin3e36_res lin3e38_up lin3e41_tow lin3e9_inv lin3m2_ahalf lin3r_round lin3r_rules.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e277_rows lin3e258_forecast lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e227_relay lin3e257_budget lin3e20_asc lin3e224_rear lin3e230_loop lin3e9_inv lin3e279_rows lin3e228_loop lin3e273_local lin3e255_tick lin3e236_stack lin3e235_link lin3e230_cross lin3e229_facts lin3e228_free lin3e34_tr lin3c9_glue lin3e223_place lin3e280_gap lin3e36_res lin3e223_cycle lin3e257_measured lin3e221_loop lin3m2_ahalf lin3e292_room lin3e293_unwind.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque coin lin3e276_trail.left_labels lin3e230_cost.thirdGap forecast rebuild lin3e9_unit.KR balanceAt receipt.
Theorem direct_restart n N k i t l w f ds rs G g gf z rows Rt p c j :
 let ka:=level n in let d:=lowD ka w in let r:=balanceAt ka i t in
 let st:lst:=(rs,G,Some g,Some gf) in
 separation (child_size (f::ds)) p -> WOv (S (S p)) *> 0inf=den Rt 0inf ->
 i0K ka+3<=2*k -> i+16=2*k+1 -> 2*fourMore k<=N ->
 window ka i t j -> Aligned ka i t st -> payable d r (brief st) ->
 (exists s m, carryData ka (nextEight i) (twoExtra t) s m /\
    stopped_rows (d::f::ds) (st::z::rows) r s m (relayLeft ka N k i t l) Rt c) ->
 let r':=forecast d r (brief st) in let answer:=receipt (f::ds) (z::rows) r' p in
 exists R mid, rebuilt_tail (f::ds) p answer R /\ c -[tm]->+ mid /\
 resumed n N k i t l (rebuild (f::ds) (z::rows) r' (snd answer) R) st (coin d r st) mid.
Proof.
 intros ka d r st Sep Suffix I0 J L W H F (s & m & C & Bs & u & x & X & Y & M & T).
 assert (D:LvD d) by (apply root_ok;unfold ka,level;lia).
 destruct (paid_room d r rs G g gf D (proj1 H) (proj2 H) F) as (Room & _ & _ & _ & Cap).
 assert (Fit:fits ka r st) by (unfold fits,capSb;apply Z.leb_le;exact Room).
 set (r':=forecast d r (brief st)) in *.
 destruct (direct_unwind (f::ds) (z::rows) r' u x _ Rt p c Sep Suffix T)
    as (R & R0 & Us & b & F0 & Ge & A & Path & Gap).
 assert (E:bigToken u x=coin d r st) by exact (child_coin d r rs G g gf u x M).
 rewrite E in Gap. exists R,(Walk (ls (relayLeft ka N k i t l) (btoks Bs)) Us b R0).
 split;[exact F0|]. split;[exact Path|].
 assert (Z0:labelsU ka r rs s m Bs) by exact X.
 pose proof (stacked_loop n N k i t l st s m Bs (coin d r st) _ j Us b R0
   I0 J L W H Fit C Z0 Y Ge A Gap Cap) as Return.
 unfold Walk in Return |- *. rewrite btoks_app,ls_app in Return. exact Return.
Qed.
