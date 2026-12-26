From L3 Require lin3c9_glue lin3e20_asc lin3e20_zone lin3e221_loop lin3e223_cycle lin3e223_place lin3e224_rear lin3e227_relay lin3e228_free lin3e228_loop lin3e229_facts lin3e230_cross lin3e230_loop lin3e235_link lin3e236_stack lin3e247_paid lin3e255_tick lin3e257_budget lin3e257_measured lin3e258_forecast lin3e273_local lin3e279_rows lin3e279_suffix lin3e280_gap lin3e280_walk lin3e281_clear lin3e282_price lin3e34_tr lin3e36_res lin3e38_up lin3e41_tow lin3e93_sweep lin3e9_inv.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e247_paid lin3e258_forecast lin3e41_tow lin3e279_suffix.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e227_relay lin3e257_budget lin3e20_asc lin3e224_rear lin3e230_loop lin3e9_inv lin3e279_rows lin3e228_loop lin3e273_local lin3e255_tick lin3e236_stack lin3e235_link lin3e230_cross lin3e229_facts lin3e228_free lin3e20_zone lin3e34_tr lin3c9_glue lin3e223_place lin3e280_gap lin3e280_walk lin3e36_res lin3e223_cycle lin3e257_measured lin3e221_loop lin3e282_price lin3e281_clear lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e27_geo.vL lin3e38_k2.kap2K lin3e27_geo.lam2 lin3e27_geo.muL coin lin3e276_trail.left_labels lin3e230_cost.thirdGap forecast rebuild lin3e9_unit.KR balanceAt.
Theorem funded_restart n N k i t l w f ds rs G g gf z rows p b v c j :
 let ka:=level n in let d:=lowD ka w in let r:=balanceAt ka i t in
 let st:lst:=(rs,G,Some g,Some gf) in
 train_room (child_size (f::ds)) p b v ->
 i0K ka+3<=2*k -> i+16=2*k+1 -> 2*fourMore k<=N ->
 window ka i t j -> Aligned ka i t st -> payable d r (brief st) ->
 (exists s m, carryData ka (nextEight i) (twoExtra t) s m /\
    sent_rows (d::f::ds) (st::z::rows) r s m (relayLeft ka N k i t l) p b v c) ->
 exists a R,
 residue (f::ds) p v R /\ (2<=a)%N /\
 (p4 (v+size5 (child_size (f::ds)) p)<=Z.of_N (a-2))%Z /\
 resumed n N k i t l (rebuild (f::ds) (z::rows) (forecast d r (brief st)) a R)
    st (coin d r st) c.
Proof.
 intros ka d r st Tr I0 J L W H F (s & m & C & Bs & u & x & X & Y & M & T).
 assert (D:LvD d) by (apply root_ok;unfold ka,level;lia).
 destruct (paid_room d r rs G g gf D (proj1 H) (proj2 H) F) as (Room & _ & _ & _ & Cap).
 assert (Fit:fits ka r st) by (unfold fits,capSb;apply Z.leb_le;exact Room).
 set (r':=forecast d r (brief st)) in *.
 destruct (unwind (f::ds) (z::rows) r' u x _ p b v c T) as (a & R & Us & S0 & A & Ge & Eq & Gap).
 assert (E:bigToken u x=coin d r st) by exact (child_coin d r rs G g gf u x M).
 destruct (sent_price (f::ds) (z::rows) r' u x _ p b v c Tr T) as (rear & a0 & O & Price).
 pose proof (walk_unique _ _ _ _ _ _ _ S0 (eq_trans (eq_sym O) Eq)) as Same.
 subst a0. rewrite E in Gap. exists a,R. split;[exact S0|]. split;[exact A|]. split;[exact Price|]. rewrite Eq.
 assert (Z0:labelsU ka r rs s m Bs) by exact X.
 pose proof (stacked_loop n N k i t l st s m Bs (coin d r st) _ j Us a R
   I0 J L W H Fit C Z0 Y Ge A Gap Cap) as Return.
 unfold Walk in Return |- *. rewrite btoks_app,ls_app in Return. exact Return.
Qed.
Lemma installed_zone d ds ss R :
 TowD (d::ds) ->
 install (d::ds) ss R=runsZ (dP d) (zoneT (d::ds) ss []) R.
Proof.
 revert d ss. induction ds as [|e ds IH];intros d [|s t] D;try reflexivity.
 - destruct s as [[[xs G] g] gf].
       change (runsZ (dP d) [lvOf (dP d) (xs,G,g,gf)] (install (e::ds) t R)=
        runsZ (dP d) [lvOf (dP d) (xs,G,g,gf)] (runsZ (Pnx (dP d)) (zoneT (e::ds) t []) R)).
   rewrite (IH e t (proj2 (proj2 D))), (proj1 (proj1 (proj2 D))). reflexivity.
Qed.
