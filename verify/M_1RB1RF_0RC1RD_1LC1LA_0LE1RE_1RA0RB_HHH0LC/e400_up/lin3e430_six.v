From BusyCoq Require Individual62 TM.
From L3 Require lin3e213_train lin3e221_loop lin3e230_cost lin3e245_window lin3e257_budget lin3e257_jump lin3e258_scale lin3e261_birth lin3e267_class lin3e267_law lin3e272_lift lin3e281_clear lin3e288_class lin3e288_profile lin3e368_opening lin3e372_entry lin3e374_dates lin3e386_fund lin3e388_link lin3e390_depth lin3e390_edge lin3e391_column lin3e391_top lin3e409_rows lin3e419_tune lin3e41_tow lin3e420_clock lin3e420_room lin3e421_budget lin3e423_amount lin3e424_lifts lin3e425_enter lin3e426_rows lin3e427_room lin3e427_wide lin3e428_rows lin3e429_six lin3e430_guard lin3e93_sweep lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e221_loop lin3e368_opening lin3e386_fund lin3e213_train.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e257_jump lin3e390_depth lin3e245_window lin3e372_entry lin3e388_link lin3e390_edge lin3e267_law lin3e272_lift lin3e409_rows lin3e374_dates lin3e281_clear lin3e391_top lin3e391_column lin3e261_birth lin3e267_class lin3e258_scale lin3e419_tune lin3e420_clock lin3e420_room lin3e421_budget lin3e423_amount lin3e424_lifts lin3e425_enter lin3e426_rows lin3e427_room lin3e427_wide lin3e428_rows lin3e429_six lin3e430_guard lin3e288_class lin3e230_cost lin3e288_profile lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma cleared_payment d r prev v x out h :
 LvD d -> fixedClass d -> regular d -> ad_gates d ->
 top_budget d r (empty_top prev v) 4 ->
 (x,out)=jumpR d r (empty_top prev v) 3 ->
 past_short d h out -> missing_reserve d (x,out) ->
 allowed d x out.
Proof.
 intros L K A G T E [Wide _] [Slim _].
 rewrite empty_amount in T,E.
 destruct (cleared_ad _ _ _ _ L K A G T) as [M Gate].
 rewrite <-E in M,Gate. cbn [fst snd] in Slim,Gate.
 destruct out as [[[i Z0] [g|]] [f|]];try contradiction.
 change (p4 (S h)<=2*thirdGap (dP d) f)%Z in Wide.
 pose proof (four_pos (S h)).
 split;[exact M|]. split;[exact (proj1 Slim)|]. split;[lia|exact Gate].
Qed.
Definition ready_loose n p w chunks idx wait :=
 let ka:=level n in let irr:=branch n in let D:=payTable ka w in
 let ds:=descriptors 3 D in let h:=height (threeD ka 3) (returnSize n) p in
 chunks=2*pairsB irr 24 591 /\ idx=indexB irr 24 591 /\ wait=waitB irr 24 591 /\
 first_request ds (D 4) fourMode 336 255 /\
 exists l R v u src dst,
 let prev:=outputB 3 D ka irr fourMode 24 144 (brief (seedRow (D 3) u)) 191 in
 let top:=empty_top prev v in let out:=outputB 3 D ka irr fourMode 24 336 top 255 in
 offer_band h u /\ capped_bare ds h v R /\
 DatedBoth n irr l R ds 24 fourMode 336 top src /\ c0 -[tm]->+ src /\
 let r:=remB ka irr 24 591 in
 column_fits 3 D fourMode 591 r /\ past_short (D 3) (bare_size ds h-2) out /\
 missing_reserve (D 3) (column_input 3 D fourMode 591 r,out) /\
 allowed (D 3) (column_input 3 D fourMode 591 r) out /\
 c0 -[tm]->+ dst /\ at_request n irr l R ds 24 fourMode 591 out dst.
Local Opaque lin3e283_scheme.scheduled lin3e283_scheme.rows_at outputB at_request column_input TInv lin3e227_relay.balanceAt jumpR past_short missing_reserve.
Theorem ready_four n p w chunks idx wait :
 let ka:=level n in let irr:=branch n in let D:=payTable ka w in
 2<=n -> initialTests n -> lifts3 ka 3 ->
 frozenLifts (contactWidth ka) (ka+9) w (target ka 1) ->
 ad_gates (D 3) -> loose_request n p w chunks idx wait ->
 ready_loose n p w chunks idx wait.
Proof.
 intros ka irr D N Test M Gate G (C & I & V & First & l & R & v & u & src & dst &
     Offer & Train & Start & Path & Fits & Wide & Gap & Run & At).
 assert (K:3<=ka) by (unfold ka,level;lia).
 set (ds:=descriptors 3 D).
 set (h:=height (threeD ka 3) (returnSize n) p).
 destruct bare_clock as (Clock & _ & Cover).
 assert (L:LvD (D 3)) by exact (fifth_ok ka (ka+11) (ka+12) 3 K).
 destruct (visit_budget 3 3 n irr l R 3 (ka+7) (ka+8) 3 (ka+9) (ka+10) w
   24 fourMode 336 src 95 255 12200%Z _ ltac:(lia)
   (four_ready ka w K) (four_uniform ka w K (proj2 Test) M Gate) Clock
   (call591 (D 0) (D 1) (D 2) (D 3) (D 4)) Cover ltac:(lia)
   (bare_window n N Test) eq_refl eq_refl L Start) as (Fit & Pay & Eq).
 assert (Class:fixedClass (D 3)) by
   exact (proj2 (proj2 (proj2 (ch45_K ka (ka+9) (ka+10) w (ka+11) (ka+12) 3 K)))).
 pose proof (cleared_payment (D 3) _ _ _ _ _ _ L Class (standard_regular ka 3 3 w 3 K)
     G Pay Eq Wide Gap) as Permit.
 split;[exact C|]. split;[exact I|]. split;[exact V|]. split;[exact First|].
 exists l,R,v,u,src,dst. exact (conj Offer (conj Train (conj Start (conj Path
   (conj Fit (conj Wide (conj Gap (conj Permit (conj Run At))))))))).
Qed.
Local Opaque loose_request.
