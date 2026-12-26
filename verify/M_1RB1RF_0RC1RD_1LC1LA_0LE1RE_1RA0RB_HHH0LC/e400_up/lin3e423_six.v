From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e245_window lin3e257_budget lin3e261_birth lin3e267_class lin3e267_law lin3e272_lift lin3e298_range lin3e368_opening lin3e372_entry lin3e374_dates lin3e386_fund lin3e388_link lin3e390_depth lin3e390_edge lin3e390_guard lin3e391_test lin3e394_scale lin3e401_scale lin3e409_rows lin3e419_tune lin3e41_tow lin3e420_clock lin3e420_room lin3e421_budget lin3e421_seed lin3e422_rows lin3e423_amount lin3e423_block lin3e423_gap lin3e423_start lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e221_loop lin3e368_opening lin3e386_fund.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e390_depth lin3e245_window lin3e372_entry lin3e388_link lin3e390_edge lin3e390_guard lin3e391_test lin3e267_law lin3e272_lift lin3e394_scale lin3e401_scale lin3e409_rows lin3e374_dates lin3e261_birth lin3e267_class lin3e419_tune lin3e420_clock lin3e420_room lin3e421_budget lin3e421_seed lin3e298_range lin3e422_rows lin3e423_amount lin3e423_gap lin3e423_start lin3e423_block.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition four_short n p w chunks idx wait :=
 let ka:=level n in let irr:=branch n in let D:=payTable ka w in
 let ds:=descriptors 3 D in let e:=D 3 in
 chunks=2*pairsB irr 24 335 /\ idx=indexB irr 24 335 /\ wait=waitB irr 24 335 /\
 first_request ds (D 4) fourMode 144 191 /\
 exists l R v u src dst,
 let top:=brief (seedRow e u) in
 let out:=outputB 3 D ka irr fourMode 24 144 top 191 in
 priced_train (threeD ka 3) (returnSize n) p v R /\ seedRoom e u /\
 offer_band (height (threeD ka 3) (returnSize n) p) u /\
 short_column 3 D fourMode 335 (remB ka irr 24 335)
   (height (threeD ka 3) (returnSize n) p) out /\
 DatedBoth n irr l R ds 24 fourMode 144 top src /\ c0 -[tm]->+ src /\
 c0 -[tm]->+ dst /\ at_request n irr l R ds 24 fourMode 335 out dst.
Local Opaque lin3e283_scheme.scheduled outputB lin3e283_scheme.rows_at TInv lin3e227_relay.balanceAt lin3e137_cnt.cntA.
Theorem short_block n p w :
 let ka:=level n in let irr:=branch n in
 2<=n -> initialTests n -> lifts3 ka 3 ->
 frozenLifts (contactWidth ka) (ka+9) w (target ka 1) ->
 irr=false -> far_scale (acrossSize n) p -> funded_four n p w ->
 four_short n p w (2*pairsB irr 24 335) (indexB irr 24 335) (waitB irr 24 335).
Proof.
 intros ka irr N Test M Gate Br Scale (l & R & v & u & src & Train & Offer & Seed & Path & Start).
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (four_window n N Test) as W. set (D:=payTable ka w).
 destruct four_clock as (Clock & Cover & _).
 destruct (priced_request 3 n irr l R 3 (ka+7) (ka+8) 3 (ka+9) (ka+10) w
   24 fourMode 144 (brief (seedRow (D 3) u)) src 48 191 8200%Z c0 ltac:(lia)
   (four_ready ka w K) (four_uniform ka w K (proj2 Test) M Gate) Clock
   (call335 (D 0) (D 1) (D 2) (D 3) (D 4)) Cover ltac:(lia) ltac:(lia) W
   (span_room n irr 24 144 238 191 W ltac:(lia)) Path Start) as (First & dst & Run & At).
 assert (L:LvD (D 3)) by exact (fifth_ok ka (ka+11) (ka+12) 3 K).
 pose proof (proj1 (upper_regular ka 3 (ka+7) (ka+8) 3 (ka+9) (ka+10) w 2 K)) as Reg.
 destruct (visit_budget 2 3 n irr l R 3 (ka+7) (ka+8) 3 (ka+9) (ka+10) w
   24 fourMode 144 src 47 191 8200%Z (born_fields (D 3) u) ltac:(lia)
   (four_ready ka w K) (four_uniform ka w K (proj2 Test) M Gate) Clock
   (call335 (D 0) (D 1) (D 2) (D 3) (D 4)) (proj2 (proj2 four_clock)) ltac:(lia)
   (four_window n N Test) eq_refl eq_refl L Start) as (Fit & Pay & Eq).
 split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. split;[exact First|].
 exists l,R,v,u,src,dst. split;[exact Train|]. split;[exact Seed|]. split;[exact Offer|].
 split;[|exact (conj Start (conj Path (conj Run At)))].
 split;[exact Fit|]. exact (born_short (D 3) _ u _ _ _ L Reg (return_separation n p Br Scale) Offer Pay Eq).
Qed.
Local Opaque funded_four.
