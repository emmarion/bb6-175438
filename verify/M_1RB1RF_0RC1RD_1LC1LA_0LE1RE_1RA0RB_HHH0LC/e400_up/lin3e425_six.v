From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e245_window lin3e257_budget lin3e257_peak lin3e258_scale lin3e261_birth lin3e267_class lin3e267_law lin3e272_lift lin3e288_profile lin3e368_opening lin3e372_entry lin3e374_dates lin3e386_fund lin3e388_link lin3e390_depth lin3e390_edge lin3e391_column lin3e391_test lin3e393_stop lin3e409_rows lin3e419_tune lin3e41_tow lin3e420_clock lin3e420_room lin3e421_budget lin3e421_seed lin3e422_rows lin3e423_amount lin3e423_six lin3e424_lifts lin3e425_end lin3e425_enter lin3r_rules.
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
From L3 Require Import lin3e257_budget lin3e390_depth lin3e245_window lin3e372_entry lin3e388_link lin3e390_edge lin3e391_test lin3e267_law lin3e272_lift lin3e393_stop lin3e409_rows lin3e374_dates lin3e257_peak lin3e288_profile lin3e391_column lin3e261_birth lin3e267_class lin3e258_scale lin3e419_tune lin3e420_clock lin3e420_room lin3e421_budget lin3e421_seed lin3e422_rows lin3e423_amount lin3e423_six lin3e424_lifts lin3e425_enter lin3e425_end.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition four_stopped n p w chunks idx wait :=
 let ka:=level n in let irr:=branch n in let D:=payTable ka w in
 let ds:=descriptors 3 D in let e:=D 3 in
 chunks=2*pairsB irr 24 335 /\ idx=indexB irr 24 335 /\ wait=waitB irr 24 335 /\
 first_request ds (D 4) fourMode 144 191 /\
 exists l R v u src dst endpt,
 let top:=brief (seedRow e u) in
 let out:=outputB 3 D ka irr fourMode 24 144 top 191 in
 priced_train (threeD ka 3) (returnSize n) p v R /\ seedRoom e u /\
 offer_band (height (threeD ka 3) (returnSize n) p) u /\
 short_column 3 D fourMode 335 (remB ka irr 24 335)
   (height (threeD ka 3) (returnSize n) p) out /\
 DatedBoth n irr l R ds 24 fourMode 144 top src /\ c0 -[tm]->+ src /\
 c0 -[tm]->+ dst /\ at_request n irr l R ds 24 fourMode 335 out dst /\
 let x:=column_input 3 D fourMode 335 (remB ka irr 24 335) in
 (sizeTest e (x,out)<=dM e)%Z /\ allowed e x out /\ dst -[tm]->+ endpt /\
 short_at n irr l R ds 24 fourMode 335 out endpt.
Local Opaque lin3e283_scheme.scheduled lin3e283_scheme.rows_at outputB at_request short_at column_input TInv lin3e227_relay.balanceAt.
Theorem step_four n p w chunks idx wait :
 let ka:=level n in let irr:=branch n in let D:=payTable ka w in
 2<=n -> initialTests n -> lifts3 ka 3 ->
 frozenLifts (contactWidth ka) (ka+9) w (target ka 1) ->
 ad_gates (D 3) -> four_short n p w chunks idx wait ->
 four_stopped n p w chunks idx wait.
Proof.
 intros ka irr D N Test M Gate G (C & I & V & First & l & R & v & u & src & dst &
     Train & Seed & Offer & Short & Start & Path & Run & At).
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct four_clock as (Clock & _ & Cover).
 assert (L:LvD (D 3)) by exact (fifth_ok ka (ka+11) (ka+12) 3 K).
 destruct (visit_budget 2 3 n irr l R 3 (ka+7) (ka+8) 3 (ka+9) (ka+10) w
   24 fourMode 144 src 47 191 8200%Z (born_fields (D 3) u) ltac:(lia)
   (four_ready ka w K) (four_uniform ka w K (proj2 Test) M Gate) Clock
   (call335 (D 0) (D 1) (D 2) (D 3) (D 4)) Cover ltac:(lia)
   (four_window n N Test) eq_refl eq_refl L Start) as (Fit & Pay & Eq).
 assert (Class:fixedClass (D 3)) by
   exact (proj2 (proj2 (proj2 (ch45_K ka (ka+9) (ka+10) w (ka+11) (ka+12) 3 K)))).
 pose proof Short as (Fits & Band & Narrow & Last).
 destruct (born_end (D 3) _ u _ _ _ L Class (standard_regular ka 3 3 w 3 K)
    G Pay Eq Band Narrow Last) as (Limit & Allow & End).
 destruct (short_request 3 n irr l R 3 (ka+7) (ka+8) 3 (ka+9) (ka+10) w
   24 fourMode 335 _ dst (four_ready ka w K) (four_uniform ka w K (proj2 Test) M Gate)
   (call335 (D 0) (D 1) (D 2) (D 3) (D 4)) Fits End (proj1 At))
   as (endpt & Step & Stop).
 split;[exact C|]. split;[exact I|]. split;[exact V|]. split;[exact First|].
 exists l,R,v,u,src,dst. exists endpt.
 exact (conj Train (conj Seed (conj Offer (conj Short (conj Start (conj Path
   (conj Run (conj At (conj Limit (conj Allow (conj Step Stop))))))))))).
Qed.
Local Opaque four_short.
