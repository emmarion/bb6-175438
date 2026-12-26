From L3 Require lin3e221_loop lin3e228_loop lin3e245_window lin3e255_run lin3e257_gate lin3e257_measured lin3e258_forecast lin3e267_law lin3e272_lift lin3e273_local lin3e287_level lin3e313_peel lin3e317_one lin3e368_opening lin3e372_entry lin3e374_dates lin3e390_depth lin3e419_tune lin3e420_clock lin3e420_room lin3e432_window lin3e437_six lin3e440_six lin3e441_root.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e368_opening.
Import ListNotations.
From L3 Require Import lin3e258_forecast lin3e245_window lin3e372_entry lin3e267_law lin3e272_lift lin3e255_run lin3e228_loop lin3e273_local lin3e287_level lin3e257_gate lin3e257_measured lin3e419_tune lin3e420_clock lin3e420_room lin3e374_dates lin3e432_window lin3e390_depth lin3e313_peel lin3e437_six lin3e317_one lin3e440_six lin3e441_root.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition soloTop n :=
 let ka:=level n in let irr:=branch n in let d:=lowD ka 3 in
 let here:=carry_top d fourMode 795 (remB ka irr 24 795) in
 outputB 0 (table_at ka 3 0 0 0 0 0 0) ka irr fourMode 24 796 here 3.
Definition returnCash n := scaleR (secondD (level n)) (secondR n).
Definition second_offer n :=
 let ka:=level n in let d:=lowD ka 3 in let x:=remB ka (branch n) 24 799 in
 payable d x (soloTop n) /\ forecast d x (soloTop n)=returnCash n.
Local Opaque lin3e283_scheme.rows_at lin3e283_scheme.scheduled forecast payable remB carry_top scaleR next_cash lin3e257_jump.jumpR.
Theorem offer_from_stop n p w j chunks idx wait :
 let ka:=level n in let irr:=branch n in
 initialTests n -> lifts3 ka 3 ->
 frozenLifts (contactWidth ka) (ka+9) w (lin3e267_law.target ka 1) ->
 window ka (indexB irr 24 795) (waitB irr 24 795) 6 ->
 due_here (lowD ka 3) fourMode 795 (remB ka irr 24 795) ->
 solo_stop n p w j chunks idx wait -> second_offer n.
Proof.
 intros ka irr Test M Gate W Due (_ & _ & _ & l & R & v & u & src & dst &
    Offer & Train & Gap & Run & Start & Fail & Path & End & es & low & st & ts & last &
    E & L & Rows & Size & Rest & Move & Next & Last & _).
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (four_uniform ka w K (proj2 Test) M Gate 0 ltac:(lia)) as [V G].
 set (D:=payTable ka w).
 exact (resend n irr l _ 3 (D 1) [D 2;D 3] 24 fourMode 795 _ dst
   ltac:(lia) W (four_ready ka w K) V G eq_refl Due Last End).
Qed.
Lemma room795 : window 6 6732 1681 6.
Proof.
 exact (window_tail 6 5108 1275 6 203 (proj2 (window_5124 209) ltac:(lia)) ltac:(lia)).
Qed.
Local Opaque solo_stop.
